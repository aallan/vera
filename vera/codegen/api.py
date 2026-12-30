"""Public API for the Vera code generator.

Standalone functions (``compile``, ``execute``), result dataclasses,
and ADT memory-layout helpers.  These are the only symbols imported
by external modules.

See spec/11-compilation.md for the compilation specification.
"""

from __future__ import annotations

import io
import os
import sys
import time
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass, field
from io import BytesIO
from pathlib import Path
from collections.abc import Callable, Iterable, Mapping, Sequence
from typing import TYPE_CHECKING, Any

import wasmtime

from vera import command_errors
from vera import evaluate
from vera.builtins import HOST_FAMILIES, host_import
from vera.runtime import runtime_export
from vera.runtime.async_http import register_async
from vera.wasm.helpers import WORK_COUNTERS
from vera.runtime.heap import (
    HostArgument,
    InstanceCaller,
    _alloc_array_of_strings,
    _alloc_option_none,
    _alloc_option_some_string,
    _alloc_result_err_string,
    _alloc_result_ok_bytes,
    _alloc_result_ok_unit,
    _read_bytes_at,
    _read_string_export,
    _read_wasm_string,
    call_export,
    call_vera_request,
    call_vera_response,
)
from typing import cast

from vera.codegen.memory import ConstructorLayout
from vera.runtime.http import register_http
from vera.runtime.db import register_db
from vera.runtime.inference import register_inference
from vera.runtime.random import register_random
from vera.envflags import flag_enabled
from vera.runtime.output import LiveOutput
from vera.types import (
    STRING,
    AdtType,
    PrimitiveType,
    base_type,
    erases_to_unit,
    has_no_wasm_representation,
    is_pair_represented,
    pretty_type,
)
from vera.runtime.text import safe_utf8_decode
from vera.runtime.traps import (
    WasmTrapError as WasmTrapError,  # re-export: part of execute()'s contract
)
from vera.runtime.traps import (
    _classify_host_error,
    _classify_trap,
    _resolve_trap_frames,
    trapping_instruction,
)

if TYPE_CHECKING:
    from vera.errors import Diagnostic
    from vera.trap_registry import EmittedCheck
    from vera.typed import Handler, TypedProgram
    from vera.types import Type


# =====================================================================
# Public API
# =====================================================================

@dataclass
class CompileResult:
    """Result of compiling a Vera program to WebAssembly."""

    wat: str
    wasm_bytes: bytes
    exports: list[str]
    diagnostics: list["Diagnostic"] = field(default_factory=list)
    # The declared type of each parameter of each exported function, aliases
    # resolved: the typed program's, which the checker made.  `execute`
    # reads and range-checks a host's arguments by it, and never by the
    # representation, which types share (#2028, #2106).
    fn_params: dict[str, tuple["Type", ...]] = field(default_factory=dict)
    # Functions whose Vera return type is `String` (after alias
    # resolution).  Used by ``execute()`` to decode the (ptr, len)
    # pair returned by such functions back into a Python `str` for
    # display purposes — without this, `vera run` on a String-returning
    # `main` printed only the heap pointer (the first half of the
    # i32_pair return), not the actual string content.  Populated in
    # `compile_program` by inspecting each FnDecl's return type
    # against the resolved alias chain.  Functions returning `Array<T>`
    # are deliberately *not* in this set — the (ptr, len) representation
    # is the same shape but the bytes-at-ptr aren't UTF-8.
    fn_string_returns: set[str] = field(default_factory=set)
    # The program's `handle`, and whether a host can serve it, as the typed
    # program judged it (`vera.typed.Handler`).  `validate_handler`
    # (`vera/runtime/server.py`), the guard both serving surfaces share,
    # reads it: each hands `handle` a pointer to a guest `Request` and reads
    # the pointer it returns as a `Response`.
    handler: "Handler | None" = None
    # #305: constructor layouts by ADT name, exported so the `vera
    # serve` driver can marshal the prelude Request/Response ADTs with
    # the exact offsets this compilation computed (never hardcoded).
    adt_layouts: dict[str, dict[str, "ConstructorLayout"]] = field(
        default_factory=dict,
    )
    # #516 Stage 2 — runtime-trap source mapping.  Maps WAT function
    # name (without leading `$`) → (file, start_line, end_line).
    # Populated by CodeGenerator during _register_fn (top-level) and
    # the closure-lifting pass (anonymous fns become `anon_N`).
    # Consumed by execute() to resolve `wasmtime.Trap.frames` to
    # source locations for the WasmTrapError backtrace.
    fn_source_map: dict[str, tuple[str, int, int]] = field(
        default_factory=dict,
    )
    # #516 Stage 2 — positive source-of-truth for prelude / built-in
    # function classification.  Populated by the post-prelude
    # registration loop in `compile_program` (`vera/codegen/core.py`):
    # any FnDecl that wasn't registered before `inject_prelude()` ran
    # but is registered after is by definition a prelude / built-in
    # injection, not user code.  Detection is by registration-flow
    # position, NOT by `decl.span` being None — `inject_prelude`
    # calls `parse_to_ast` on inline Vera source so its synthetic
    # FnDecls do have spans (just spans pointing into that synthetic
    # source, which would land bogus coordinates in `fn_source_map`
    # if used directly).
    #
    # Consumed by `_resolve_trap_frames` alongside the runtime-helper
    # allowlist so trap frames inside prelude functions
    # (`option_unwrap_or`, ADT auto-derived methods, …) are tagged as
    # `<builtin>` rather than falling through to `<unknown>` user
    # code.  Without it the CLI's suppression-marker collapse cannot
    # fire for traps that go through prelude functions.
    prelude_fn_names: set[str] = field(default_factory=set)
    # #1694: each module declaration's link name (``mod$<path>$<name>``) to
    # the name it is declared under, so a trap frame shows the user's
    # spelling (`vera.binding.display_names`).
    fn_display_names: dict[str, str] = field(default_factory=dict)
    # #1183: PUBLIC user-declared top-level functions that were DROPPED from
    # the emitted module by the #1100 skip propagation, mapped to the
    # diagnostic explaining the drop (the function's own `[E602]`-class
    # root skip, or the `[E620]` it earned as a dangling caller).  The
    # distinction this field exists to make is "declared and dropped" vs
    # "never written": an entry point in the first category must be
    # REFUSED, never silently replaced by whichever export survived.
    # Names are the emitted WASM symbol names, so they compare directly
    # against `exports` and against a `--fn` request.
    #
    # #2112: and each public function that leaves a ``State<T>`` cell
    # unhandled, mapped to its [E914].  The module holds that function and
    # does not export it, so this record is every public function a host
    # cannot call, an instance of a generic one included, with the reason.
    # A private function is in `private_fns` alone, dropped or not.
    dropped_fns: dict[str, "Diagnostic | None"] = field(default_factory=dict)
    # #2112: the program's own private top-level functions.
    private_fns: set[str] = field(default_factory=set)
    # #1479 — the per-module record of runtime checks: one
    # `vera.trap_registry.EmittedCheck` per check the module contains, with
    # the trap kind it reports, the verifier obligation kinds it is the
    # runtime half of, the WASM function it sits in and its source span.
    # Read back from the assembled module's text, so it lists exactly the
    # checks the module holds.  Empty for a compile that failed before
    # assembly.
    emitted_checks: list["EmittedCheck"] = field(default_factory=list)
    #: (file, span) of each leaf of a `@Nat` return that code generation
    #: decided needs no narrowing guard: the arms a reconciliation of a
    #: guarded join must not demand a check on (`vera.reconcile`).
    unguarded_return_leaves: list[
        tuple[str | None, tuple[int, int, int, int]]] = field(
            default_factory=list)

    @property
    def ok(self) -> bool:
        """True if compilation succeeded with no errors."""
        return not any(d.severity == "error" for d in self.diagnostics)


@dataclass
class ExecuteResult:
    """Result of executing a WASM function."""

    # Return value: int / float for primitive returns, str for `String`
    # returns (decoded from the (ptr, len) pair so callers don't see a
    # bare heap pointer), int (the heap pointer half) for Array<T> and
    # ADT returns where element-aware formatting would be needed,
    # None for void/Unit functions.
    value: int | float | str | None
    # What IO.print wrote: the captured bytes, read as UTF-8 by the one
    # function that does so (`vera.runtime.text.safe_utf8_decode`).
    stdout: str
    exit_code: int | None = None  # Set by IO.exit
    # Populated only when execute(capture_stderr=True).
    stderr: str = ""
    # #573: post-execution snapshot of host-side store sizes so
    # tests can verify GC reclamation actually happened.  Populated
    # only when the corresponding store was created (i.e. when the
    # program made a fused async request, #841).  Sizes here are taken
    # *after* the program returns but *before* the linker is
    # dropped, so the dict reflects the steady-state population
    # (any wrappers the GC reclaimed via Phase 2c are already
    # gone; any survivors that were live at exit are still
    # counted).  Empty when no host stores were used.
    host_store_sizes: dict[str, int] = field(default_factory=dict)
    # #305: decoded Response ADT for a `vera serve` handler call —
    # {"status": int, "headers": dict[str, str], "body": str}.
    # None for ordinary (non-http_request) executions.
    http_response: dict[str, object] | None = None
    # Why the module refused the request, so that the handler was not
    # called, or the handler's response, which cannot be written as
    # returned; None where it refused neither.
    http_bad_request: str | None = None
    http_bad_response: str | None = None
    # #706: the exported ``$heap_ptr`` bump frontier (monotonic
    # high-water mark of bytes ever allocated) read after the program
    # returns.  A Map or Set is a trie in the module's heap (#1676):
    # its transient branches and entries are plain heap objects
    # reclaimed by the mark-sweep GC, so the
    # reclamation tests assert this stays bounded as N scales (a
    # working free-list plateaus heap_ptr; a leak grows it linearly).
    # 0 for modules compiled without the GC runtime.
    peak_heap_bytes: int = 0
    # The runtime's work counters, by name (`WORK_COUNTERS` in
    # `vera/wasm/helpers.py`), read after the program returns: empty unless
    # the module was compiled with `VERA_WORK_COUNTERS` (ENVIRONMENT.md).
    work: dict[str, int] = field(default_factory=dict)


#: The longest single `time.sleep` an `IO.sleep` makes: the greatest signed
#: 32-bit count of milliseconds (24 days), which every platform's clock holds.
SLEEP_STEP_MS = (1 << 31) - 1


def compile(
    typed: TypedProgram,
    source: str = "",
    file: str | None = None,
) -> CompileResult:
    """Compile a typed program (:mod:`vera.typed`) to WebAssembly.

    Returns a CompileResult with WAT text, WASM binary, exports, and any
    diagnostics.  *typed* is the program a clean check typed
    (:func:`vera.typed.build`): linked once, every instance it needs built
    once, and the checker's type and target of every node by its identity,
    a clone's and a module's included.  Code generation reads every type, a
    generic call's instantiation and a clone from it, so the #798 overflow
    guard and the #820 narrowing guards classify each operand, tuple
    component and array element with the type the verifier's obligation
    uses, an imported module's body included (#987).
    """
    from vera.codegen.core import CodeGenerator

    gen = CodeGenerator(typed, source=source, file=file)
    return gen.compile_program()


@dataclass
class HttpRequestData:
    """What `vera serve` read of one HTTP request (#305): bytes, the header
    fields in the order received.  What the handler is given of it is the
    module's answer (`vera_request`, `vera/library/serve.vera`)."""

    method: bytes
    path: bytes
    fields: list[tuple[bytes, bytes]]
    body: bytes


def unhandled_state_refusal(
    result: CompileResult, fn_name: str,
) -> Diagnostic | None:
    """The E914 `CompileResult.dropped_fns` holds for *fn_name*, a public
    function that leaves a ``State<T>`` cell unhandled (#2112), or ``None``."""
    diag = result.dropped_fns.get(fn_name)
    return diag if diag is not None and diag.error_code == "E914" else None


def refused_entry(result: CompileResult, fn_name: str | None) -> str | None:
    """The function a run of *fn_name* must refuse, a public one the module
    does not export (`CompileResult.dropped_fns` holds why), or ``None``.

    With no *fn_name* that is ``main`` where the program declares it.  A
    program with no ``main`` runs its first export, so one that exports
    nothing is refused for the first function that leaves a ``State<T>``
    cell unhandled (#2112).  Where ``main`` is private, that it is private
    is the answer (`no_entry`), not what another function is.
    """
    if fn_name is None:
        if "main" in result.exports or "main" in result.dropped_fns:
            fn_name = "main"
        elif result.exports or "main" in result.private_fns:
            return None
        else:
            return next(
                (name for name in result.dropped_fns
                 if unhandled_state_refusal(result, name) is not None), None)
    if fn_name in result.exports or fn_name not in result.dropped_fns:
        return None
    return fn_name


def private_entry(result: CompileResult, fn_name: str) -> str | None:
    """That *fn_name* is a private function of the program, the reason no
    host calls it, or ``None`` where it is not one."""
    if fn_name not in result.private_fns:
        return None
    return f"'{fn_name}' is declared private"


def why_not_exported(result: CompileResult, fn_name: str) -> str:
    """Why no host can call *fn_name*, a function the program declares and
    the module does not export, in a few words for a list."""
    if fn_name in result.private_fns:
        return "only the program can call it"
    if fn_name not in result.dropped_fns:
        return "generic, and no instance of it is exported"
    if unhandled_state_refusal(result, fn_name) is not None:
        return "leaves a `State<T>` cell unhandled (E914)"
    diag = result.dropped_fns[fn_name]
    code = f" ({diag.error_code})" if diag is not None else ""
    return f"dropped by code generation{code}"


def no_entry(result: CompileResult) -> str:
    """What a run says of a module that exports nothing to call, naming
    ``main`` where the program's is private."""
    private = private_entry(result, "main")
    return "No exported functions to call" + (
        f": {private}." if private else ".")


def entry_refusal(
    path: str | None, fn_name: str, result: CompileResult,
    *, suggest_fn: bool = True,
) -> Diagnostic:
    """The diagnostic a command refuses to run *fn_name* with, a function
    `CompileResult.dropped_fns` holds: E914 as it was recorded, or E907
    quoting the drop's own diagnostic."""
    unhandled = unhandled_state_refusal(result, fn_name)
    if unhandled is not None:
        return unhandled
    return command_errors.entry_dropped(
        path, dropped_entry_message(fn_name, result, suggest_fn=suggest_fn))


def dropped_entry_message(
    fn_name: str, result: CompileResult, *, suggest_fn: bool = True,
) -> str:
    """Explain why *fn_name* cannot be run, naming the root cause (#1183).

    The counterpart to refusing the run: a user who asked for ``main`` and
    is told only "not found in exports" has no way to learn that ``main``
    WAS compiled until a callee it depends on turned out to be
    uncompilable.  The stored diagnostic (its own ``[E602]``-class skip, or
    the ``[E620]`` it earned as a dangling caller) already names the
    construct and its location, so it is quoted verbatim rather than
    paraphrased.

    *suggest_fn* controls the "or pick another function" advice: ``--fn``
    is a ``vera run`` flag, so callers on a compile path pass ``False``.
    """
    unhandled = unhandled_state_refusal(result, fn_name)
    if unhandled is not None:
        return unhandled.format()  # the refusal itself: nothing was dropped
    diag = result.dropped_fns.get(fn_name)
    lines = [
        f"Function '{fn_name}' was declared but dropped from the "
        f"compiled output, so it cannot be run.",
    ]
    if diag is not None:
        code = f"[{diag.error_code}] " if diag.error_code else ""
        lines.append(f"\nReason: {code}{diag.description}")
    else:  # pragma: no cover — every drop records its diagnostic
        lines.append(
            "\nReason: the function could not be compiled (see the "
            "compilation notes above)."
        )
    survivors = ", ".join(result.exports) if result.exports else "(none)"
    tail = "Fix the construct at the reported location"
    if suggest_fn:
        tail += ", or run a surviving function with --fn <name>"
    lines.append(f"\n{tail}.\nAvailable exports: {survivors}")
    return "\n".join(lines)


#: The reason `parse_int` gives a whole number no `Int` holds (spec §9.6.15).
_OUT_OF_RANGE = evaluate.Refused("out of range")

#: The range of each integer parameter type a host argument is held to
#: (spec §2.2): a `@Nat` is the non-negative half of the i64 an `@Int` is,
#: and a `@Byte` the eight bits its i32 holds.
_I64_MIN = -(2**63)
_I64_MAX = 2**63 - 1
_ARGUMENT_RANGES: dict[str, tuple[str, int, int]] = {
    "@Int": ("an @Int", _I64_MIN, _I64_MAX),
    "@Nat": ("a @Nat", 0, _I64_MAX),
    "@Byte": ("a @Byte", 0, 255),
}


class ArgumentRefusal(RuntimeError):
    """`execute()` refuses to call the function with the arguments it was
    given: their count, a value's spelling, or its range for the
    parameter's type.  A ``RuntimeError``, as these refusals always were, so
    a caller that catches that still catches them; ``vera run`` tells them
    from an internal error by this class (#1490).

    *no_text* says that a parameter's type has no text form, so no argument
    could have been given for it."""

    def __init__(self, message: str, *, no_text: bool = False) -> None:
        super().__init__(message)
        self.no_text = no_text


class ResultRefusal(RuntimeError):
    """`execute(limits=...)` refuses to read the ``String`` a function
    returned: it is longer than the limit, it is not well-formed UTF-8, or
    it is not in the module's memory."""


@dataclass(frozen=True)
class RunLimits:
    """What one call of :func:`execute` may use, and how its text is read.

    Counted in units no clock and no machine changes, so whether a call is
    inside them is a fact of the call.  A run that uses more *fuel*, or
    needs more than *memory_bytes* of linear memory, traps.  A returned
    ``String`` over *text_bytes*, or one that is not well-formed UTF-8,
    raises :class:`ResultRefusal` in place of the lossy text a run with no
    limits shows: a caller that sets limits believes the value it gets."""

    fuel: int
    memory_bytes: int
    text_bytes: int


def _limited_text(
    memory: object, store: wasmtime.Store, ptr: int, length: int,
    limit: int,
) -> str:
    """The returned ``String`` at (*ptr*, *length*), read strictly
    (:class:`RunLimits`)."""
    if length > limit:
        raise ResultRefusal(
            f"the result is {length} bytes of text, over the limit of {limit}")
    if (not isinstance(memory, wasmtime.Memory) or length < 0 or ptr < 0
            or ptr + length > memory.data_len(store)):
        raise ResultRefusal("the result is not in the module's memory")
    try:
        return bytes(memory.read(store, ptr, ptr + length)).decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ResultRefusal("the result is not well-formed UTF-8") from exc


def _check_int_argument(raw: str, value: int, type_name: str) -> None:
    """Refuse a raw integer argument outside its parameter type's range.

    A host hands an export an i64 (an i32 for a `@Byte`), and one outside
    the type's range would be wrapped into it — `2^64` into 0, `-1` into a
    `@Nat`, 256 into a `@Byte` — and enter the function as a value its type
    does not hold.  So `vera run --fn f -- …` refuses it before the call."""
    _, lo, hi = _ARGUMENT_RANGES[type_name]
    if not lo <= value <= hi:
        raise ArgumentRefusal(_out_of_range(raw, type_name))


def _out_of_range(raw: str, type_name: str) -> str:
    article, lo, hi = _ARGUMENT_RANGES[type_name]
    return (
        f"Argument {raw!r} is out of range for parameter type {type_name}: "
        f"{article} holds {lo} .. {hi}."
    )


def _argument_range_name(declared: "Type") -> str | None:
    """The integer type whose range an argument of type *declared* is held
    to, a key of `_ARGUMENT_RANGES`, and None for a type that is no integer.
    A `Future<T>` is held as its `T` is (#841)."""
    held = base_type(declared)
    while (isinstance(held, AdtType) and held.name == "Future"
            and len(held.type_args) == 1):
        held = base_type(held.type_args[0])
    name = f"@{held.name}" if isinstance(held, PrimitiveType) else ""
    return name if name in _ARGUMENT_RANGES else None


def _text_bytes(text: str) -> bytes:
    """*text* as the bytes of the `String` it is passed as."""
    try:
        return text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise ArgumentRefusal(
            f"Argument {text!r} is no text: it holds a lone surrogate, "
            "which has no UTF-8 bytes") from exc


def parameters_taken(
    result: CompileResult, fn_name: str,
) -> "list[tuple[int, Type]]":
    """The position, from 1, and the declared type of each parameter of
    *fn_name* that takes an argument: every one but a `Unit`, which has no
    value.  How many there are is how many arguments a call gives, whatever
    the number of WebAssembly values each is passed as."""
    return [(position, declared) for position, declared in
            enumerate(result.fn_params.get(fn_name, ()), start=1)
            if not erases_to_unit(declared)]


def host_arguments(
    result: CompileResult, fn_name: str,
    args: Sequence[int | float | str] | None = None,
    raw_args: Sequence[str] | None = None,
    *, check_int_args: bool = True,
) -> list[HostArgument]:
    """The arguments a host calls *fn_name* with, read from *raw_args* or
    taken from *args*, as :func:`execute` describes both, or an
    :class:`ArgumentRefusal` where they do not fit the declared parameters.

    Every host of a compiled module asks this, so what a text writes and how
    many arguments a function takes are decided here alone."""
    taken = parameters_taken(result, fn_name)
    if raw_args is not None:
        return _read_arguments(fn_name, taken, raw_args)
    return _typed_arguments(
        fn_name, taken, args or (), check_int_args=check_int_args)


def _check_count(fn_name: str, expected: int, given: int) -> None:
    """Refuse a call of *fn_name* given another number of arguments than its
    declared parameters take."""
    if given != expected:
        raise ArgumentRefusal(
            f"Function '{fn_name}' expects {expected} "
            f"argument{'s' if expected != 1 else ''} "
            f"but {given} {'were' if given != 1 else 'was'} provided.")


def _typed_arguments(
    fn_name: str, taken: "Sequence[tuple[int, Type]]",
    args: Sequence[int | float | str], *, check_int_args: bool,
) -> list[HostArgument]:
    """The argument each of *args* is for *fn_name*, held to the declared
    type of the parameter it is given for.

    A `String` is its text.  It, or an `Array`, is also the pointer and the
    length of one the module holds, two values that are one argument."""
    given: list[tuple[int, Type, list[int | float | str]]] = []
    position = 0
    for number, declared in taken:
        if position >= len(args):
            break
        width = 2 if (is_pair_represented(declared)
                      and not isinstance(args[position], str)) else 1
        given.append(
            (number, declared, list(args[position:position + width])))
        position += width
    _check_count(
        fn_name, len(taken), len(given) + max(0, len(args) - position))
    typed: list[HostArgument] = []
    for number, declared, values in given:
        if isinstance(values[0], str):
            if base_type(declared) != STRING:
                raise ArgumentRefusal(
                    f"Text is no argument for parameter type "
                    f"@{pretty_type(base_type(declared))}")
            typed.append(_text_bytes(values[0]))
            continue
        if is_pair_represented(declared) and (
                len(values) != 2 or isinstance(values[1], str)):
            raise ArgumentRefusal(
                f"Parameter {number} of '{fn_name}' is of type "
                f"@{pretty_type(base_type(declared))}, which takes two "
                "numbers: the pointer and the length of one the module holds.")
        range_name = _argument_range_name(declared)
        for value in values:
            assert not isinstance(value, str)  # noqa: S101
            if (check_int_args and range_name is not None
                    and isinstance(value, int)
                    and not isinstance(value, bool)):
                _check_int_argument(str(value), value, range_name)
            typed.append(value)
    return typed


def _read_arguments(
    fn_name: str, taken: "Sequence[tuple[int, Type]]", texts: Sequence[str],
) -> list[HostArgument]:
    """The argument each of *texts* writes for *fn_name*, by the declared
    type of the parameter it is given for (spec §12.6.2).

    A `String` is the text itself.  Any other type with a text form is read
    by the language's own parsing function, run by `vera.evaluate.read`, so
    nothing here knows how a number is written.  A type with no text form is
    refused, and so is text its type's reader refuses."""
    _check_count(fn_name, len(taken), len(texts))
    read: list[HostArgument] = []
    for (position, declared), text in zip(taken, texts, strict=True):
        base = base_type(declared)
        if base == STRING:
            read.append(_text_bytes(text))
            continue
        if not (isinstance(base, PrimitiveType)
                and evaluate.has_text(base.name)):
            raise ArgumentRefusal(
                f"Parameter {position} of '{fn_name}' is of type "
                f"@{pretty_type(base)}, which the command line cannot "
                "write.", no_text=True)
        _text_bytes(text)
        value = evaluate.read(base.name, text)
        range_name = _argument_range_name(base)
        if isinstance(value, evaluate.Refused):
            # A whole number the type does not hold is told so with the
            # range: `parse_nat` gives `-1` the grammar's error.
            if range_name is not None:
                whole = evaluate.read("Int", text)
                if isinstance(whole, int) or whole == _OUT_OF_RANGE:
                    raise ArgumentRefusal(_out_of_range(text, range_name))
            raise ArgumentRefusal(
                f"Argument {text!r} is not valid for parameter type "
                f"@{base.name}: {value.reason}")
        if range_name is not None:
            assert isinstance(value, int)  # noqa: S101
            _check_int_argument(text, value, range_name)
        read.append(value)
    return read


class HostBindingError(RuntimeError):
    """A module's host import that no row of the built-in registry declares,
    or that the Python host does not bind (#735)."""


@dataclass
class HostEnv:
    """What the family binders bind with, for one execution.

    ``own`` holds `execute()`'s own bindings by import name: the IO
    operations, the two signals and the wrap table's helpers, which IO's
    observation channel (#421) keeps inline.  The stores are created by
    `execute()`, which reads them back; the async binder creates the
    executor `execute()` shuts down.
    """

    own: dict[str, tuple[wasmtime.FuncType, Callable[..., Any]]]
    env_vars: dict[str, str] | None
    future_store: dict[int, "Future[tuple[bool, str]]"]
    host_store_refs: dict[str, dict[int, object]]
    executor: ThreadPoolExecutor | None = None


class _ExactLinker:
    """Defines on the real linker exactly the module's own imports.

    A family's binder may define more of its family than the module
    imports; this keeps only the ones the module declares and records them,
    so the module's imports are bound exactly and an unbound one can be named.
    """

    def __init__(self, linker: wasmtime.Linker, imported: set[str]) -> None:
        self._linker = linker
        self._imported = imported
        self.defined: set[str] = set()

    def define_func(self, module: str, name: str, ty: wasmtime.FuncType,
                    func: Callable[..., Any], access_caller: bool = False) -> None:
        if module != "vera" or name not in self._imported or name in self.defined:
            return
        self._linker.define_func(module, name, ty, func, access_caller=access_caller)
        self.defined.add(name)


Binder = Callable[[Any, set[str], HostEnv], None]


def _bind_own(linker: Any, names: set[str], env: HostEnv) -> None:
    """`execute()`'s own bindings for the module's imports among them."""
    for name in sorted(names):
        if name in env.own:
            ty, func = env.own[name]
            linker.define_func("vera", name, ty, func, access_caller=True)


def _bind_async(linker: Any, names: set[str], env: HostEnv) -> None:
    """The fused-async imports (#841), over an executor `execute()` shuts
    down when the call returns."""
    env.executor = ThreadPoolExecutor(max_workers=8, thread_name_prefix="vera-async")
    register_async(linker, names, env.future_store, env.host_store_refs, env.executor)


#: The Python host's binder for each family of the registry's host imports
#: (``vera.builtins.HOST_FAMILIES``): what defines a module's imports of that
#: family, given the names it declares.  ``bind_host_imports`` calls the one
#: each import's row names.
HOST_BINDERS: Mapping[str, Binder] = {
    "io": _bind_own,
    "wrap": _bind_own,
    "http": lambda linker, names, env: register_http(linker, names),
    "async": _bind_async,
    "inference": lambda linker, names, env: register_inference(linker, names, env.env_vars),
    "db": lambda linker, names, env: register_db(linker, names, env.env_vars),
    "random": lambda linker, names, env: register_random(linker),
    "contract": _bind_own,
    "trap": _bind_own,
}


def imported_families(imports: Iterable[tuple[str, str]]) -> dict[str, set[str]]:
    """A module's ``vera`` imports grouped by the family of the registry row
    each is an instance of.  Raises :class:`HostBindingError` for an import
    no row declares."""
    families: dict[str, set[str]] = {}
    for module, name in imports:
        if module != "vera":
            continue
        row = host_import(name)
        if row is None:
            raise HostBindingError(
                f"the module imports vera.{name}, which no row of the built-in"
                " registry declares (HOST_IMPORTS in vera/builtins.py)")
        families.setdefault(row.family, set()).add(name)
    return families


def bind_host_imports(linker: wasmtime.Linker, imports: Iterable[tuple[str, str]],
                      env: HostEnv) -> None:
    """Bind exactly the module's ``vera`` imports: each family's through its
    binder in :data:`HOST_BINDERS`, in the registry's family order.

    Raises :class:`HostBindingError` naming the import, and the registry row
    it is an instance of, when no row declares it or no binder defines it.
    """
    families = imported_families(imports)
    exact = _ExactLinker(linker, set().union(*families.values()))
    for family in HOST_FAMILIES:
        if family.name in families:
            HOST_BINDERS[family.name](exact, families[family.name], env)
    for family_name, names in families.items():
        for name in sorted(names - exact.defined):
            row = host_import(name)
            assert row is not None  # noqa: S101 — grouped by its row above
            serving = f", which serves {row.serves}" if row.serves else ""
            raise HostBindingError(
                f"the Python host binds no vera.{name}, an import of the"
                f" registry's {family_name} row {row.name}{serving}")


def execute(
    result: CompileResult,
    fn_name: str | None = None,
    args: Sequence[int | float | str] | None = None,
    raw_args: list[str] | None = None,
    stdin: str | bytes | None = None,
    cli_args: list[str] | None = None,
    env_vars: dict[str, str] | None = None,
    capture_stderr: bool = False,
    tee_stdout: bool = False,
    http_request: "HttpRequestData | None" = None,
    check_int_args: bool = True,
    limits: RunLimits | None = None,
) -> ExecuteResult:
    """Execute a function from a compiled WASM module.

    Uses wasmtime to instantiate the module with host bindings
    for IO and State effects.  Returns the function's return value,
    and any captured stdout output.

    Parameters
    ----------
    args : Sequence[int | float | str] | None
        The arguments as values: a number for each WebAssembly value, and a
        ``str`` for a ``String``, which the call builds in the module.
    raw_args : list[str] | None
        The arguments as text, one for each parameter that holds a value,
        read by the parameter's declared type (spec §12.6.2).  Takes
        precedence over ``args`` when provided.
    stdin : str | bytes | None
        The standard input ``IO.read_stdin_byte`` and ``IO.read_key_byte``
        read, a ``str`` as its UTF-8 bytes (one holding a lone surrogate,
        which has none, raises ``ValueError`` before the program runs).
        If *None*, they read the process's standard input, one byte a read,
        beneath ``sys.stdin``'s own buffers: through the descriptor, or a
        Windows console's raw reader.  Bytes the caller has already read
        into ``sys.stdin`` are not there to read, so a caller that has read
        from ``sys.stdin`` passes the rest through ``stdin=``.
    cli_args : list[str] | None
        Command-line arguments returned by ``IO.args``.
    env_vars : dict[str, str] | None
        Environment variables for ``IO.get_env``.  If *None*, uses
        ``os.environ``.
    capture_stderr : bool
        If *True*, ``IO.stderr`` writes are captured into
        ``ExecuteResult.stderr`` rather than forwarded to
        ``sys.stderr``, which receives them as ``tee_stdout`` describes
        for ``sys.stdout``.  Default ``False`` — matches the pre-#463
        behaviour where there was no stderr.
    tee_stdout : bool
        If *True*, ``IO.print`` writes are *both* appended to the
        in-memory ``output_buf`` (so ``ExecuteResult.stdout`` and
        ``WasmTrapError.stdout`` still see every byte) *and* mirrored
        live to ``sys.stdout`` with an explicit flush per write.
        Default *False* — matches the post-#522 behaviour where the
        whole transcript is buffered until completion (correct for
        JSON mode and tests, broken for animations and TUIs).
        ``cmd_run`` text mode opts in so interactive output appears
        in real time (#543).

        The stream receives the program's bytes: they go to its binary
        layer (``sys.stdout.buffer``) after its text layer is flushed, so
        neither its encoding nor its newline rule applies to them, and
        they keep their place among text written to the stream.  A stream
        with no binary layer (an ``io.StringIO``, a notebook's stdout), or
        one that is not an ``io.TextIOBase``, is handed the output as
        text instead, one ``write`` for each of the program's, and what it
        does with a ``"\\n"`` or with a character its encoding lacks is
        its own (``vera.runtime.output``, #1731).
    check_int_args : bool
        If *True* (the default), an integer in ``args`` outside its
        parameter type's range (a ``@Nat`` holds ``0 .. 2^63 - 1``, an
        ``@Int`` the i64 range, a ``@Byte`` ``0 .. 255``) is refused before
        the call, as a raw argument always is.  *False* hands it over as an
        untrusted host would, to exercise a function's own entry guard.
    limits : RunLimits | None
        What the run may use, and that a returned ``String`` is read
        strictly (:class:`RunLimits`).  *None* sets no limit.
    """
    if not result.ok:
        raise RuntimeError("Cannot execute: compilation had errors")

    config = wasmtime.Config()
    config.wasm_exceptions = True
    if limits is not None:
        config.consume_fuel = True
    engine = wasmtime.Engine(config)
    module = wasmtime.Module(engine, result.wat)
    linker = wasmtime.Linker(engine)
    store = wasmtime.Store(engine)
    if limits is not None:
        store.set_fuel(limits.fuel)
        store.set_limits(memory_size=limits.memory_bytes)

    # Captured output from IO.print: the program's bytes, read as text only
    # for the caller (`_stdout_text`).
    output_buf = bytearray()

    # The standard input given in place of the process's, as bytes.  A str
    # with no UTF-8 bytes (a lone surrogate) is refused here, before the
    # program runs, as a wrong argument is: the host moves bytes, and
    # whether bytes are text is the module's to say.
    stdin_given: BytesIO | None = None
    if isinstance(stdin, str):
        try:
            stdin_given = BytesIO(stdin.encode("utf-8"))
        except UnicodeEncodeError as exc:
            raise ValueError(
                f"execute(stdin=...): the str holds U+{ord(stdin[exc.start]):04X}"
                f" at index {exc.start}, a lone surrogate, which has no UTF-8"
                " bytes; pass bytes, or a str that is text"
            ) from exc
    elif stdin is not None:
        stdin_given = BytesIO(stdin)

    # stderr buffer for IO.stderr — only captured when requested
    # (default: fall through to real sys.stderr so CLI-style programs
    # see error output where they expect it).
    stderr_buf: bytearray | None = bytearray() if capture_stderr else None

    live_stdout = LiveOutput(lambda: sys.stdout)
    live_stderr = LiveOutput(lambda: sys.stderr)

    def _stdout_text() -> str:
        return safe_utf8_decode(output_buf)

    def _stderr_text() -> str:
        return safe_utf8_decode(stderr_buf) if stderr_buf is not None else ""

    # #573: introspection hook for tests verifying GC reclamation of
    # host-side stores.  Populated by reference inside the async
    # binder below (its futures, #841); we read its entries' ``len()``
    # after the program returns and ship them in
    # ``ExecuteResult.host_store_sizes``.  Empty for a program with no
    # fused async request.
    _host_store_refs: dict[str, dict[int, object]] = {}

    # -----------------------------------------------------------------
    # Memory helpers for host → WASM string/ADT allocation
    # -----------------------------------------------------------------


    # -----------------------------------------------------------------
    # IO host functions
    # -----------------------------------------------------------------
    #
    # IO stays inline in execute() BY DESIGN (#421).  The optional
    # effect families (Http, Async, Inference, DB, Random and State)
    # were extracted to vera/runtime/ because
    # each is a pluggable WASM<->library adapter whose coupling to execute()
    # is minimal: most are stateless and bound for a module that imports their
    # family's rows; the stateful one (Async) threads a Python-side store,
    # passed as one explicit parameter, that execute() reads back.  IO is
    # different in DEGREE -- it is execute()'s OBSERVATION
    # CHANNEL.  Its callbacks write into state that *becomes the return
    # value*: output_buf/stderr_buf -> ExecuteResult.stdout/stderr,
    # last_violation -> _classify_trap's diagnostic, tee_stdout -> the
    # live-streaming decision, exit_codes -> ExecuteResult.exit_code.
    # Extracting IO would not
    # REDUCE coupling the way the twelve adapters did -- it would only
    # relocate a naturally-cohesive unit across a file boundary behind a
    # 7-field context object.  Cohesion wins over uniform "every effect in
    # runtime/" placement.  Full rationale: vera/README.md, "Host-binding
    # families (vera/runtime/)".

    # `execute()`'s own bindings by import name, which `bind_host_imports`
    # defines for the module's imports of their rows (#735).
    own: dict[str, tuple[wasmtime.FuncType, Callable[..., Any]]] = {}

    # Host function: vera.print(ptr: i32, len: i32) -> ()
    def host_print(caller: wasmtime.Caller, ptr: int, length: int) -> None:
        # The String's bytes, unchanged (#1731): the host neither decodes
        # nor encodes them, and translates no line ending.  A corrupt String
        # (ptr, len) pair from an upstream codegen bug is therefore no
        # `UnicodeDecodeError` here, and where the capture is read as text
        # `safe_utf8_decode` gives U+FFFD (#589 / #592).  A user-level
        # program must never produce a Python traceback regardless of what
        # it does — the WasmTrapError contract from #516/#522/#547 holds
        # here too.
        data = _read_bytes_at(caller, ptr, length)
        # Always capture into output_buf so ExecuteResult.stdout and
        # WasmTrapError.stdout reflect every byte the program printed
        # (the trap-preservation contract from #522 must hold even
        # when we mirror live to sys.stdout).
        output_buf.extend(data)
        # tee_stdout (#543) mirrors writes live to sys.stdout with an
        # explicit flush, so animations / progress bars / TUIs see
        # output as it happens instead of one buffered burst at exit.
        if tee_stdout:
            live_stdout.write(data)

    print_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
        [],
    )
    own["print"] = (print_type, host_print)

    # `IO.read_file` and `IO.write_file` are not host functions: the
    # standard library defines them over the two byte operations below, so
    # what String a file's bytes make is decided in the module and on no
    # host (spec 9.1.2, 9.5.1).

    read_bytes_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
        [wasmtime.ValType.i32()],
    )
    write_bytes_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32(),
         wasmtime.ValType.i32(), wasmtime.ValType.i32()],
        [wasmtime.ValType.i32()],
    )

    # Host function: vera.read_bytes(ptr, len) -> i32
    # [Result<Array<Byte>, String>]: the file's bytes, unchanged (#1711).
    def host_read_bytes(
        caller: wasmtime.Caller, ptr: int, length: int,
    ) -> int:
        path = _read_wasm_string(caller, ptr, length)
        try:
            data = Path(path).read_bytes()
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return _alloc_result_err_string(caller, str(exc))
        return _alloc_result_ok_bytes(caller, data)

    own["read_bytes"] = (read_bytes_type, host_read_bytes)

    # Host function: vera.write_bytes(p_ptr, p_len, d_ptr, d_len) -> i32
    # [Result<Unit, String>]: the array's bytes, unchanged (#1711).
    def host_write_bytes(
        caller: wasmtime.Caller,
        p_ptr: int, p_len: int,
        d_ptr: int, d_len: int,
    ) -> int:
        path = _read_wasm_string(caller, p_ptr, p_len)
        data = _read_bytes_at(caller, d_ptr, d_len)
        try:
            Path(path).write_bytes(data)
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return _alloc_result_err_string(caller, str(exc))
        return _alloc_result_ok_unit(caller)

    own["write_bytes"] = (write_bytes_type, host_write_bytes)

    # Host function: vera.args() -> (i32, i32)  [Array<String> pair]
    def host_args(caller: wasmtime.Caller) -> tuple[int, int]:
        return _alloc_array_of_strings(caller, cli_args or [])

    args_type = wasmtime.FuncType(
        [],
        [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
    )
    own["args"] = (args_type, host_args)

    # Host function: vera.exit(code: i64) -> ()
    # It records the code and returns, as `host_trap` does: the module's own
    # `unreachable` ends the program (`exit_instructions` in
    # vera/trap_registry.py).
    exit_codes: list[int] = []

    def host_exit(_caller: wasmtime.Caller, code: int) -> None:
        exit_codes.append(code)

    exit_type = wasmtime.FuncType(
        [wasmtime.ValType.i64()],
        [],
    )
    own["exit"] = (exit_type, host_exit)

    # Host function: vera.sleep(ms: i64) -> ()
    # #463 — pause execution for `ms` milliseconds.
    #
    # Ctrl-C during the sleep raises `KeyboardInterrupt` here; it is
    # allowed to propagate.  wasmtime-py 45.0.0's trampoline
    # (`except BaseException`) unwinds the wasm call safely and
    # re-raises it at the `func(store, ...)` call site in `execute()`,
    # where the single `except KeyboardInterrupt` handler maps it to a
    # clean exit code 130 (#599).  Pre-45 this needed a per-import
    # guard; see that handler for the full history.
    def host_sleep(_caller: wasmtime.Caller, ms: int) -> None:
        # In steps: a `Nat` of milliseconds can be more than Python's clock
        # counts, and `time.sleep` raises on a duration it cannot (#1502).
        while ms > 0:
            step = min(ms, SLEEP_STEP_MS)
            time.sleep(step / 1000.0)
            ms -= step

    sleep_type = wasmtime.FuncType(
        [wasmtime.ValType.i64()],
        [],
    )
    own["sleep"] = (sleep_type, host_sleep)

    # Host function: vera.time() -> i64  (current Unix time in ms).
    # Unit arg at the Vera level is erased at the WASM boundary, so
    # the import takes no parameters.
    def host_time(_caller: wasmtime.Caller) -> int:
        return int(time.time() * 1000)

    time_type = wasmtime.FuncType(
        [],
        [wasmtime.ValType.i64()],
    )
    own["time"] = (time_type, host_time)

    # Host function: vera.stderr(ptr, len) -> ()
    # Mirrors host_print but writes to stderr instead of stdout.
    # No line terminator added — callers include \n if they want one,
    # exactly like IO.print.
    def host_stderr(
        caller: wasmtime.Caller, ptr: int, length: int,
    ) -> None:
        # The String's bytes, unchanged, as `host_print` moves them.
        data = _read_bytes_at(caller, ptr, length)
        if stderr_buf is not None:
            stderr_buf.extend(data)
        else:
            live_stderr.write(data)

    stderr_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
        [],
    )
    own["stderr"] = (stderr_type, host_stderr)

    # Host functions: vera.read_stdin_byte() and vera.read_key_byte(),
    # each -> i32 (#1731).  The one source of standard input: each call reads
    # ONE byte and returns it (0..255), -1 at the end of input, or, for a
    # failure, the address of a Result.Err holding its sentence.  The module
    # turns that number into the Result<Byte, String> (`$host_byte_result`),
    # and the library defines IO.read_line and IO.read_char over the two
    # (spec 9.5.1), so no host reads ahead, buffers, splits or decodes.
    #
    # KeyboardInterrupt is never caught here: `except Exception` excludes
    # it, so a Ctrl-C during a blocking read propagates through wasmtime's
    # trampoline to `execute()`'s one exit-130 handler (#599), after the
    # terminal mode's `finally` has restored the terminal.

    # A failure is returned as its own sentence, which the module puts
    # `HOST_BYTE_FAILURE` before (`$host_byte_result`), so no failure reads
    # as the end of input whatever its words.
    #
    # A Windows console key's UTF-8 bytes after the first, which the next
    # calls return: the one key `msvcrt.getwch()` delivered whole.
    held_key = bytearray()

    def read_one(read: Callable[[int], bytes | None]) -> int | str:
        """One byte from *read*, a read of at most the size it is given:
        the byte, -1 for an empty read, or the failure's own sentence."""
        try:
            got = read(1)
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return str(exc)
        return got[0] if got else -1

    def stdin_console() -> Any:
        """The one place that decides whether standard input is a Windows
        console: the raw reader beneath `sys.stdin` when it is CPython's
        console reader, `io._WindowsConsoleIO`, which reads the console's
        wide characters (keeping its line editing and echo) and hands back
        UTF-8, holding a character's other bytes across one-byte reads;
        otherwise None.  The console's descriptor gives the code page's
        bytes instead."""
        console_io = getattr(io, "_WindowsConsoleIO", None)
        raw = getattr(getattr(sys.stdin, "buffer", None), "raw", None)
        if console_io is not None and isinstance(raw, console_io):
            return raw
        return None

    def read_console_key() -> int | str:  # pragma: no cover — Windows-only
        """One key from a Windows console, its first UTF-8 byte returned and
        the rest held.  A character outside the BMP arrives as two UTF-16
        halves, which are joined before encoding."""
        if sys.platform != "win32":
            return "a console key is read on Windows alone"
        try:
            import msvcrt
            ch = msvcrt.getwch()
            if "\ud800" <= ch <= "\udbff":
                ch += msvcrt.getwch()
            data = ch.encode("utf-16-le", "surrogatepass").decode("utf-16-le")
            encoded = data.encode("utf-8")
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return f"getwch failed: {exc}"
        if not encoded:
            return -1
        held_key.extend(encoded[1:])
        return encoded[0]

    def read_terminal_key(fd: int) -> int | str:
        """One byte of a Unix terminal in cbreak mode: no line buffering
        and no echo, with ISIG kept so Ctrl-C still raises SIGINT.  cbreak
        is entered with TCSANOW: `tty.setcbreak`'s default, TCSAFLUSH,
        discards the input the terminal holds, which is the rest of a key
        of several bytes.  Ctrl-D, a literal 0x04 in cbreak, is the end of
        input."""
        try:
            import termios
            import tty
        except ImportError as exc:  # pragma: no cover — unlikely on Unix
            return f"termios/tty unavailable: {exc}"
        try:
            old = termios.tcgetattr(fd)
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return f"tcgetattr failed: {exc}"
        # The read's error wins over the restore's, which is less
        # actionable; a restore failure after a good read is still an Err.
        restore_exc: Exception | None = None
        try:
            try:
                tty.setcbreak(fd, termios.TCSANOW)
                got = os.read(fd, 1)
            finally:
                try:
                    termios.tcsetattr(fd, termios.TCSADRAIN, old)
                except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
                    restore_exc = exc
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return f"raw-mode read failed: {exc}"
        if restore_exc is not None:
            return f"raw-mode restore failed: {restore_exc}"
        return got[0] if got and got != b"\x04" else -1

    def next_stdin_byte(*, key: bool) -> int | str:
        """The next byte of standard input, -1 at its end, or a failure's
        sentence: the given input's, a held key's, or the process's.  A
        Windows console is read through its own reader, a line as it is
        and a key with `msvcrt.getwch()`; a Unix terminal is read as it
        is, or as a key in cbreak mode when *key*; anything else, a pipe
        or a file, through its descriptor."""
        if stdin_given is not None:
            return read_one(stdin_given.read)
        if held_key:  # pragma: no cover — Windows-only
            first = held_key[0]
            del held_key[0]
            return first
        console = stdin_console()
        if console is not None:
            return read_console_key() if key else read_one(console.read)
        try:
            fd = sys.stdin.fileno()
        except Exception as exc:  # noqa: BLE001 — host boundary; any failure becomes Result.Err
            return f"stdin.fileno() failed: {exc}"
        if key and sys.platform != "win32" and os.isatty(fd):
            return read_terminal_key(fd)
        return read_one(lambda size: os.read(fd, size))

    def byte_or_err(caller: wasmtime.Caller, got: int | str) -> int:
        return got if isinstance(got, int) else _alloc_result_err_string(caller, got)

    def host_read_stdin_byte(caller: wasmtime.Caller) -> int:
        return byte_or_err(caller, next_stdin_byte(key=False))

    def host_read_key_byte(caller: wasmtime.Caller) -> int:
        return byte_or_err(caller, next_stdin_byte(key=True))

    byte_type = wasmtime.FuncType([], [wasmtime.ValType.i32()])
    own["read_stdin_byte"] = (byte_type, host_read_stdin_byte)
    own["read_key_byte"] = (byte_type, host_read_key_byte)

    # Host function: vera.get_env(ptr, len) -> i32  [Option<String>]
    def host_get_env(
        caller: wasmtime.Caller, ptr: int, length: int,
    ) -> int:
        name = _read_wasm_string(caller, ptr, length)
        if env_vars is not None:
            value = env_vars.get(name)
        else:
            value = os.environ.get(name)
        if value is not None:
            return _alloc_option_some_string(caller, value)
        return _alloc_option_none(caller)

    get_env_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
        [wasmtime.ValType.i32()],
    )
    own["get_env"] = (get_env_type, host_get_env)

    # -----------------------------------------------------------------
    # Contract violation reporting
    # -----------------------------------------------------------------

    # Host function: vera.contract_fail(ptr: i32, len: i32) -> ()
    # Stores the violation message so it can be reported on trap.
    last_violation: list[str] = []

    def host_contract_fail(
        caller: wasmtime.Caller, ptr: int, length: int,
    ) -> None:
        last_violation.clear()
        # Safe-decoded via `_read_wasm_string` so a corrupt violation message
        # itself doesn't crash with a `UnicodeDecodeError` and mask the
        # underlying contract violation that triggered the trap (#589 / #592).
        last_violation.append(_read_wasm_string(caller, ptr, length))

    contract_fail_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
        [],
    )
    own["contract_fail"] = (contract_fail_type, host_contract_fail)

    # Host function: vera.trap(kind: i32, ptr: i32, len: i32) -> ()  (#1479)
    # The one signal every named check calls immediately before its
    # `unreachable`: the kind as a code (`vera.trap_registry.TRAP_KINDS`) and
    # the check's own message, when it carries one, as an interned
    # (ptr, len).  `_classify_trap` then reports that kind, message and Fix
    # instead of the generic `unreachable` the instruction alone produces —
    # the channel #808 opened for overflow, carrying every kind at once so
    # naming a trap never needs an import of its own.
    last_trap: list[tuple[int, str]] = []

    def host_trap(
        caller: wasmtime.Caller, code: int, ptr: int, length: int,
    ) -> None:
        last_trap.clear()
        message = _read_wasm_string(caller, ptr, length) if length else ""
        last_trap.append((code, message))

    trap_type = wasmtime.FuncType(
        [wasmtime.ValType.i32(), wasmtime.ValType.i32(),
         wasmtime.ValType.i32()],
        [],
    )
    own["trap"] = (trap_type, host_trap)

    # The stores the family binders populate, created here so the shared
    # `host_decref_handle` below closes over them and ExecuteResult reads
    # them back: the fused-async futures (#841).
    _future_store: dict[int, "Future[tuple[bool, str]]"] = {}

    # The module's own imports, by the family of the registry row each is
    # an instance of: what is bound, and the decref hook's families.
    imports = [(imp.module, imp.name or "") for imp in module.imports]
    families = imported_families(imports)

    # #573: Phase 2c destructor host import.  A fused-async future keeps
    # an entry in a Python store and registers its wrapper with the wrap
    # table; every other value is a plain heap object of the module's own
    # and never enters it.  It is bound when the module declares it, which
    # a wrapped handle's use does; the body cancels and evicts the future.
    def host_decref_handle(
        _caller: wasmtime.Caller, kind: int, handle: int,
    ) -> None:
        # #841: Future (kind=4) — an unawaited future whose wrapper
        # became unreachable.  Cancel it if it hasn't started (a
        # running fetch just completes into a dropped Future) and
        # evict the store entry.
        if kind == 4 and "async" in families:
            fut = _future_store.pop(handle, None)
            if fut is not None:
                fut.cancel()

    own["host_decref_handle"] = (
        wasmtime.FuncType(
            [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
            [],
        ),
        host_decref_handle,
    )

    # Every import the module declares, bound through the binder of its
    # row's family (#735); an import no row declares, or one no binder
    # defines, is a HostBindingError naming the row.
    env = HostEnv(
        own=own, env_vars=env_vars,
        future_store=_future_store, host_store_refs=_host_store_refs,
    )
    bind_host_imports(linker, imports, env)
    _async_executor = env.executor
    instance = linker.instantiate(store, module)

    def _peak_heap_bytes() -> int:
        """Read the exported ``$heap_ptr`` global (bump high-water mark).

        #706: the GC heap stat the reclamation tests use to confirm
        transient Map / Set blocks are reclaimed.  Returns 0
        for modules compiled without the GC runtime (no ``heap_ptr``
        export).
        """
        hp = instance.exports(store).get(runtime_export("heap_ptr"))
        if not isinstance(hp, wasmtime.Global):
            return 0
        val = hp.value(store)
        return val if isinstance(val, int) else 0

    def _work_counts() -> dict[str, int]:
        """The work counters the module exports (`VERA_WORK_COUNTERS`), by
        name; empty for a module compiled without them."""
        exports = instance.exports(store)
        counts: dict[str, int] = {}
        for name in WORK_COUNTERS:
            counter = exports.get(runtime_export("work." + name))
            if isinstance(counter, wasmtime.Global):
                val = counter.value(store)
                if isinstance(val, int):
                    counts[name] = val
        return counts

    # Determine function to call.
    #
    # #1183: falling through to `exports[0]` is a convenience for the
    # single-function file that never declared a `main` — NOT a licence to
    # substitute a different function for one the user actually wrote.  If
    # the entry that would run was DECLARED and then dropped by the #1100
    # skip propagation, running a sibling would print that sibling's answer
    # under exit 0 with nothing on stderr: a silent wrong result, which is
    # the one outcome the loud-skip design exists to prevent.  Refuse.
    refused = refused_entry(result, fn_name)
    if refused is not None:
        raise RuntimeError(dropped_entry_message(refused, result))
    auto_selected = False
    if fn_name is None:
        # Try "main" first, then first export
        if "main" in result.exports:
            fn_name = "main"
        elif result.exports:
            fn_name = result.exports[0]
            auto_selected = True
        else:
            raise RuntimeError(no_entry(result))

    func = instance.exports(store).get(fn_name)
    if func is None or not isinstance(func, wasmtime.Func):
        private = private_entry(result, fn_name)
        if private is not None:
            raise RuntimeError(
                f"Function {private} and cannot be called directly.")
        exports_str = ", ".join(result.exports) if result.exports else "(none)"
        raise RuntimeError(
            f"Function '{fn_name}' not found in exports. "
            f"Available: {exports_str}"
        )

    # What the function is called with: `call_export` builds each argument
    # that lives in the module's heap, and roots it, when it makes the call.
    call_args: list[HostArgument] = []

    if any(has_no_wasm_representation(t) and not erases_to_unit(t)
           for t in result.fn_params.get(fn_name, ())):
        # #1909: the function's signature declares no such parameter, so a
        # call would enter the body, which no caller can reach.
        raise ArgumentRefusal(
            f"Function '{fn_name}' takes a parameter of type Never, which "
            "has no value, so nothing can call it."
        )

    if http_request is not None:
        # #305: the handler's one argument is the `Request` the module
        # makes of what the driver read, below.
        _check_count(fn_name, len(parameters_taken(result, fn_name)), 1)
    else:
        try:
            call_args = host_arguments(
                result, fn_name, args, raw_args,
                check_int_args=check_int_args)
        except ArgumentRefusal as exc:
            if args or raw_args is not None:
                raise
            # Called with nothing: say how arguments are given.
            chosen = (
                f"\n\nNo 'main' function found. "
                f"'{fn_name}' was selected as the first export."
                if auto_selected else "")
            raise ArgumentRefusal(
                f"{exc}{chosen}"
                f"\n\nAvailable exports: {', '.join(result.exports)}"
                f"\n\nTo call a specific function with arguments:"
                f"\n\n  vera run <file> --fn {fn_name} -- <args>") from None

    http_response: dict[str, object] | None = None
    http_bad_request: str | None = None
    http_bad_response: str | None = None

    def _ended(*, exit_code: int) -> ExecuteResult:
        """The result of a program that ended without returning and without
        failing: everything it wrote and its exit code.  The
        host stores' sizes are read here too (#573), so a test can see what
        was reclaimed before the program ended."""
        return ExecuteResult(
            value=None,
            stdout=_stdout_text(),
            stderr=_stderr_text(),
            exit_code=exit_code,
            host_store_sizes={
                k: len(v) for k, v in _host_store_refs.items()
            },
            peak_heap_bytes=_peak_heap_bytes(),
            work=_work_counts(),
        )

    try:
        try:
            # InstanceCaller implements the exact caller protocol the heap
            # helpers use (export lookup + store-context delegation); the
            # cast is the contained alternative to retyping every helper.
            ic = cast("wasmtime.Caller", InstanceCaller(store, instance))
            if http_request is None:
                raw_result = call_export(ic, func, call_args)
            else:
                raw_result = None
                request = call_vera_request(
                    ic, http_request.method, http_request.path,
                    http_request.fields, http_request.body)
                if isinstance(request, str):
                    http_bad_request = request
                else:
                    raw_result = call_export(ic, func, [request])
                    assert isinstance(raw_result, int)  # noqa: S101 — a `Response`
                    response = call_vera_response(
                        ic, result.adt_layouts["Response"]["Response"],
                        raw_result, head=http_request.method == b"HEAD")
                    if isinstance(response, str):
                        http_bad_response = response
                    else:
                        http_response = response
        finally:
            # #841: tear the worker pool down on every exit path.
            # Pending (never-started) futures are cancelled; in-flight
            # requests are waited out (bounded by _HTTP_TIMEOUT) —
            # matching eager semantics, where the program could not
            # have ended before its issued requests completed.  A
            # KeyboardInterrupt re-raises after the shutdown, landing
            # in the exit-130 handler below.
            try:
                if _async_executor is not None:
                    _async_executor.shutdown(wait=True, cancel_futures=True)
            finally:
                # #1731: the run has written its last byte.  Inside the
                # boundary, as a live write is, so a stream that fails here
                # is reported as one that failed there.
                live_stdout.finish()
                live_stderr.finish()
    except KeyboardInterrupt:
        # Ctrl-C arriving while a host import is on the stack (e.g.
        # ``IO.sleep``'s ``time.sleep`` or ``IO.read_char``'s blocking
        # read).  Python raises ``KeyboardInterrupt`` in the host
        # callback; wasmtime's trampoline catches it (as a
        # ``BaseException``), unwinds the wasm call safely, and
        # re-raises the original ``KeyboardInterrupt`` here — so it
        # lands as a bare ``KeyboardInterrupt`` at this call site
        # rather than escaping the process or arriving wrapped in a
        # ``Trap``.  Map it to the conventional SIGINT exit code (130
        # = 128 + signal-2), preserving captured stdout/stderr
        # exactly as an ``IO.exit`` does.
        #
        # #599: this single handler replaces four per-host-import
        # ``except KeyboardInterrupt`` guards
        # (one in ``host_sleep``, three across the platform branches of
        # the host that then served ``IO.read_char``, whose blocking read
        # is now ``IO.read_key_byte``'s).  Those guards existed because the
        # ``wasmtime<45`` trampoline caught only ``Exception``, so a
        # raw ``KeyboardInterrupt`` (a ``BaseException``) escaped into
        # Rust with an undefined ABI return value and aborted with a
        # libmalloc SIGABRT (#595).  ``KeyboardInterrupt`` had to be
        # laundered into an ``Exception`` to be caught.
        # wasmtime-py 45.0.0 ([bytecodealliance/wasmtime-py#337],
        # `except Exception` → `except BaseException`) makes the raw
        # propagation safe, so the mapping moves to one place.
        return _ended(exit_code=130)
    except Exception as exc:
        # The trap that follows a recorded exit code is that exit.
        if exit_codes:
            return _ended(exit_code=exit_codes[-1])

        # Convert wasmtime traps to a WasmTrapError carrying:
        #   * the captured stdout/stderr, so the CLI can surface output
        #     written before the trap (#522 — previously discarded);
        #   * a Vera-native classification of the trap reason, so the
        #     CLI can present "Integer division by zero" instead of
        #     "Runtime contract violation: ... wasm trap: integer
        #     divide by zero" (#516 Stage 1 — previously every trap
        #     was relabelled "Runtime contract violation").
        # WasmTrapError is a RuntimeError subclass, so existing
        # ``except RuntimeError`` blocks remain backward-compatible.
        # #1302 — the conversion is keyed on the BOUNDARY, not on the
        # exception's type.  The guarded region is the guest invocation
        # plus the executor teardown in its ``finally``, so anything
        # arriving here is a wasmtime trap, a host callback that raised
        # (wasmtime's trampoline re-raises those unchanged), or a
        # failure tearing the worker pool down.  Every compiler phase
        # has already finished, so none of it can be a compiler bug
        # reaching the user as a Vera error.
        #
        # The teardown is inside the boundary deliberately.  Moving it
        # out while keeping #841's "runs on every exit path" contract
        # means attaching the ``finally`` to THIS try instead, which
        # inverts the order: the handler below would read
        # ``output_buf`` before the pool is joined, losing whatever an
        # in-flight worker writes during ``shutdown(wait=True)``.
        # Leaving it inside costs little — ``shutdown`` does not
        # surface worker exceptions (those stay on their futures), so a
        # failure there is a genuine host-side failure during execution
        # and ``host_error`` is the right shape for it.  Keying on the type
        # name instead meant a ``ValueError`` from a host binding — a
        # deliberate refusal from a host binding — skipped the branch entirely and escaped as a raw
        # Python traceback, dropping the captured streams on the way
        # out.  ``host_print``'s invariant ("a user-level program must
        # never produce a Python traceback regardless of what it does")
        # holds for every host import, not just the decoding ones.
        exc_name = type(exc).__name__
        if exc_name in ("Trap", "WasmtimeError"):
            # #516 Stage 3 (#547) — _classify_trap now returns
            # (kind, description, fix).  The Fix paragraph is
            # canned per-kind text (empty string for the kinds that
            # don't admit a generic suggestion: contract_violation /
            # unknown).
            kind, message, fix = _classify_trap(
                exc, last_violation, last_trap,
                instruction=trapping_instruction(exc, result.wasm_bytes),
            )
        else:
            # Diagnostic escape hatch (ENVIRONMENT.md,
            # ``VERA_DEBUG_HOST_ERRORS``).  The conversion keeps the
            # sentence and drops the Python frames, which is right for
            # someone running a Vera program and wrong for someone
            # debugging the host binding itself — the frames survive on
            # ``__cause__``, which serves a library caller and not a
            # person reading a terminal.  Setting the variable re-raises
            # the original untouched.  Same truthiness rule as
            # ``VERA_EAGER_GC``, the other ``VERA_*`` diagnostic knob.
            if flag_enabled("VERA_DEBUG_HOST_ERRORS"):
                raise
            kind, message, fix = _classify_host_error(exc)
        # #516 Stage 2 — resolve trap frames against the source map.
        # Pre-Stage-2 the user got a hex-offset wasmtime backtrace
        # in the exception message and nothing else; now they get
        # a structured list of (file, line) pairs they can act on.
        # A host-callback exception usually carries no frames at all,
        # which resolves to the empty list the field already allows.
        frames = _resolve_trap_frames(
            exc, result.fn_source_map, result.prelude_fn_names,
            result.fn_display_names,
        )
        raise WasmTrapError(
            message,
            stdout=_stdout_text(),
            stderr=_stderr_text(),
            kind=kind,
            frames=frames,
            fix=fix,
        ) from exc

    # Extract return value
    value: int | float | str | None
    if raw_result is None:
        value = None
    elif isinstance(raw_result, (tuple, list)):
        # Multi-value return (e.g. String/Array as (ptr, len)).  For
        # String returns we decode the UTF-8 bytes from linear memory
        # so callers (notably the CLI's `vera run` printer) see the
        # actual string instead of a bare heap pointer.  Array returns
        # keep the existing pointer-only fallback — their bytes-at-ptr
        # aren't UTF-8 and we'd need element-type-aware formatting to
        # render them meaningfully (separate scope).
        if (
            len(raw_result) == 2
            and fn_name in result.fn_string_returns
            and isinstance(raw_result[0], int)
            and isinstance(raw_result[1], int)
        ):
            ptr, length = raw_result[0], raw_result[1]
            memory_export = instance.exports(store).get(runtime_export("memory"))
            if limits is not None:
                value = _limited_text(
                    memory_export, store, ptr, length, limits.text_bytes)
            elif isinstance(memory_export, wasmtime.Memory):
                # `_read_string_export` decodes via `safe_utf8_decode`
                # (errors="replace") rather than the previous try/except →
                # pointer-fallback pattern (#589 / #592): the old fallback
                # silently mutated the return type from ``str`` to ``int`` on
                # invalid UTF-8, so a downstream consumer (CLI printer) printed
                # an integer where a string was expected — a worse footgun than
                # visible U+FFFD chars.  It returns ``None`` only when
                # ``(ptr, len)`` is out of bounds, in which case we fall back to
                # surfacing the raw pointer.
                decoded = _read_string_export(memory_export, store, ptr, length)
                if decoded is not None:
                    value = decoded
                else:  # pragma: no cover — out-of-bounds defensive path
                    value = ptr
            else:  # pragma: no cover — module without memory export
                value = ptr
        else:
            value = raw_result[0] if raw_result else None
    elif isinstance(raw_result, float):
        value = raw_result
    elif isinstance(raw_result, int):
        value = raw_result
    else:
        value = int(raw_result)

    return ExecuteResult(
        value=value,
        stdout=_stdout_text(),
        stderr=_stderr_text(),
        host_store_sizes={k: len(v) for k, v in _host_store_refs.items()},
        peak_heap_bytes=_peak_heap_bytes(),
        work=_work_counts(),
        http_response=http_response,
        http_bad_request=http_bad_request,
        http_bad_response=http_bad_response,
    )
