"""The value of a built-in's call on known arguments, by running it.

What a built-in returns for given arguments is said in one place, its own
compiled code.  :func:`value` compiles a one-line program around the
built-in and calls it, so the verifier states what the program itself will
compute (`SmtContext._known_call`, spec §6.4.2) and no second description
of the built-in exists to disagree with it.

Which built-ins qualify is read from the registry (:func:`signature`): a
pure, non-generic one whose parameters and result are `Bool`, `Int`,
`Nat`, `Byte` or `String`, and whose module imports nothing of the host
but the contract and trap signals.  No list names them.

There is no value where the call traps, uses more than a limit below, or
returns anything but a value of the declared type.  The limits are for each
call alone and are counted in bytes and fuel, so whether a call has a
value depends on the call: not on the clock, on what was asked before it,
or on the process's environment, whose `VERA_*` flags
are read as off (`vera.envflags.flags_off`).

:func:`read` is the same for the text of a value: what a program's text
says, for a type, is what the language's own ``parse_`` function gives for
it (spec §9.6.15), so the command line reads an argument by running that
function (`execute(raw_args=...)`, spec §12.6.2).
"""

from __future__ import annotations

import functools
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import TYPE_CHECKING

import wasmtime

from vera.envflags import flags_off
from vera.environment import TypeEnv
from vera.types import PrimitiveType, PureEffectRow

if TYPE_CHECKING:
    from vera.codegen import CompileResult

#: The most text the arguments of one call hold together, in UTF-8 bytes.
MAX_ARGUMENT_BYTES = 65_536

#: The most text the result of one call holds, in UTF-8 bytes.
MAX_RESULT_BYTES = 65_536

#: The most fuel one call uses: WebAssembly instructions, as wasmtime counts
#: them.
MAX_FUEL = 1_000_000_000

#: The most linear memory one call's module holds, in bytes (64 MiB).
MAX_MEMORY_BYTES = 64 * 1024 * 1024

#: The calls whose answers a process keeps, the least recently asked dropped
#: first.  Each holds at most the two text limits, so the whole is at most
#: 128 MiB, and a dropped answer is computed again.
CACHED_CALLS = 1_024

#: The host families a module may import from: the signals a check sends
#: before it traps.  Any other import is a value the host supplies, which
#: another run may not repeat.
_SIGNALS = frozenset({"contract", "trap"})

#: A known value: a `Bool`, an `Int`, `Nat` or `Byte`, or a `String`.
Value = bool | int | str

#: Whether a Python value is a value of each type a qualifying built-in
#: takes or returns.
_HOLDS: Mapping[str, Callable[[object], bool]] = {
    "Bool": lambda v: isinstance(v, bool),
    "Int": lambda v: _integer_in(v, -2**63, 2**63 - 1),
    "Nat": lambda v: _integer_in(v, 0, 2**63 - 1),
    "Byte": lambda v: _integer_in(v, 0, 255),
    "String": lambda v: isinstance(v, str),
}


def _integer_in(value: object, low: int, high: int) -> bool:
    return (isinstance(value, int) and not isinstance(value, bool)
            and low <= value <= high)


@functools.cache
def _functions() -> TypeEnv:
    """The registry's functions, as the checker reads them."""
    return TypeEnv()


def signature(name: str) -> tuple[tuple[str, ...], str] | None:
    """The parameter types and the result type of the built-in *name*, by
    name, where its record in the registry says a call on known arguments
    may be run; ``None`` otherwise."""
    info = _functions().functions.get(name)
    if (info is None or info.forall_vars
            or not isinstance(info.effect, PureEffectRow)):
        return None
    types = (*info.param_types, info.return_type)
    names = [t.name for t in types
             if isinstance(t, PrimitiveType) and t.name in _HOLDS]
    if len(names) != len(types):
        return None
    return tuple(names[:-1]), names[-1]


def value(name: str, arguments: tuple[Value, ...]) -> Value | None:
    """What the built-in *name* returns for *arguments*, or ``None`` where
    there is no value to state (see the module's docstring)."""
    known = signature(name)
    if known is None:
        return None
    parameters, _ = known
    if (len(parameters) != len(arguments)
            or not all(_HOLDS[p](a) for p, a in zip(parameters, arguments))):
        return None
    try:
        text = sum(len(a.encode("utf-8")) for a in arguments
                   if isinstance(a, str))
    except UnicodeEncodeError:
        return None  # a lone surrogate, which no `String` holds
    if text > MAX_ARGUMENT_BYTES:
        return None
    return _run(name, arguments)


@functools.lru_cache(maxsize=CACHED_CALLS)
def _run(name: str, arguments: tuple[Value, ...]) -> Value | None:
    """The run behind :func:`value`, whose checks *arguments* passed.

    An interrupt is an exception here, so it reaches the caller and is
    not kept as an answer."""
    from vera.codegen import execute
    from vera.codegen.api import RunLimits

    module = _module(name)
    known = signature(name)
    if module is None or known is None:
        return None
    try:
        with flags_off():
            result = execute(
                module, fn_name="known", args=list(arguments),
                limits=RunLimits(
                    fuel=MAX_FUEL, memory_bytes=MAX_MEMORY_BYTES,
                    text_bytes=MAX_RESULT_BYTES))
    except (RuntimeError, wasmtime.WasmtimeError, wasmtime.Trap):
        # A trap, a limit reached and a refused result are RuntimeErrors
        # of `execute`; a module that does not instantiate is wasmtime's.
        return None
    if result.exit_code is not None:
        # The module imports no way to exit, so this is the one exit code
        # `execute` gives by itself: an interrupt it turned into a result.
        raise KeyboardInterrupt
    got: object = result.value
    if known[1] == "Bool" and got in (0, 1):
        got = bool(got)
    if isinstance(got, (bool, int, str)) and _HOLDS[known[1]](got):
        return got
    return None


@functools.cache
def _module(name: str) -> CompileResult | None:
    """The built-in *name* compiled as the body of a function `known`;
    ``None`` where that module would read a value from the host.  Kept for
    each built-in asked about, so the registry bounds how many there are."""
    from vera.codegen.api import imported_families

    known = signature(name)
    if known is None:
        return None
    parameters, returns = known
    references = ", ".join(
        f"@{p}.{parameters[i + 1:].count(p)}" for i, p in enumerate(parameters))
    source = (
        f"public fn known({', '.join('@' + p for p in parameters)} -> @{returns})\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  {name}({references})\n}}\n")
    result = _compiled(source)
    if result is None:
        return None
    imports = wasmtime.Module(wasmtime.Engine(_config()), result.wasm_bytes).imports
    families = imported_families(
        (row.module, row.name or "") for row in imports)
    return result if families.keys() <= _SIGNALS else None


def _compiled(source: str) -> CompileResult | None:
    """*source* compiled with every flag read as off, or ``None`` where the
    compiler refuses it."""
    # Imported here: the solver's layer imports this module, and a run that
    # meets no known call needs no code generation.
    from vera.checker import typecheck_with_artifacts
    from vera.codegen import compile as generate
    from vera.parser import parse
    from vera.transform import transform
    from vera.typed import build

    with flags_off():
        program = transform(parse(source))
        diagnostics, artifacts = typecheck_with_artifacts(program, source)
        if any(d.severity == "error" for d in diagnostics):
            return None
        result = generate(build(program, [], artifacts), source)
    return result if result.ok else None


# =====================================================================
# The value a text writes
# =====================================================================

#: The built-in that reads the text of a value of each type, and the type of
#: the value it gives.  A `Byte` has no parsing function of its own: its text
#: is an `Int`'s, and the caller holds the value to the type's range.
_READERS: Mapping[str, tuple[str, str]] = {
    "Int": ("parse_int", "Int"),
    "Nat": ("parse_nat", "Nat"),
    "Byte": ("parse_int", "Int"),
    "Float64": ("parse_float64", "Float64"),
    "Bool": ("parse_bool", "Bool"),
}

#: The exit code by which a reader says that its output is the reason the
#: built-in gave for refusing the text.
_REFUSED = 1


@dataclass(frozen=True)
class Refused:
    """Why a text writes no value: the built-in's own ``Err``."""

    reason: str


def has_text(type_name: str) -> bool:
    """Whether :func:`read` reads the text of a value of the type."""
    return type_name in _READERS


def read(type_name: str, text: str) -> int | float | Refused:
    """The value *text* writes of a type :func:`has_text` names, as the
    host passes it (a `Bool` as 0 or 1), or why it writes none.  *text*
    holds no lone surrogate."""
    from vera.codegen import execute

    with flags_off():
        result = execute(_reader(*_READERS[type_name]), fn_name="read",
                         args=[text])
    if result.exit_code == _REFUSED:
        return Refused(result.stdout)
    if result.exit_code is not None:
        raise KeyboardInterrupt  # as in `_run`: `execute` made it a result
    assert isinstance(result.value, (int, float))  # noqa: S101
    return result.value


@functools.cache
def _reader(parse: str, gives: str) -> CompileResult:
    """The built-in *parse* compiled into a function `read` that returns the
    value of its ``Ok``, or prints its ``Err`` and exits."""
    result = _compiled(
        f"public fn read(@String -> @{gives})\n"
        "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
        f"{{\n  match {parse}(@String.0) {{\n"
        f"    Ok(@{gives}) -> @{gives}.0,\n"
        "    Err(@String) -> {\n      IO.print(@String.0);\n"
        f"      IO.exit({_REFUSED})\n    }}\n  }}\n}}\n")
    assert result is not None, parse  # noqa: S101
    return result


def _config() -> wasmtime.Config:
    config = wasmtime.Config()
    config.wasm_exceptions = True
    return config
