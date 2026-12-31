"""Vera command-line interface.

What each command takes is `vera.command_line.COMMANDS`, which the
command line is read against and the usage text (`USAGE`, `vera
--help`) and each `vera <command> --help` are rendered from (#1872).
"""

from __future__ import annotations

import contextlib
import json
import os
import sys
from collections.abc import Iterable, Mapping, Sequence
from pathlib import Path
from typing import TYPE_CHECKING, NoReturn, cast

from lark import Tree
from vera import command_errors, command_line
from vera.codegen.api import ArgumentRefusal, WasmTrapError
from vera.errors import (
    Diagnostic,
    VeraError,
    locate,
    partial_diagnostics,
)
from vera.introspect import builtins_payload, effects_payload, errors_payload
from vera.parser import decode_source, parse, read_source, says_no_file
from vera.runtime.output import write_output
from vera.transform import transform
from vera.typed import build as build_typed
from vera.wasm import float_print

if TYPE_CHECKING:
    from vera.ast import Program
    from vera.codegen.api import CompileResult, ExecuteResult
    from vera.resolver import ResolvedModule
    from vera.tester import FunctionTestResult, TrialResult
    from vera.verifier import VerifyResult
    from vera.waiting import AskedKind


def _is_int_str(s: str) -> bool:
    """Return True if *s* can be parsed as a Python int literal."""
    try:
        int(s)
        return True
    except ValueError:
        return False


_STDIN_PATHS: frozenset[str] = frozenset({"-", "/dev/stdin"})


def _load_and_parse(path: str) -> tuple[Path, str, Tree[object]]:
    """Read *path* once and return (logical_path, source, parse_tree).

    Using this helper avoids the double-read bug (#335): each caller used
    to call p.read_text() for the source string and then parse_file(path)
    which re-opened the same path.  For non-seekable inputs such as
    /dev/stdin the second open returns empty content.

    For stdin paths ("-" or "/dev/stdin") the source is read directly
    from ``sys.stdin`` and the returned logical path is
    ``Path.cwd() / "stdin.vera"`` rather than the raw special-file path.
    Reading ``sys.stdin`` directly (rather than ``Path("/dev/stdin")
    .read_text()``) is portable across Unix and Windows — Windows
    doesn't have a ``/dev/stdin`` filesystem entry, so the path-based
    read raised ``FileNotFoundError`` there pre-#640.  The CWD-relative
    logical path ensures callers use CWD for module resolution
    (ModuleResolver _root) and produce sensible default output names
    (stdin.wasm) rather than erroneously resolving imports under
    ``/dev/`` or writing output to ``/dev/stdin.wasm``.  Diagnostics
    still reference the original *path* string for readable error
    locations.
    """
    if path in _STDIN_PATHS:
        source = _read_stdin(path)
        p = Path.cwd() / "stdin.vera"
    else:
        raw_p = Path(path)
        try:
            source = read_source(raw_p, file=path)
        except FileNotFoundError:
            raise  # E900, as each command's own handler reports it
        except OSError as err:
            raise _own_file_refused(path, err) from err
        p = raw_p
    tree = parse(source, file=path)
    return p, source, tree


def _own_file_refused(path: str, error: OSError) -> VeraError:
    """The refusal a command reports when the read of its own file *path*
    raised *error*, other than ``FileNotFoundError`` (#1919): E900 where
    the error says no file is there (a component that is not a directory, a
    loop of links, a name too long for any file), naming the error, and
    E913 where it says the file cannot be read.  Each command prints it as
    it prints any ``VeraError``, in its own text or ``--json`` envelope."""
    if says_no_file(error):
        return VeraError(command_errors.file_not_found(
            path, description=(
                f"file not found: {path}: {error.strerror or error}")))
    return VeraError(command_errors.source_unreadable(path, error))


def _read_stdin(path: str) -> str:
    """The source on stdin, as ``sys.stdin.read()`` reads it, its bytes
    decoded by ``decode_source`` so a source that is not UTF-8 is E024
    under *path* (#1666) rather than the codec's error.

    CPython reads stdin with universal newlines on Windows and with none
    elsewhere, so the text is the one ``sys.stdin.read()`` returned.  A
    replaced stream with no ``buffer`` (a test's ``StringIO``) holds text
    already.
    """
    buffer = getattr(sys.stdin, "buffer", None)
    if buffer is None:
        return sys.stdin.read()
    text = decode_source(buffer.read(), path)
    if os.name == "nt":
        text = text.replace("\r\n", "\n").replace("\r", "\n")
    return text


# ---------------------------------------------------------------------------
# The --json envelopes
# ---------------------------------------------------------------------------
#
# One function per envelope shape, which the command that prints the shape
# calls.  tests/pipeline.py builds each stage's envelope with these same
# functions, so a test that reads a stage's envelope reads what the command
# prints for the same result, whatever the result holds.


def json_value(value: object, *, zero_sign: bool) -> object:
    """Normalise *value* for a ``--json`` envelope (#2009).

    A non-finite ``Float64`` becomes the string ``float_to_string`` gives
    (``"nan"``, ``"inf"`` or ``"-inf"``) and a finite one stays a JSON
    number.  *zero_sign* is ``float_print.json_float``'s: a result is
    written with ``-0.0`` as ``0.0`` (#1978), and a trial's argument keeps
    the sign because it is the input that reproduces the failure.  Lists,
    tuples and dicts are walked recursively so nested ``Float64`` values
    follow the same rule.
    """
    if isinstance(value, float):
        return float_print.json_float(value, zero_sign=zero_sign)
    if isinstance(value, list):
        return [json_value(item, zero_sign=zero_sign) for item in value]
    if isinstance(value, tuple):
        return tuple(json_value(item, zero_sign=zero_sign) for item in value)
    if isinstance(value, dict):
        return {k: json_value(v, zero_sign=zero_sign)
                for k, v in value.items()}
    return value


def dump_envelope(payload: object, *, indent: int | None = 2) -> str:
    """Serialise a ``--json`` envelope as strict RFC 8259 JSON (#2009).

    Passes ``allow_nan=False`` so a non-finite ``float`` that escaped
    :func:`json_value` raises ``ValueError`` at the writer rather than
    emitting invalid ``NaN`` or ``Infinity`` tokens.
    """
    return json.dumps(payload, indent=indent, allow_nan=False)


def diagnostics_envelope(
    path: str | None,
    errors: Sequence[Diagnostic],
    warnings: Sequence[Diagnostic],
) -> dict[str, object]:
    """``vera check --json``'s envelope: *errors*, then *warnings*.

    ``vera verify --json`` and ``vera compile --json`` print it too for a
    program they refuse before they can report a result of their own: one
    the parser or the check refuses, and, for ``compile``, one code
    generation refuses.
    """
    return {
        "ok": len(errors) == 0,
        "file": path,
        "diagnostics": [e.to_dict() for e in errors],
        "warnings": [w.to_dict() for w in warnings],
    }


def verify_envelope(
    path: str | None,
    result: VerifyResult,
    errors: Sequence[Diagnostic],
    warnings: Sequence[Diagnostic],
    *,
    timeout_ms: int | None,
    default_file: str | None,
) -> dict[str, object]:
    """``vera verify --json``'s envelope for a program the verifier ran on.

    *errors* and *warnings* are every diagnostic of the run, the check's
    first.  *timeout_ms* is the per-query budget as the caller gave it,
    reported as the verifier resolved it, and *default_file* is the file an
    obligation reified with none is reported against.
    """
    from vera.smt import resolve_timeout_ms

    s = result.summary
    return {
        "ok": len(errors) == 0,
        "file": path,
        "diagnostics": [e.to_dict() for e in errors],
        "warnings": [w.to_dict() for w in warnings],
        "verification": {
            "tier1_verified": s.tier1_verified,
            "tier3_runtime": s.tier3_runtime,
            "total": s.total,
            # #1345: assumptions counted BESIDE the tiers.  Absent
            # from this object, an `assume` was counted nowhere at
            # all, so a consumer could not tell a proof from a
            # promise.
            "assumptions": s.assumptions,
            # #1350: the budget these tiers were measured under.  A
            # tier near the budget is host-sensitive, so a summary
            # that does not say which budget produced it cannot be
            # compared against another machine's.
            "timeout_ms": resolve_timeout_ms(timeout_ms),
        },
        # #967: expose the reified obligation stream the summary is
        # derived from, so a machine consumer can reproduce or refine
        # the tier counts (location mirrors a diagnostic's shape).
        "obligations": [
            {
                "kind": o.kind,
                "status": o.status,
                "description": o.expr_text,
                "location": {
                    "line": o.line,
                    "column": o.column,
                    # The obligation's OWN file, so a consumer can
                    # join it to its diagnostic on (file, line,
                    # column) (PR #974 review).  That join assumed
                    # every obligation belonged to the entry program
                    # and stamped `str(p)` on all of them, which was
                    # true only while the verifier reported
                    # everything against the entry buffer; once an
                    # imported generic's clone reports against its
                    # own module (#1220), a stamped entry path both
                    # broke the join and named a line the entry file
                    # does not have.  The verifier normalizes the
                    # path it is handed (`verify(..., file=str(p))`),
                    # so a main-file obligation still carries exactly
                    # the `str(p)` diagnostics carry; the fallback
                    # covers only an obligation reified with no file
                    # at all, which a run given `path` does not
                    # produce.
                    **(
                        {"file": o.file or default_file}
                        if path else {}
                    ),
                },
                **({"error_code": o.error_code} if o.error_code else {}),
            }
            for o in result.obligations
        ],
    }


def compile_envelope(
    path: str | None,
    exports: list[str],
    warnings: Sequence[Diagnostic],
) -> dict[str, object]:
    """``vera compile --json``'s envelope for a module it built."""
    return {
        "ok": True,
        "file": path,
        "exports": exports,
        "diagnostics": [],
        "warnings": [w.to_dict() for w in warnings],
    }


def compile_failure_envelope(
    path: str | None,
    refusal: Diagnostic,
    warnings: Sequence[Diagnostic],
    extra: dict[str, object] | None = None,
) -> dict[str, object]:
    """``vera compile --json``'s envelope for a module it built and refuses
    to hand over: the *refusal*, then *warnings*.  *extra* goes between
    ``file`` and ``diagnostics`` (the zero-export refusal adds
    ``"exports": []``)."""
    payload: dict[str, object] = {"ok": False, "file": path}
    if extra:
        payload.update(extra)
    payload["diagnostics"] = [refusal.to_dict()]
    payload["warnings"] = [w.to_dict() for w in warnings]
    return payload


def no_exports_refusal(
    path: str | None, program: Program, result: CompileResult,
) -> Diagnostic | None:
    """E905, the refusal of a module that declares a public entry point and
    exports nothing, or ``None`` when *program* and its *result* are not that
    (#1183).

    Such a module is a failed compile: the artifact cannot be called at all,
    and reporting "Compiled: out.wasm (0 functions exported)" over it is a
    green light on an unusable output.  Gated on a public NON-GENERIC
    declaration existing, because three shapes export nothing by design and
    must stay successful: a file of private helpers, a cross-module generic
    library (a `forall` template has no monomorphic body to export: its
    importers instantiate it), and a library whose public functions leave a
    `State<T>` cell to their caller's handler (E914).
    """
    from vera.ast import FnDecl
    from vera.codegen import unhandled_state_refusal

    entry_candidates = [
        tld.decl.name
        for tld in program.declarations
        if isinstance(tld.decl, FnDecl)
        and tld.visibility == "public"
        and not tld.decl.forall_vars
        and unhandled_state_refusal(result, tld.decl.name) is None
    ]
    if not (entry_candidates and not result.exports):
        return None
    declared = "".join(f"  - {n}\n" for n in entry_candidates)
    return command_errors.no_exports(path, (
        "No exported functions — the compiled module has no entry "
        "points.\n"
        f"\nDeclared public functions:\n{declared}"
        "\nA public function whose body (or a callee's body) could "
        "not be compiled is dropped from the module with a "
        "diagnostic above; fix the reported construct to restore "
        "the export."
    ))


def run_refusal_envelope(
    path: str | None, errors: Sequence[Diagnostic],
) -> dict[str, object]:
    """``vera run --json``'s envelope for a program it refuses before
    running it: the parser's, the check's or code generation's *errors*."""
    return {
        "ok": False,
        "file": path,
        "diagnostics": [e.to_dict() for e in errors],
    }


def run_envelope(
    path: str | None,
    fn_name: str | None,
    exports: list[str],
    exec_result: ExecuteResult,
    warnings: Sequence[Diagnostic],
) -> dict[str, object]:
    """``vera run --json``'s envelope for a call that returned: the function
    called (*fn_name*, or the entry *exports* give), its value and output,
    and code generation's *warnings*."""
    result_dict: dict[str, object] = {
        "ok": True,
        "file": path,
        "function": fn_name or (
            "main" if "main" in exports
            else exports[0] if exports else None
        ),
        # A non-finite `Float64` is its `float_to_string` text ("nan", "inf",
        # "-inf") and a finite one is a JSON number with `-0.0` normalised to
        # `0.0` (#1978, #2009).
        "value": json_value(exec_result.value, zero_sign=False),
        "stdout": exec_result.stdout,
    }
    if exec_result.stderr:
        result_dict["stderr"] = exec_result.stderr
    if exec_result.exit_code is not None:
        result_dict["exit_code"] = exec_result.exit_code
    # #1183: the machine-readable half of the "Compilation notes"
    # block — a JSON consumer must be able to see that functions
    # were dropped from the module it just ran.  Present only when
    # non-empty, so an ordinary run's envelope is unchanged.
    if warnings:
        result_dict["warnings"] = [
            w.to_dict() for w in warnings
        ]
    return result_dict


def trap_sources(
    file: str, source: str, modules: Iterable[ResolvedModule],
) -> dict[str, str]:
    """The source texts a trap's frames can name, by file: the program's
    (*file*, *source*) and each of the *modules* it imports."""
    return {file: source, **{str(m.file_path): m.source for m in modules}}


def trap_diagnostic(
    path: str | None, exc: WasmTrapError,
    sources: Mapping[str, str] | None = None, *, width: int | None = None,
) -> Diagnostic:
    """E800 for a call that trapped: the trap's message and its kind's fix,
    located at the first function of the program's own its backtrace
    names, quoting its line from *sources* (:func:`trap_sources`).  *width*
    wraps the fix, one paragraph, for a terminal (#547): the text form
    indents it four columns, so 72 keeps it within 76."""
    fix = exc.fix
    if width is not None and fix:
        import textwrap

        fix = textwrap.fill(fix, width=width)
    return command_errors.runtime_trap(
        path, str(exc), fix=fix, frames=exc.frames, sources=sources)


def trap_envelope(
    path: str | None, exc: WasmTrapError,
    sources: Mapping[str, str] | None = None,
) -> dict[str, object]:
    """``vera run --json``'s envelope for a call that trapped, with the
    output the program wrote before the trap."""
    diag = trap_diagnostic(path, exc, sources).to_dict()
    # #516 Stage 1: the trap's kind, always present.
    diag["trap_kind"] = exc.kind
    # #516 Stage 2 — structured backtrace.  Always present (possibly an
    # empty list) so JSON consumers can iterate `diag["frames"]` without
    # `.get(..., [])` ceremony; `frames` is structural, not optional
    # content like `stdout`.  Each frame is a `TrapFrame` dataclass,
    # converted to a dict at the JSON serialisation boundary so the wire
    # format stays the same as before the dataclass refactor.
    diag["frames"] = [f.to_dict() for f in exc.frames]
    # #516 Stage 3 (#547) — the per-kind Fix paragraph.  Always present for
    # shape stability, unlike a compile-time diagnostic's, which `to_dict`
    # omits when empty: empty for the kinds that admit no generic suggestion
    # (`contract_violation` and `host_error`, whose descriptions carry the
    # remediation; `unknown`).
    diag["fix"] = exc.fix
    envelope: dict[str, object] = {
        "ok": False,
        "file": path,
        "diagnostics": [diag],
    }
    if exc.stdout:
        envelope["stdout"] = exc.stdout
    if exc.stderr:
        envelope["stderr"] = exc.stderr
    return envelope


def cmd_parse(path: str) -> int:
    """Parse a .vera file and print the parse tree."""
    try:
        _p, _source, tree = _load_and_parse(path)
        print(tree.pretty())
        return 0
    except FileNotFoundError:
        print(command_errors.file_not_found(path).format(), file=sys.stderr)
        return 1
    except VeraError as exc:
        print(exc.diagnostic.format(), file=sys.stderr)
        return 1


def cmd_check(
    path: str,
    as_json: bool = False,
    quiet: bool = False,
    explain_slots: bool = False,
) -> int:
    """Parse, transform, and type-check a .vera file."""
    try:
        # INSIDE the try, as in `cmd_verify`: a function-scope import that fails
        # (a broken `z3` wheel reached through `vera.checker`) must become an
        # envelope, not a raw traceback past the backstop (#1361 review).
        from vera.ast import FnDecl, format_type_expr
        from vera.checker import typecheck
        from vera.checker.core import typecheck_with_artifacts
        from vera.resolver import ModuleResolver
        from vera.slots import (
            fn_scopes,
            format_slot_table,
            slot_table,
            slot_table_dict,
        )

        p, source, tree = _load_and_parse(path)
        program = transform(tree)


        # Resolve imports (C7a)
        resolver = ModuleResolver(_root=p.parent)
        resolved = resolver.resolve_imports(program, p)
        resolve_diags = resolver.errors

        if explain_slots:
            # #1208: the slot table is a NAMING question, so it is answered
            # against the checker's own alias table
            # (``CheckArtifacts.alias_env``) rather than a syntactic rebuild.
            # Only this flag pays for the artifact-collecting check; a plain
            # ``vera check`` keeps the cheaper entry point, and the
            # diagnostics are the same list either way.
            check_diags, artifacts = typecheck_with_artifacts(
                program, source, file=str(p), resolved_modules=resolved,
            )
        else:
            check_diags = typecheck(
                program, source, file=str(p), resolved_modules=resolved,
            )
        diagnostics = resolve_diags + check_diags

        errors = [d for d in diagnostics if d.severity == "error"]
        warnings = [d for d in diagnostics if d.severity == "warning"]

        # Build slot environment tables (only on success)
        slot_sections: list[str] = []
        slot_json: list[dict[str, object]] = []
        if explain_slots and not errors:
            for top in program.declarations:
                if not isinstance(top.decl, FnDecl):
                    continue
                # Every function, `where`-block helpers included (#1217): a
                # helper resets the slot namespace, so its De Bruijn ordering
                # is its own question and the parent's table answers none of
                # it.  `fn_scopes` pairs each with the type parameters in
                # scope OVER it — the parent's `forall` variables reach the
                # helper, and they shadow same-named module aliases there too.
                blocks: list[str] = []
                for decl, in_scope, name_path in fn_scopes(top.decl):
                    # The ENTRY module's env (these are its own top-level
                    # declarations), plus the type parameters in scope —
                    # which shadow same-named module aliases, exactly as they
                    # do for the checker that bound these slots.
                    table = slot_table(
                        decl.params, artifacts.alias_env, in_scope,
                    )
                    params_str = (
                        ", ".join(format_type_expr(te) for te in decl.params)
                        + " -> "
                        + format_type_expr(decl.return_type)
                    )
                    if as_json:
                        slot_json.append(
                            slot_table_dict(".".join(name_path), table))
                    else:
                        blocks.append(format_slot_table(
                            decl.name, params_str, table,
                            len(name_path) - 1,
                        ))
                # One section per TOP-LEVEL function: its helpers belong to
                # it, so they print inside its block rather than as peers
                # separated by a blank line.
                if blocks:
                    slot_sections.append("\n".join(blocks))

        if as_json:
            result = diagnostics_envelope(path, errors, warnings)
            if explain_slots:
                result["slot_environments"] = slot_json  # [] on error
            print(dump_envelope(result, indent=2))
            return 1 if errors else 0

        for w in warnings:
            print(f"warning: {w.format()}", file=sys.stderr)

        if errors:
            for e in errors:
                print(e.format(), file=sys.stderr)
            return 1

        if not quiet:
            print(f"OK: {path}")

        if slot_sections:
            print()
            print("Slot environments (index 0 = last occurrence in signature):")
            print()
            for section in slot_sections:
                print(section)
                print()

        return 0
    except FileNotFoundError:
        # The sibling handlers are inside the backstop's reach too (#1361
        # review): their own `print` / `json.dumps` / `to_dict` can raise, and an
        # unenveloped handler failing mid-report is the same empty stdout as no
        # handler at all.
        try:
            missing = command_errors.file_not_found(path)
            if as_json:
                err_result = diagnostics_envelope(path, [missing], [])
                if explain_slots:
                    err_result["slot_environments"] = []
                print(dump_envelope(err_result, indent=2))
                return 1
            print(missing.format(), file=sys.stderr)
            return 1
        except Exception as inner:  # noqa: BLE001 — envelope backstop
            return _internal_error_envelope(
                path, inner, doing='checking', as_json=as_json)
    except VeraError as exc:
        # The sibling handlers are inside the backstop's reach too (#1361
        # review): their own `print` / `json.dumps` / `to_dict` can raise, and an
        # unenveloped handler failing mid-report is the same empty stdout as no
        # handler at all.
        try:
            if as_json:
                err_result = diagnostics_envelope(path, [exc.diagnostic], [])
                if explain_slots:
                    err_result["slot_environments"] = []
                print(dump_envelope(err_result, indent=2))
                return 1
            print(exc.diagnostic.format(), file=sys.stderr)
            return 1
        except Exception as inner:  # noqa: BLE001 — envelope backstop
            return _internal_error_envelope(
                path, inner, doing='checking', as_json=as_json)
    except Exception as exc:  # noqa: BLE001 — envelope backstop (#1360)
        return _internal_error_envelope(
            path, exc, doing="checking", as_json=as_json,
            extra={"slot_environments": []} if explain_slots else None)


#: What `_say_still_working` calls each thing the solver is asked about.
_WAITING_ON: dict[AskedKind, str] = {
    "requires": "the precondition of",
    "ensures": "the postcondition of",
    "decreases": "the termination measure of",
    "nat_sub": "a `@Nat` subtraction in",
    "nat_bind": "a `@Nat` narrowing in",
    "refine_bind": "a refinement narrowing in",
    "call_pre": "the precondition of a call in",
    "div_zero": "a division in",
    "index_bounds": "an array index in",
    "int_overflow": "the range of arithmetic in",
    "assert": "an assertion in",
    "float_to_int_domain": "a float conversion in",
    "state_decl": "a handler's state in",
    "body": "the body of",
    "premises": "whether any input meets the preconditions of",
    "inputs": "finding test inputs for",
}


def _say_still_working(
    set_by: str, *, quiet: bool = False,
) -> contextlib.AbstractContextManager[None]:
    """Write one line to stderr for each obligation the solver has had for
    longer than `waiting.NOTICE_AFTER_S`, while it works on it (#2145): THE
    one place that says how the command line shows it.  *quiet* writes none.

    *set_by* is what sets the budget of the verifier's questions; the budget
    of the search for test inputs is fixed.  The line is no diagnostic: it
    has no code, is in no envelope and moves no exit status.

    So a write of it that fails leaves nothing behind.  It goes past the
    stream's buffer, to the file below it: text a failed write leaves in the
    buffer fails again when the interpreter flushes the stream as it ends,
    and that exits 120.  The file is found through `sys.stderr`, which is
    None where stderr was closed, and not by its descriptor, which another
    file may then hold."""
    from vera import waiting

    if quiet:
        return contextlib.nullcontext()

    def tell(wait: waiting.Wait) -> None:
        asked = wait.asked
        place = locate(asked.file or "<unknown>", "", asked.line,
                       asked.column)["location"]
        setter = "" if asked.kind == "inputs" else f"; `{set_by}` sets that limit"
        line = (
            f"still working: the solver has spent {wait.seconds:.1f} s on "
            f"{_WAITING_ON[asked.kind]} '{asked.fn_name}' "
            f"({place}). No action is needed. It can take several questions "
            f"of up to {asked.budget_ms / 1000:g} s each{setter}.")
        buffer = getattr(sys.stderr, "buffer", None)
        if buffer is not None:
            # Unbuffered, or a stream in memory, which holds nothing back.
            unbuffered = getattr(buffer, "raw", buffer)
            with contextlib.suppress(OSError):
                unbuffered.write(
                    (line + os.linesep).encode("utf-8", "backslashreplace"))

    return waiting.watching(tell)


def cmd_verify(path: str, as_json: bool = False, quiet: bool = False,
               timeout_ms: int | None = None, reconcile: bool = True) -> int:
    """Parse, transform, type-check, and verify a .vera file.

    With *reconcile* (the default; ``--no-reconcile`` turns it off), also
    compile the program in process, exactly as ``vera compile`` does, and
    join the verifier's obligation records with the checks the module holds
    (:mod:`vera.reconcile`): a ``tier3`` record no emitted check answers is
    an E541 error, a check no record accounts for a W004 warning, and a
    program code generation refuses fails with that refusal, bar one holding
    typed holes, for which the join is skipped with a W005 warning.  Without
    it, nothing here compiles.
    """
    try:
        # INSIDE the try (#1361 review): these are function-scope imports, and
        # an import that fails — a broken or missing `z3` wheel is the live
        # case — raises here.  Outside, that raise bypasses the backstop below
        # and produces exactly the empty stdout plus raw traceback the
        # envelope exists to eliminate.
        from vera.checker import typecheck_with_artifacts
        from vera.resolver import ModuleResolver
        from vera.verifier import verify

        p, source, tree = _load_and_parse(path)
        ast = transform(tree)


        # Resolve imports (C7a)
        resolver = ModuleResolver(_root=p.parent)
        resolved = resolver.resolve_imports(ast, p)

        # First type-check, collecting the #747 semantic-type side-tables
        # so the verifier can obligate projection / generic-instantiation
        # @Nat narrowings — and each module's own (#1509), which
        # instantiation discovery reads for that module's bodies exactly as
        # `vera compile` / `run` hand them to code generation.
        check_diags, artifacts = typecheck_with_artifacts(
            ast, source, file=str(p), resolved_modules=resolved,
        )
        type_diags = resolver.errors + check_diags
        type_errors = [d for d in type_diags if d.severity == "error"]
        type_warnings = [d for d in type_diags if d.severity == "warning"]

        if type_errors:
            if as_json:
                print(dump_envelope(
                    diagnostics_envelope(path, type_errors, type_warnings),
                    indent=2))
                return 1
            for e in type_errors:
                print(e.format(), file=sys.stderr)
            return 1

        # Then verify contracts
        typed = build_typed(ast, resolved, artifacts)
        with _say_still_working("--timeout-ms", quiet=quiet):
            result = verify(
                typed, source, file=str(p), timeout_ms=timeout_ms)

        errors = [d for d in result.diagnostics if d.severity == "error"]
        warnings = [d for d in result.diagnostics if d.severity == "warning"]
        all_warnings = type_warnings + warnings

        reconciled = None
        if reconcile:
            from vera.reconcile import reconcile_verified

            # The compile's own diagnostics are this run's too: a function
            # code generation drops (E602) is one whose records have no code
            # to be about, and a refused compile leaves nothing to join.
            reconciled = reconcile_verified(typed, source, str(p), result)
            errors += [d for d in reconciled.diagnostics
                       if d.severity == "error"]
            all_warnings += [d for d in reconciled.diagnostics
                             if d.severity == "warning"]

        if as_json:
            result_dict = verify_envelope(
                path, result, errors, all_warnings,
                timeout_ms=timeout_ms, default_file=str(p),
            )
            if reconciled is not None:
                # Absent under `--no-reconcile`, whose envelope is the
                # verifier's alone.
                result_dict["reconciliation"] = reconciled.report()
            print(dump_envelope(result_dict, indent=2))
            return 1 if errors else 0

        for w in all_warnings:
            print(f"warning: {w.format()}", file=sys.stderr)

        if errors:
            for e in errors:
                print(e.format(), file=sys.stderr)
            return 1

        # Print success with summary
        s = result.summary
        parts = []
        if s.tier1_verified:
            parts.append(f"{s.tier1_verified} verified (Tier 1)")
        if s.tier3_runtime:
            parts.append(f"{s.tier3_runtime} runtime checks (Tier 3)")
        summary_str = ", ".join(parts) if parts else "no contracts"

        if not quiet:
            print(f"OK: {path}")
            print(f"Verification: {summary_str}")
            if reconciled is not None and reconciled.reconciliation is not None:
                from vera.reconcile import summary_line

                line = summary_line(reconciled.reconciliation)
                if line is not None:
                    print(line)
        return 0
    except FileNotFoundError:
        # The sibling handlers are inside the backstop's reach too (#1361
        # review): their own `print`/`json.dumps` can raise — a closed stdout,
        # a diagnostic that will not serialise — and an unenveloped handler
        # failing is the same empty stdout as no handler at all.
        try:
            missing = command_errors.file_not_found(path)
            if as_json:
                print(dump_envelope(
                    diagnostics_envelope(path, [missing], []), indent=2))
                return 1
            print(missing.format(), file=sys.stderr)
            return 1
        except Exception as inner:  # noqa: BLE001 — envelope backstop
            return _internal_error_envelope(
                path, inner, doing="verifying", as_json=as_json)
    except VeraError as exc:
        try:
            if as_json:
                print(dump_envelope(
                    diagnostics_envelope(path, [exc.diagnostic], []),
                    indent=2))
                return 1
            print(exc.diagnostic.format(), file=sys.stderr)
            return 1
        except Exception as inner:  # noqa: BLE001 — envelope backstop
            return _internal_error_envelope(
                path, inner, doing="verifying", as_json=as_json)
    except Exception as exc:  # noqa: BLE001 — envelope backstop (#1360)
        # Every exit path of `verify --json` emits a parseable envelope.
        # Anything reaching here is a compiler bug rather than a property of
        # the program, but a consumer that gets EMPTY stdout cannot tell a
        # crash from a clean run — it sees no diagnostics either way.  #1360
        # arrived here as a raw `z3.z3types.Z3Exception: Sort mismatch` from
        # the SMT translator; that defect is fixed, and this keeps the NEXT
        # one a diagnostic rather than a traceback.
        return _internal_error_envelope(
            path, exc, doing="verifying", as_json=as_json)

def _internal_error_envelope(
    path: str, exc: BaseException, *, doing: str, as_json: bool,
    extra: dict[str, object] | None = None,
) -> int:
    """Report an exception that escaped a command as an ``E699`` diagnostic.

    The machine-readable contract is that ``--json`` stdout is ALWAYS a
    parseable envelope, so a consumer can tell a crash from a clean run: empty
    stdout looks exactly like "no diagnostics" (#1360).  Anything reaching here
    is a compiler bug rather than a property of the program, which is the E699
    posture `vera/skip.py` documents for codegen invariants, applied at the
    command boundary.

    A real :class:`Diagnostic` rather than a hand-built dict, so the envelope
    carries ``spec_ref`` and the file on its location, and so the text path
    formats identically to every other error the user sees (PR #1361 review).
    ``source_line`` is deliberately absent: an internal error has no source
    POSITION to quote, and `to_dict` omits the key rather than emit an empty
    one — an earlier docstring claimed it, which is the kind of promise a test
    written from the implementation cannot catch.

    *extra* carries a command's own always-present JSON keys.  Only the keys a
    caller would parse unconditionally are wired; the crash envelope
    deliberately omits the per-command RESULT shapes (`verification` /
    `obligations` for verify, the run summary for test) rather than inventing
    zeroed ones, because there is no result to report and a fabricated empty
    summary reads as a successful run of nothing.
    """
    diag = Diagnostic(
        description=(
            f"Internal compiler error while {doing} '{path}': "
            f"{type(exc).__name__}: {exc}"
        ),
        **locate(path, ""),  # pragma: no mutate — line 0 is no position, so no line is cut from the text
        rationale=(
            "The compiler raised an unexpected exception. This is a bug in "
            "the compiler, not a property of the program being processed — "
            "the input may well be valid."
        ),
        fix=(
            "Please file a bug report with the offending program at "
            "https://github.com/aallan/vera/issues"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",  # pragma: no mutate — `Diagnostic`'s default severity is "error"
        error_code="E699",
    )
    # #1429: diagnostics the failing pass had already RECORDED come first, on
    # both paths.  They are what the user can act on — the E699 says only that
    # the compiler stopped — and a crash that follows a real refusal used to
    # hide it completely.  `partial_diagnostics` returns [] for an exception
    # that carried none, so the ordinary internal error is unchanged.
    try:
        recorded = partial_diagnostics(exc)
        if as_json:
            payload: dict[str, object] = {
                "ok": False, "file": path,
                "diagnostics": [d.to_dict() for d in recorded] + [
                    diag.to_dict()],
                "warnings": [],
            }
            payload.update(extra or {})
            print(dump_envelope(payload, indent=2))
            return 1
        for recorded_diag in recorded:
            print(recorded_diag.format(), file=sys.stderr)
        print(diag.format(), file=sys.stderr)
        return 1
    except Exception:  # noqa: BLE001 — last resort (#1361 review)
        # The reporting path is itself the last thing that can fail, and the
        # envelope is worth nothing if the code emitting it can raise.  So this
        # leg builds the JSON by hand from strings that cannot fail to
        # serialise, rather than through `Diagnostic.to_dict` / `.format` — the
        # one place in this module where a dict literal is the RIGHT shape,
        # precisely because it depends on nothing that could be broken.
        if as_json:
            print(
                '{"ok": false, "file": %s, "diagnostics": [{"severity": '
                '"error", "error_code": "E699", "description": %s, '
                '"location": {"line": 0, "column": 0}}], "warnings": []}'
                % (json.dumps(str(path), allow_nan=False), json.dumps(
                    f"Internal compiler error while {doing} '{path}': "
                    f"{type(exc).__name__}", allow_nan=False))
            )
        else:
            print(
                f"Error: [E699] Internal compiler error while {doing} "
                f"'{path}': {type(exc).__name__}", file=sys.stderr)
        return 1


def _output_refused(path: str, output: Path, error: OSError) -> int:
    """Report the output a command could not write (E912) and return exit
    1: an output path names no file the command may write, which is not
    the source being missing (E900)."""
    print(command_errors.output_not_writable(path, str(output), error).format(),
          file=sys.stderr)
    return 1


def _report_compile_failure(
    path: str,
    refusal: Diagnostic,
    all_warnings: list[Diagnostic],
    *,
    as_json: bool,
    extra: dict[str, object] | None = None,
) -> int:
    """Print a compile's *refusal* of the module it built and return exit 1.

    Shared by the refusal paths that reject AFTER a successful core
    compile (zero exports, E905; browser without ``main`` and the wasi-p2
    family gate, E908), so the JSON/text envelope exists in exactly one
    place.
    Accumulated warnings are printed on both modes — these paths reject
    after compilation succeeded, so the warnings must not be dropped
    (#1004 review).  ``extra`` merges additional top-level keys into the
    JSON payload between ``file`` and ``diagnostics`` (the zero-export
    caller adds ``"exports": []``).
    """
    if as_json:
        print(dump_envelope(
            compile_failure_envelope(path, refusal, all_warnings, extra),
            indent=2))
        return 1
    for w in all_warnings:
        print(f"warning: {w.format()}", file=sys.stderr)
    print(refusal.format(), file=sys.stderr)
    return 1


def cmd_compile(
    path: str,
    *,
    as_json: bool = False,
    wat: bool = False,
    output: str | None = None,
    target: str = "wasm",
    world: str = "cli",
) -> int:
    """Parse, type-check, and compile a .vera file to WebAssembly."""
    # Pure flag validation — needs nothing from the program, so it
    # fires before any parse/compile work (CR review, PR #850).
    if world != "cli" and target != "wasi-p2":
        contradiction = command_errors.contradictory_options(
            f"--world {world} requires --target wasi-p2 "
            f"(the core and browser targets have no world concept)", path)
        if as_json:
            print(dump_envelope(
                diagnostics_envelope(path, [contradiction], []), indent=2))
            return 1
        print(contradiction.format(), file=sys.stderr)
        return 1

    try:
        # INSIDE the try, as in `cmd_check` (#1361 review, #1793): a
        # function-scope import that fails becomes an envelope too.
        from vera.checker import typecheck_with_artifacts
        from vera.codegen import (
            compile as codegen_compile,
            dropped_entry_message,
            private_entry,
            unhandled_state_refusal,
        )
        from vera.resolver import ModuleResolver

        p, source, tree = _load_and_parse(path)
        ast = transform(tree)


        # Resolve imports (C7a)
        resolver = ModuleResolver(_root=p.parent)
        resolved = resolver.resolve_imports(ast, p)

        # Type-check first, retaining the resolved-type artifacts so the
        # codegen integer-overflow guard (#798) classifies operands in
        # lockstep with the verifier.
        check_diags, artifacts = typecheck_with_artifacts(
            ast, source, file=str(p), resolved_modules=resolved,
        )
        type_diags = resolver.errors + check_diags
        type_errors = [d for d in type_diags if d.severity == "error"]
        type_warnings = [d for d in type_diags if d.severity == "warning"]

        if type_errors:
            if as_json:
                print(dump_envelope(
                    diagnostics_envelope(path, type_errors, type_warnings),
                    indent=2))
                return 1
            # Print warnings on the error path too (#1004 review): the text
            # branch must not silently drop type_warnings when a type error is
            # also present, mirroring the codegen-error branch below.  (The JSON
            # branch already includes them.)
            for w in type_warnings:
                print(f"warning: {w.format()}", file=sys.stderr)
            for e in type_errors:
                print(e.format(), file=sys.stderr)
            return 1

        # Compile (C7e: pass resolved modules for cross-module codegen)
        result = codegen_compile(
            build_typed(ast, resolved, artifacts), source=source, file=str(p),
        )

        errors = [d for d in result.diagnostics if d.severity == "error"]
        warnings = [d for d in result.diagnostics if d.severity == "warning"]
        all_warnings = type_warnings + warnings

        if errors:
            if as_json:
                print(dump_envelope(
                    diagnostics_envelope(path, errors, all_warnings),
                    indent=2))
                return 1
            # Print accumulated warnings on the error path too (#1004): a
            # CodegenSkip drops a called function with an explanatory E602
            # "function skipped" warning, then the caller's dangling `call $f`
            # fails WAT assembly with an opaque `unknown func`.  Emitting only
            # the error would leave the user without the reason the function was
            # dropped.  (The JSON branch above already includes `warnings`.)
            for w in all_warnings:
                print(f"warning: {w.format()}", file=sys.stderr)
            for e in errors:
                print(e.format(), file=sys.stderr)
            return 1

        # #1183: a module that declares a public entry point and then
        # exports nothing is a failed compile (`no_exports_refusal` says
        # which modules export nothing by design).  The accumulated
        # warnings — the [E602]/[E620] drops, when that is why the exports
        # went away — travel with the failure.
        no_exports = no_exports_refusal(path, ast, result)
        if no_exports is not None:
            return _report_compile_failure(
                path, no_exports, all_warnings, as_json=as_json,
                extra={"exports": []},
            )

        # #2112: a target that calls one function of the module is refused
        # where the module does not export it for a State cell no handler
        # starts.
        called = ("main" if target == "browser"
                  or (target == "wasi-p2" and world == "cli")
                  else "handle" if target == "wasi-p2" else None)
        if called is not None:
            unhandled = unhandled_state_refusal(result, called)
            if unhandled is not None:
                return _report_compile_failure(
                    path, unhandled, all_warnings, as_json=as_json)

        # #1183: the browser shell calls `main` unconditionally, so any
        # bundle without a `main` export is a page that fails at load —
        # whether `main` was declared-and-dropped (quote the E620 chain)
        # or never declared at all (PR #1190 review; say what IS exported).
        # Refuse to write it, exactly as `vera run` refuses to run it.
        if target == "browser" and "main" not in result.exports:
            if "main" in result.dropped_fns:
                core = dropped_entry_message("main", result, suggest_fn=False)
            else:
                exports = ", ".join(result.exports) if result.exports else "(none)"
                private = private_entry(result, "main")
                core = (
                    "no 'main' function is exported, so there is nothing "
                    f"for the page to call.  Exports: {exports}."
                    + (f"  {private}." if private else "")
                )
            refusal = command_errors.target_requirement(path, (
                "--target browser: " + core
                + "\n\nThe generated index.html calls main() on load, so "
                "the bundle would fail in the browser."
            ))
            return _report_compile_failure(
                path, refusal, all_warnings, as_json=as_json,
            )

        # --target wasi-p2 (#237): emit the component BEFORE any success
        # envelope — the emitter's family gate raises ValueError for host
        # families the target does not support, and that must surface as
        # a clean diagnostic (never a silent fallback to the core target).
        component_wat: str | None = None
        component: bytes | None = None
        if target == "wasi-p2":
            from vera.codegen.wasi import emit_wasi_component
            from vera.codegen.validation import assembly_error, build_component
            from vera.skip import CodegenInvariantError

            try:
                component_wat = emit_wasi_component(result, world=world)
            except ValueError as exc:
                return _report_compile_failure(
                    path, command_errors.target_requirement(
                        path, f"--target wasi-p2: {exc}"),
                    all_warnings, as_json=as_json,
                )
            # #1900: the component is the artifact this target writes, so it
            # is checked where it is built, before any success is reported.
            try:
                component, _engine, _built = build_component(component_wat)
            except CodegenInvariantError as exc:
                return _report_compile_failure(
                    path, assembly_error(exc.msg, path),
                    all_warnings, as_json=as_json,
                )

        if as_json:
            print(dump_envelope(
                compile_envelope(path, result.exports, all_warnings),
                indent=2))
            return 0

        # Print warnings
        for w in all_warnings:
            print(f"warning: {w.format()}", file=sys.stderr)

        # Output mode: --wat prints WAT text, otherwise write .wasm binary
        if wat:
            print(component_wat if component_wat is not None else result.wat)
            return 0

        # Write the wasi-p2 component binary.  wasmtime's wat2wasm
        # accepts component text (probed live against wasmtime-py 45),
        # so the artifact is a genuine binary component that stock
        # `wasmtime run` executes with no Vera host bindings.
        if component is not None:
            out_path = Path(output) if output else p.with_suffix(".wasm")
            try:
                out_path.write_bytes(component)
            except OSError as err:
                return _output_refused(path, out_path, err)
            kind = (
                "WASI Preview 2 server component (run with: "
                "wasmtime serve <file>)"
                if world == "server"
                else "WASI Preview 2 component"
            )
            print(f"Compiled ({kind}): {out_path}")
            return 0

        # --target browser: emit a self-contained browser bundle
        if target == "browser":
            from vera.browser.emit import emit_browser_bundle

            out_dir = Path(output) if output else p.parent / (p.stem + "_browser")
            title = p.stem.replace("_", " ").title()
            try:
                files = emit_browser_bundle(
                    result.wasm_bytes, out_dir, title=title)
            except OSError as err:
                return _output_refused(path, out_dir, err)
            print(f"Browser bundle: {out_dir}/")
            for f in files:
                print(f"  {f.name}")
            return 0

        # Write .wasm binary
        out_path = Path(output) if output else p.with_suffix(".wasm")
        try:
            out_path.write_bytes(result.wasm_bytes)
        except OSError as err:
            return _output_refused(path, out_path, err)
        n = len(result.exports)
        plural = "s" if n != 1 else ""
        print(f"Compiled: {out_path} ({n} function{plural} exported)")
        return 0

    except FileNotFoundError:
        missing = command_errors.file_not_found(path)
        if as_json:
            print(dump_envelope(
                diagnostics_envelope(path, [missing], []), indent=2))
            return 1
        print(missing.format(), file=sys.stderr)
        return 1
    except VeraError as exc:
        if as_json:
            print(dump_envelope(
                diagnostics_envelope(path, [exc.diagnostic], []), indent=2))
            return 1
        print(exc.diagnostic.format(), file=sys.stderr)
        return 1
    except Exception as exc:  # noqa: BLE001 — envelope backstop (#1360, #1793)
        return _internal_error_envelope(
            path, exc, doing="compiling", as_json=as_json)


def cmd_serve(
    path: str,
    *,
    port: int = 8000,
    host: str = "127.0.0.1",
) -> int:
    """Compile a .vera file and serve its handle(Request -> Response).

    #305: the accept loop lives here in the host — one fresh
    instantiation per request (isolation), sequential handling (v1).
    A handler trap (including a runtime contract violation) answers
    500 with the trap diagnostic.  Ctrl-C stops the server (exit 130,
    the conventional SIGINT code, consistent with `vera run`).
    """
    from vera.checker import typecheck_with_artifacts
    from vera.codegen import compile as codegen_compile
    from vera.codegen import entry_refusal, refused_entry
    from vera.resolver import ModuleResolver
    from vera.runtime.server import make_server

    try:
        p, source, tree = _load_and_parse(path)
        ast = transform(tree)

        resolver = ModuleResolver(_root=p.parent)
        resolved = resolver.resolve_imports(ast, p)

        check_diags, artifacts = typecheck_with_artifacts(
            ast, source, file=str(p), resolved_modules=resolved,
        )
        type_diags = resolver.errors + check_diags
        type_errors = [d for d in type_diags if d.severity == "error"]
        if type_errors:
            for e in type_errors:
                print(e.format(), file=sys.stderr)
            return 1

        result = codegen_compile(
            build_typed(ast, resolved, artifacts), source=source, file=str(p),
        )
        errors = [d for d in result.diagnostics if d.severity == "error"]
        if errors:  # pragma: no cover — codegen errors after typecheck pass
            for e in errors:
                print(e.format(), file=sys.stderr)
            return 1

        if refused_entry(result, "handle") is not None:
            print(entry_refusal(
                path, "handle", result, suggest_fn=False).format(),
                file=sys.stderr)
            return 1
        try:
            httpd = make_server(result, host=host, port=port)
        except ValueError as err:
            print(command_errors.target_requirement(path, str(err)).format(),
                  file=sys.stderr)
            return 1
        except OSError as err:
            print(command_errors.cannot_bind(
                f"could not bind {host}:{port} — {err}", path).format(),
                file=sys.stderr)
            return 1

        bound_port = httpd.server_address[1]
        print(f"Serving {p.name} on http://{host}:{bound_port} "
              f"(Ctrl-C to stop)")
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\nStopped.", file=sys.stderr)
            return 130
        finally:
            httpd.server_close()
        return 0  # pragma: no cover — serve_forever exits only via signal
    except FileNotFoundError:
        print(command_errors.file_not_found(path).format(), file=sys.stderr)
        return 1
    except VeraError as e:
        print(e.diagnostic.format(), file=sys.stderr)
        return 1


def _ended(output: str) -> bytes:
    """A program's captured output as the bytes `vera run` replays: its own,
    and a closing newline where they lack one."""
    return (output if output.endswith("\n") else output + "\n").encode("utf-8")


def cmd_run(
    path: str,
    *,
    as_json: bool = False,
    fn_name: str | None = None,
    fn_args: list[int | float] | None = None,
    raw_fn_args: list[str] | None = None,
    target: str = "wasm",
    world: str = "cli",
) -> int:
    """Parse, type-check, compile, and execute a .vera file."""
    # Pure flag validation — same early exit cmd_compile gives
    # (CR review, PR #850).
    contradiction: Diagnostic | None = None
    if world != "cli" and target != "wasi-p2":
        contradiction = command_errors.contradictory_options(
            f"--world {world} requires --target wasi-p2 "
            f"(the core and browser targets have no world concept)", path)
    elif world == "server":
        # A server-world component cannot be executed by vera run at all
        # — refuse before any parse/compile work (CR review, PR #850).
        # Stage D: wasmtime-py's add_wasip2 host has no wasi:http
        # and no resource-definition API, so a server-world
        # component cannot be executed here at all.
        contradiction = command_errors.contradictory_options(
            "a server-world component exports "
            "wasi:http/incoming-handler, which `vera run` cannot "
            "host.  Compile it and serve with the wasmtime CLI:\n"
            f"  vera compile --target wasi-p2 --world server {path}\n"
            "  wasmtime serve <output>.wasm\n"
            "(or use `vera serve` for the native Python driver)", path)
    if contradiction is not None:
        if as_json:
            print(dump_envelope(
                run_refusal_envelope(path, [contradiction]), indent=2))
            return 1
        print(contradiction.format(), file=sys.stderr)
        return 1

    # The program's text and each module's it imports, by the file a trap's
    # frame names, so the trap quotes the line it is placed on.
    sources: dict[str, str] = {}
    try:
        # INSIDE the try, as in `cmd_check` (#1361 review, #1793): a
        # function-scope import that fails becomes an envelope too.
        from vera.ast import FnDecl
        from vera.checker import typecheck_with_artifacts
        from vera.codegen import (
            compile as codegen_compile,
            entry_refusal,
            execute,
            no_entry,
            private_entry,
            refused_entry,
            why_not_exported,
        )
        from vera.resolver import ModuleResolver

        p, source, tree = _load_and_parse(path)
        ast = transform(tree)


        # Resolve imports (C7a)
        resolver = ModuleResolver(_root=p.parent)
        resolved = resolver.resolve_imports(ast, p)
        sources = trap_sources(str(p), source, resolved)

        # Type-check, retaining the resolved-type artifacts so the codegen
        # integer-overflow guard (#798) classifies operands in lockstep with
        # the verifier.
        check_diags, artifacts = typecheck_with_artifacts(
            ast, source, file=str(p), resolved_modules=resolved,
        )
        type_diags = resolver.errors + check_diags
        type_errors = [d for d in type_diags if d.severity == "error"]

        if type_errors:
            if as_json:
                print(dump_envelope(
                    run_refusal_envelope(path, type_errors), indent=2))
                return 1
            for e in type_errors:
                print(e.format(), file=sys.stderr)
            return 1

        # Compile (C7e: pass resolved modules for cross-module codegen)
        result = codegen_compile(
            build_typed(ast, resolved, artifacts), source=source, file=str(p),
        )

        if not result.ok:  # pragma: no cover — codegen errors after typecheck pass
            errors = [d for d in result.diagnostics if d.severity == "error"]
            if as_json:
                print(dump_envelope(
                    run_refusal_envelope(path, errors), indent=2))
                return 1
            for e in errors:
                print(e.format(), file=sys.stderr)
            return 1

        codegen_warnings = [
            d for d in result.diagnostics if d.severity == "warning"
        ]

        # #1183: surface the skip/drop diagnostics on EVERY run that has
        # them, not only when the drop happened to empty the export list.
        # A program that still exports a sibling is exactly the case where
        # the user is least likely to notice that something went missing,
        # and a refused entry (below) needs the ROOT [E602]'s own wording,
        # not just the location its [E620] quotes.  Printed to stderr, so
        # the JSON envelope on stdout is unaffected; JSON consumers get
        # the same content under the envelope's `warnings` key.
        if codegen_warnings:
            print("Compilation notes:", file=sys.stderr)
            for w in codegen_warnings:
                print(f"  - {w.description}", file=sys.stderr)

        # #1183: refuse a DECLARED-but-dropped entry before anything else.
        # This runs ahead of the no-exports branch below because "you wrote
        # `main` and this construct is why it isn't there" is a strictly
        # better answer than "no exported functions; try declaring one
        # public" — which is actively misleading when `main` IS public.
        # A function that leaves a State cell unhandled is refused here too
        # (E914, #2112).
        refused = refused_entry(result, fn_name)
        auto_selected_entry = (
            result.exports[0]
            if fn_name is None and refused is None and result.exports
            and "main" not in result.exports else None)
        if refused is not None:
            dropped = entry_refusal(path, refused, result)
            if as_json:
                dropped_envelope = run_refusal_envelope(path, [dropped])
                if codegen_warnings:
                    dropped_envelope["warnings"] = [
                        w.to_dict() for w in codegen_warnings
                    ]
                print(dump_envelope(dropped_envelope, indent=2))
                return 1
            print(dropped.format(), file=sys.stderr)
            return 1

        if result.ok and fn_name and fn_name not in result.exports:
            private = private_entry(result, fn_name)
            if private is not None:
                msg = (
                    f"Function {private} and cannot be called directly.\n"
                    f"\nTo make it callable, change its declaration to:\n"
                    f"\n  public fn {fn_name}"
                )
            else:
                exports_str = (
                    ", ".join(result.exports)
                    if result.exports else "(none)"
                )
                msg = (
                    f"Function '{fn_name}' not found in exports. "
                    f"Available: {exports_str}"
                )
            unexported = command_errors.fn_not_exported(path, msg)
            if as_json:
                print(dump_envelope(
                    run_refusal_envelope(path, [unexported]), indent=2))
                return 1
            print(unexported.format(), file=sys.stderr)
            return 1

        # Nothing to call: each function the program declares, and why
        # no host can call it (#2112).
        if result.ok and not result.exports:
            fn_lines: list[str] = []
            for tld in ast.declarations:
                if isinstance(tld.decl, FnDecl):
                    vis = tld.visibility or "private"
                    name = tld.decl.name
                    fn_lines.append(
                        f"  {vis} fn {name}: {why_not_exported(result, name)}")
            msg = no_entry(result) + "\n"
            if fn_lines:
                msg += "\nDeclared functions:\n"
                msg += "\n".join(fn_lines)
                msg += "\n"
            msg += (
                "\nOnly public functions are exported as WASM entry points."
                "\nTo make a private function callable, declare it as public:\n"
                "\n  public fn main(-> @Int)"
                "\n    requires(true)"
                "\n    ensures(true)"
                "\n    effects(pure)"
                "\n  {\n    0\n  }"
                "\n\nAlternatively, use 'vera check' or 'vera verify' "
                "to validate without running."
            )
            nothing = command_errors.no_exports(path, msg)
            if as_json:
                no_exports_envelope = run_refusal_envelope(path, [nothing])
                if codegen_warnings:
                    no_exports_envelope["warnings"] = [
                        w.to_dict() for w in codegen_warnings
                    ]
                print(dump_envelope(no_exports_envelope, indent=2))
                return 1
            print(nothing.format(), file=sys.stderr)
            return 1

        # #1183: auto-selection survives only for the never-declared case
        # (the single-function convenience), and announces itself so the
        # choice is never invisible.
        if auto_selected_entry is not None:
            print(
                f"Note: no 'main' declared"
                f"{' public' if private_entry(result, 'main') else ''}"
                " — running public function "
                f"'{auto_selected_entry}'.",
                file=sys.stderr,
            )

        # --target wasi-p2 (#237): execute as a component under the
        # built-in wasip2 host instead of the vera.* bindings.  The
        # component lifts a single entry (main), so --fn is a clean
        # diagnostic here rather than a missing-export crash; the
        # emitter's family gate likewise surfaces as a diagnostic.
        if target == "wasi-p2":
            if fn_name is not None and fn_name != "main":
                single = command_errors.contradictory_options(
                    f"--target wasi-p2 runs 'main' only (the component "
                    f"lifts a single entry); --fn {fn_name} is not "
                    f"available.  Use the default target for --fn.", path)
                if as_json:
                    print(dump_envelope(
                        run_refusal_envelope(path, [single]), indent=2))
                    return 1
                print(single.format(), file=sys.stderr)
                return 1
            from vera.runtime.wasi_host import execute_wasi_p2

            try:
                exec_result = execute_wasi_p2(
                    result,
                    cli_args=raw_fn_args or [],
                    argv0=p.name,
                    tee_stdout=not as_json,
                )
            except ValueError as exc:
                unhosted = command_errors.target_requirement(
                    path, f"--target wasi-p2: {exc}")
                if as_json:
                    print(dump_envelope(
                        run_refusal_envelope(path, [unhosted]), indent=2))
                    return 1
                print(unhosted.format(), file=sys.stderr)
                return 1
            # Falls through to the shared reporting tail below — the
            # ExecuteResult contract (value/stdout/stderr/exit_code)
            # is target-independent by design.
        else:
            # Execute — pass CLI args as strings for IO.args
            str_args = (
                raw_fn_args if raw_fn_args
                else ([str(a) for a in fn_args] if fn_args else [])
            )
            # capture_stderr=True so IO.stderr writes are buffered into
            # exec_result.stderr (and into WasmTrapError.stderr on the trap
            # path). Without it, host_stderr falls through to live writes on
            # sys.stderr — which works for the success path but leaves the
            # WasmTrapError handler's exc.stderr / JSON envelope's "stderr"
            # field permanently empty.  Mirrors the always-capture treatment
            # of stdout (host_print is unconditional).
            #
            # tee_stdout (#543): in text mode, mirror IO.print writes live
            # to sys.stdout so animations, progress bars, and any program
            # using ANSI escape sequences (cursor home, clear screen, etc.)
            # render as they happen instead of buffering until exit and
            # then flushing in a single burst at terminal-redraw speed.
            # JSON mode keeps the live mirror off — the transcript is
            # packed into the JSON envelope and a live write would corrupt
            # the output for downstream consumers parsing our stdout.
            exec_result = execute(
                result, fn_name=fn_name, args=fn_args, raw_args=raw_fn_args,
                cli_args=str_args, capture_stderr=True,
                tee_stdout=not as_json,
            )

        if as_json:
            print(dump_envelope(
                run_envelope(path, fn_name, result.exports, exec_result,
                             codegen_warnings),
                indent=2))
            return exec_result.exit_code if exec_result.exit_code else 0

        # Text mode (JSON returned above): IO.print writes have
        # already streamed live to sys.stdout via tee_stdout (#543),
        # so we do not re-write exec_result.stdout — that would
        # double-print the whole transcript.  We still emit a
        # trailing newline if the last live write didn't end with
        # one, so the shell prompt doesn't smush against the
        # program's final character.  The value-fallback branch is
        # unaffected: when no IO.print was called, output_buf is
        # empty and we print the return value as before.
        if exec_result.stdout:
            if not exec_result.stdout.endswith("\n"):
                write_output(sys.stdout, b"\n")
        elif exec_result.value is not None:
            # A `Float64` prints as `float_to_string` prints it (#1978).
            # The value goes out as bytes too, so a returned `String` is its
            # own bytes on every platform, as a printed one is (#1731).
            shown = (float_print.float_text(exec_result.value)
                     if isinstance(exec_result.value, float)
                     else str(exec_result.value))
            write_output(sys.stdout, f"{shown}\n".encode("utf-8"))

        # Replay captured stderr to the actual stderr stream, as the
        # program's bytes (#1731). Independent of value printing — a
        # function that returns 42 and also wrote to stderr should show
        # both, in their natural streams.
        if exec_result.stderr:
            write_output(sys.stderr, _ended(exec_result.stderr))

        # Use IO.exit code as process exit code
        if exec_result.exit_code is not None:
            return exec_result.exit_code

        return 0

    except FileNotFoundError:
        missing = command_errors.file_not_found(path)
        if as_json:
            print(dump_envelope(run_refusal_envelope(path, [missing]), indent=2))
            return 1
        print(missing.format(), file=sys.stderr)
        return 1
    except VeraError as exc:
        if as_json:
            print(dump_envelope(
                run_refusal_envelope(path, [exc.diagnostic]), indent=2))
            return 1
        print(exc.diagnostic.format(), file=sys.stderr)
        return 1
    except WasmTrapError as exc:
        # Classified WASM trap (#516 Stage 1) carrying any output the
        # program produced before the trap fired (#522). Note: this
        # handler must come before ``except RuntimeError`` because
        # WasmTrapError is a RuntimeError subclass.
        if as_json:
            # JSON mode: pack stdout/stderr into the envelope. Writing
            # them to sys.stdout/sys.stderr would corrupt the JSON for
            # downstream consumers parsing our output.
            print(dump_envelope(trap_envelope(path, exc, sources), indent=2))
            return 1

        # Text mode: surface the captured streams to the corresponding
        # actual streams BEFORE the error message, so the error text
        # ends up after whatever the program had been printing.
        # Explicit flush on stdout: under `2>&1` redirects, stdout and
        # stderr are buffered independently and a stderr write can
        # appear before an earlier stdout write in the merged view.
        # Flushing stdout before any stderr write guarantees the
        # captured program output is committed first.
        #
        # tee_stdout (#543): in text mode IO.print writes have already
        # streamed live to sys.stdout, so exc.stdout has been printed
        # once already. Skip re-writing it (would double-print every
        # byte the program produced before the trap fired). Just
        # close the line if the last write didn't end with \n so the
        # error message lands cleanly on the next line. stderr
        # remains buffered (no tee), so we still own its replay.
        if exc.stdout and not exc.stdout.endswith("\n"):
            write_output(sys.stdout, b"\n")
        sys.stdout.flush()
        if exc.stderr:
            write_output(sys.stderr, _ended(exc.stderr))
        # E800, as every diagnostic prints: the trap's message, why, its
        # kind's Fix paragraph (#516 Stage 3, #547; none for the kinds
        # whose message already says what to change) and the spec section.
        print(trap_diagnostic(path, exc, sources, width=72).format(),
              file=sys.stderr)
        # #516 Stage 2 — print the source backtrace after the diagnostic.
        # Outermost (most recent) frame first.  Built-in /
        # runtime helpers ($alloc, $gc_collect, $contract_fail) show
        # as "<builtin>" rather than a misleading file:line.  Filter
        # the leading run of built-in frames so the user sees their
        # own code at the top — those frames are usually noise (the
        # trap fired inside the allocator on behalf of user code, and
        # what the user wants to know is which user function called
        # the allocator).  Only collapse if at least one user frame
        # would remain; otherwise keep the full list.
        if exc.frames:
            user_idx = next(
                (i for i, f in enumerate(exc.frames)
                 if not f.is_builtin),
                None,
            )
            display_frames = (
                exc.frames[user_idx:] if user_idx is not None
                else exc.frames
            )
            # Header first, then the optional suppression line, then
            # the frames themselves.  The suppression message is
            # metadata about the backtrace below it — reading it
            # under the heading is more natural than reading it as
            # a preface to the heading (CodeRabbit round 6).
            print("Source backtrace:", file=sys.stderr)
            if user_idx and user_idx > 0:
                hidden = user_idx
                print(
                    f"  (suppressed {hidden} runtime-helper frame"
                    f"{'s' if hidden != 1 else ''} above first user code)",
                    file=sys.stderr,
                )
            for frame in display_frames:
                if frame.is_builtin:
                    print(
                        f"  in {frame.func}  <builtin>", file=sys.stderr,
                    )
                elif frame.file == "<unknown>" or frame.line_start is None:
                    print(
                        f"  in {frame.func}  ({frame.file})",
                        file=sys.stderr,
                    )
                elif frame.line_start == frame.line_end:
                    print(
                        f"  in {frame.func}  "
                        f"({frame.file}:{frame.line_start})",
                        file=sys.stderr,
                    )
                else:
                    print(
                        f"  in {frame.func}  "
                        f"({frame.file}:{frame.line_start}"
                        f"-{frame.line_end})",
                        file=sys.stderr,
                    )
        return 1
    except ArgumentRefusal as exc:
        # `execute()` would not make the call: the arguments after `--` do
        # not fit the function's parameters (E909).
        unfit = command_errors.arguments_do_not_fit(
            path, str(exc), no_text=exc.no_text)
        if as_json:
            print(dump_envelope(run_refusal_envelope(path, [unfit]), indent=2))
            return 1
        print(unfit.format(), file=sys.stderr)
        return 1
    except Exception as exc:  # the envelope backstop (#1360, #1793)
        # WasmTrapError above handles the expected wasmtime path, and a
        # Trap-named exception that slipped past the api.py classifier (a
        # future wasmtime version with a new Trap subclass, say) is still a
        # trap, E800.  Anything else is a compiler bug rather than a
        # property of the program, reported as `vera check` reports one.
        from vera.envflags import flag_enabled

        if flag_enabled("VERA_DEBUG_HOST_ERRORS"):
            # The debugging knob (ENVIRONMENT.md): a host binding's own
            # exception reaches the caller untouched, its traceback with it.
            raise
        if type(exc).__name__ in ("Trap", "WasmtimeError"):
            unclassified = command_errors.runtime_trap(
                path, f"Unhandled WASM trap: {exc}")
            if as_json:
                print(dump_envelope(
                    run_refusal_envelope(path, [unclassified]), indent=2))
                return 1
            print(unclassified.format(), file=sys.stderr)
            return 1
        return _internal_error_envelope(
            path, exc, doing="running", as_json=as_json)


def cmd_ast(path: str, as_json: bool = False) -> int:
    """Parse a .vera file and print the AST."""
    try:
        _p, _source, tree = _load_and_parse(path)
        ast = transform(tree)
        if as_json:
            print(dump_envelope(ast.to_dict(), indent=2))
        else:
            print(ast.pretty())
        return 0
    except FileNotFoundError:
        missing = command_errors.file_not_found(path)
        if as_json:
            print(dump_envelope(
                diagnostics_envelope(path, [missing], []), indent=2))
            return 1
        print(missing.format(), file=sys.stderr)
        return 1
    except VeraError as exc:
        # Under --json a refusal is the envelope `vera compile --json`
        # prints for the same program (#1789), not text on stderr.
        if as_json:
            print(dump_envelope(
                diagnostics_envelope(path, [exc.diagnostic], []), indent=2))
            return 1
        print(exc.diagnostic.format(), file=sys.stderr)
        return 1


def _test_function_json(
    f: FunctionTestResult, distrust: bool,
) -> dict[str, object]:
    """One ``functions`` entry of ``vera test --json``.

    The ``proved`` key, and each failure's ``attribution`` and ``refutes``,
    are written only under ``--distrust``, so a default run's envelope is
    byte-for-byte what it was before the mode existed.
    """
    entry: dict[str, object] = {"name": f.fn_name, "category": f.category}
    if distrust:
        entry["proved"] = f.proved
    entry["reason"] = f.reason
    entry["trials_run"] = f.trials_run
    entry["trials_passed"] = f.trials_passed
    entry["trials_failed"] = f.trials_failed
    entry["failures"] = [_trial_json(t, distrust) for t in f.failures[:5]]
    return entry


def _trial_json(t: TrialResult, distrust: bool) -> dict[str, object]:
    """One failing trial of a ``functions`` entry (see ``_test_function_json``)."""
    out: dict[str, object] = {
        # The arguments as the trial ran them: the text report prints
        # `-0.0` (`tester.render_args`), and so does this.
        "args": json_value(t.args, zero_sign=True),
        "status": t.status,
        "message": t.message,
        "trap_kind": t.trap_kind or None,
    }
    if distrust:
        out["attribution"] = t.attribution or None
        out["refutes"] = [
            {
                "function": o.fn_name,
                "kind": o.kind,
                "expr": o.expr_text,
                "file": o.file,
                "line": o.line,
                "column": o.column,
            }
            for o in t.refutes
        ]
    return out


def cmd_test(
    path: str,
    *,
    as_json: bool = False,
    trials: int = 100,
    fn_name: str | None = None,
    distrust: bool = False,
) -> int:
    """Parse, type-check, and test a .vera file via contract-driven testing.

    *distrust* (``--distrust``) also runs the functions the verifier proved,
    and reports one a trial contradicts as ``refuted`` with an E703 error.
    The keys it adds to the JSON envelope (``distrust``, ``proved``,
    ``attribution``, ``refutes``, and ``refuted`` and ``unattributed`` in
    ``summary``) appear only under it, so a default run's output is
    unchanged.
    """
    try:
        # INSIDE the try, as in `cmd_verify` (#1361 review).
        from vera.checker import typecheck_with_artifacts
        from vera.resolver import ModuleResolver
        from vera.tester import render_args, test as run_test

        p, source, tree = _load_and_parse(path)
        ast = transform(tree)


        # Resolve imports (C7a)
        resolver = ModuleResolver(_root=p.parent)
        resolved = resolver.resolve_imports(ast, p)

        # Type-check first.  #986: use the artifact-returning check and thread the
        # resolved- / target-type side-tables into the tester (below) so the WASM
        # the tester compiles carries the SAME component guards (tuple/array
        # components, recovered only from the target table) the verifier
        # obligates — without them the tester executed guard-free WASM the
        # verifier had classified tier3-guarded (a `vera test` desync).
        check_diags, artifacts = typecheck_with_artifacts(
            ast, source, file=str(p), resolved_modules=resolved,
        )
        type_diags = resolver.errors + check_diags
        type_errors = [d for d in type_diags if d.severity == "error"]

        if type_errors:
            if as_json:
                result_dict = {
                    "ok": False,
                    "file": path,
                    "diagnostics": [e.to_dict() for e in type_errors],
                }
                print(dump_envelope(result_dict, indent=2))
                return 1
            for e in type_errors:
                print(e.format(), file=sys.stderr)
            return 1

        # Run tests
        with _say_still_working("VERA_Z3_TIMEOUT_MS"):
            result = run_test(
                build_typed(ast, resolved, artifacts),
                source=source,
                file=str(p),
                trials=trials,
                fn_name=fn_name,
                alias_env=artifacts.alias_env,
                distrust=distrust,
            )

        has_errors = any(d.severity == "error" for d in result.diagnostics)
        s = result.summary
        failing = s.failed > 0 or s.refuted > 0 or has_errors

        if as_json:
            envelope: dict[str, object] = {"ok": not failing, "file": path}
            if distrust:
                envelope["distrust"] = True
            envelope["functions"] = [
                _test_function_json(f, distrust) for f in result.functions
            ]
            summary_dict: dict[str, int] = {
                "verified": s.verified,
                "tested": s.tested,
                "passed": s.passed,
                "failed": s.failed,
                "skipped": s.skipped,
                "total_trials": s.total_trials,
                "total_passes": s.total_passes,
                "total_failures": s.total_failures,
                "unlisted_errors": s.unlisted_errors,
            }
            if distrust:
                summary_dict["refuted"] = s.refuted
                summary_dict["unattributed"] = s.unattributed
            envelope["summary"] = summary_dict
            envelope["diagnostics"] = [
                d.to_dict() for d in result.diagnostics]
            print(dump_envelope(envelope, indent=2))
            return 1 if failing else 0

        # Human-readable output
        if distrust:
            print(f"\nTesting: {path} (--distrust: proved functions run too)\n")
        else:
            print(f"\nTesting: {path}\n")
        for f in result.functions:
            # --distrust: the proved clauses no runtime check stands for, which
            # no trial tested, whatever the trials that ran found.
            gap = (
                "; no runtime check for " + ", ".join(
                    f"`{clause}`" for clause in f.unchecked)
                if f.unchecked else ""
            )
            if f.category == "tested":
                if f.trials_failed > 0:
                    line = (
                        f"  {f.fn_name} {'.' * max(1, 40 - len(f.fn_name))} "
                        f"FAILED  "
                        f"({f.trials_passed}/{f.trials_run} passed, "
                        f"{f.trials_failed} failed{gap})"
                    )
                else:
                    # What held is the checked part; no trial tested the rest.
                    held = ", Tier 1 proof held" if f.proved else ""
                    line = (
                        f"  {f.fn_name} {'.' * max(1, 40 - len(f.fn_name))} "
                        f"TESTED  ({f.trials_run}/{f.trials_run} passed"
                        f"{held}{gap})"
                    )
            elif f.category == "refuted":
                refuting = sum(1 for t in f.failures if t.status == "refuted")
                line = (
                    f"  {f.fn_name} {'.' * max(1, 40 - len(f.fn_name))} "
                    f"REFUTED ({refuting}/{f.trials_run} trials contradict "
                    f"the Tier 1 proof{gap})"
                )
            elif f.category == "verified":
                line = (
                    f"  {f.fn_name} {'.' * max(1, 40 - len(f.fn_name))} "
                    + (f"VERIFIED ({f.reason})" if distrust
                       else "VERIFIED (Tier 1)")
                )
            elif f.category == "failed":
                line = (
                    f"  {f.fn_name} {'.' * max(1, 40 - len(f.fn_name))} "
                    f"FAILED  ({f.reason})"
                )
            else:
                line = (
                    f"  {f.fn_name} {'.' * max(1, 40 - len(f.fn_name))} "
                    f"SKIPPED ({f.reason})"
                )
            print(line)

            # Show first few failures
            if f.failures:
                for trial in f.failures[:3]:
                    args_str = render_args(trial.args)
                    print(f"    {args_str} -> {trial.message}")
                    if trial.attribution:
                        print(f"      {trial.attribution}")

        if result.diagnostics:
            print("\nDiagnostics:")
            for d in result.diagnostics:
                code = f"{d.error_code}: " if d.error_code else ""
                first_line = d.description.splitlines()[0]
                print(f"  {code}{first_line}")

        # Summary
        static_failed = sum(1 for f in result.functions if f.category == "failed")
        tested_failed = sum(
            1 for f in result.functions
            if f.category == "tested" and f.trials_failed > 0
        )
        unlisted_errors = s.unlisted_errors
        parts = []
        if s.refuted > 0:
            parts.append(f"{s.refuted} refuted")
        if s.tested > 0:
            parts.append(
                f"{s.tested} tested ({s.passed} passed"
                + (f", {tested_failed} failed)" if tested_failed else ")")
            )
        if static_failed > 0:
            parts.append(f"{static_failed} failed")
        if unlisted_errors > 0:
            parts.append(
                f"{unlisted_errors} verifier "
                f"error{'s' if unlisted_errors != 1 else ''}"
            )
        if s.verified > 0:
            parts.append(f"{s.verified} verified")
        if s.skipped > 0:
            parts.append(f"{s.skipped} skipped")
        summary_str = ", ".join(parts) if parts else "no testable functions"
        print(f"\nResults: {summary_str}")

        if s.total_trials > 0:
            print(
                f"Trials:  {s.total_trials} run, "
                f"{s.total_passes} passed, "
                f"{s.total_failures} failed"
            )
        if distrust:
            exercised = sum(
                1 for f in result.functions if f.proved and f.trials_run > 0)
            unrun = sum(
                1 for f in result.functions if f.proved and f.trials_run == 0)
            print(
                f"Proofs:  {exercised} exercised, {s.refuted} refuted, "
                f"{s.unattributed} with an unattributed trap, "
                f"{unrun} not exercised"
            )

        return 1 if failing else 0

    except FileNotFoundError:
        # The sibling handlers are inside the backstop's reach too (#1361
        # review): their own `print` / `json.dumps` / `to_dict` can raise, and an
        # unenveloped handler failing mid-report is the same empty stdout as no
        # handler at all.
        try:
            missing = command_errors.file_not_found(path)
            if as_json:
                print(dump_envelope({"ok": False, "file": path,
                                  "diagnostics": [missing.to_dict()]},
                                 indent=2))
                return 1
            print(missing.format(), file=sys.stderr)
            return 1
        except Exception as inner:  # noqa: BLE001 — envelope backstop
            return _internal_error_envelope(
                path, inner, doing='testing', as_json=as_json)
    except VeraError as exc:
        # The sibling handlers are inside the backstop's reach too (#1361
        # review): their own `print` / `json.dumps` / `to_dict` can raise, and an
        # unenveloped handler failing mid-report is the same empty stdout as no
        # handler at all.
        try:
            if as_json:
                print(dump_envelope({"ok": False, "file": path,
                                  "diagnostics": [exc.diagnostic.to_dict()]},
                                  indent=2))
                return 1
            print(exc.diagnostic.format(), file=sys.stderr)
            return 1
        except Exception as inner:  # noqa: BLE001 — envelope backstop
            return _internal_error_envelope(
                path, inner, doing='testing', as_json=as_json)
    except Exception as exc:  # noqa: BLE001 — envelope backstop (#1360)
        return _internal_error_envelope(
            path, exc, doing="testing", as_json=as_json)


def cmd_fmt(
    path: str,
    *,
    write: bool = False,
    check: bool = False,
) -> int:
    """Format a .vera file to canonical form."""
    from vera.formatter import format_source

    try:
        p = Path(path)
        # Read bytes, not text: read_text's universal-newline translation
        # erases carriage returns before we can see them, so a CRLF file
        # would compare equal to its LF formatting and --check would call
        # it canonical — disagreeing with the corpus gate, which reads
        # bytes and rejects any CR. Canonical Vera is LF-only (spec 1.8
        # rule 10). Normalise for formatting, but a file that HELD a CR
        # was not already canonical.
        try:
            raw = p.read_bytes()
        except FileNotFoundError:
            raise  # E900, below
        except OSError as err:
            raise _own_file_refused(path, err) from err
        # The same holds for a byte-order mark, which the reader drops
        # (#1790): canonical Vera has none, so a marked file is not
        # canonical and --write leaves it unmarked.
        not_canonical_bytes = b"\r" in raw or raw.startswith(b"\xef\xbb\xbf")
        source = decode_source(raw, str(p)).replace(
            "\r\n", "\n").replace("\r", "\n")
        formatted = format_source(source, file=str(p))

        if check:
            if source == formatted and not not_canonical_bytes:
                print(f"OK: {path}")
                return 0
            print(f"Would reformat: {path}", file=sys.stderr)
            return 1

        if write:
            # Write bytes, not text: Path.write_text opens in text mode,
            # which on Windows translates every "\n" to "\r\n" — so the
            # *canonical* formatter would emit non-canonical CRLF output
            # (spec 1.8 rule 10 is LF-only), and --check would then flag
            # what --write just produced. Bytes bypass the translation.
            try:
                p.write_bytes(formatted.encode("utf-8"))
            except OSError as err:
                return _output_refused(path, p, err)
            print(f"Formatted: {path}")
            return 0

        # Default: print to stdout
        sys.stdout.write(formatted)
        return 0
    except FileNotFoundError:
        print(command_errors.file_not_found(path).format(), file=sys.stderr)
        return 1
    except VeraError as exc:
        print(exc.diagnostic.format(), file=sys.stderr)
        return 1




def cmd_version() -> int:
    """Print the installed Vera version."""
    import vera
    print(f"vera {vera.__version__}")
    return 0


def cmd_lsp() -> int:
    """Serve the Language Server Protocol over stdio (#222).

    The transport dependencies live in the optional ``[lsp]`` extra so
    the base install stays pure-wheel-minimal; the guard below turns a
    missing extra into an actionable message instead of a traceback.
    """
    try:
        from vera.lsp.server import main as lsp_main
    except ModuleNotFoundError as exc:
        # Only a missing transport dependency means "extra not
        # installed" — any other import failure inside vera.lsp is a
        # real bug and must surface as its traceback, not be
        # misreported as a packaging problem.
        missing = (exc.name or "").split(".")[0]
        if missing not in {"pygls", "lsprotocol"}:
            raise
        print(command_errors.optional_dependency(
            "The LSP server needs the optional [lsp] extra, and "
            f"`{missing}` is not installed.").format(), file=sys.stderr)
        return 1
    lsp_main()
    return 0


def _render_cell(value: object) -> str:
    """Render one introspection field for the text table.

    List-valued fields (``ops``, ``type_params``) become comma-joined;
    everything else is ``str()``.
    """
    if isinstance(value, list):
        return ", ".join(str(x) for x in value)
    return str(value)


def _emit_introspection(
    payload: dict[str, object], as_json: bool, columns: tuple[str, ...]
) -> int:
    """Print a registry introspection payload (#539).

    With ``--json`` the full ``{schema, items}`` envelope is emitted as pretty
    JSON — the machine surface, parallel to ``check``/``verify --json``.
    Otherwise the items are rendered as an aligned text table over *columns*,
    the human default.
    """
    if as_json:
        print(dump_envelope(payload, indent=2))
        return 0
    items = cast("list[dict[str, object]]", payload["items"])
    widths = [max((len(_render_cell(it.get(c, ""))) for it in items), default=0) for c in columns]
    for it in items:
        row = "  ".join(
            f"{_render_cell(it.get(c, '')):<{widths[idx]}}" for idx, c in enumerate(columns)
        )
        print(row.rstrip())
    return 0


def cmd_builtins(as_json: bool = False) -> int:
    """List the built-in function registry — ``vera builtins`` (#539)."""
    return _emit_introspection(builtins_payload(), as_json, ("name", "module", "kind"))


def cmd_effects(as_json: bool = False) -> int:
    """List the effect and ability registry — ``vera effects`` (#539)."""
    return _emit_introspection(effects_payload(), as_json, ("name", "kind", "ops"))


def cmd_errors(as_json: bool = False) -> int:
    """List the diagnostic error-code registry — ``vera errors`` (#539)."""
    return _emit_introspection(errors_payload(), as_json, ("code", "phase", "title"))


#: The usage text `vera` prints, rendered from `vera.command_line.COMMANDS`.
USAGE = command_line.usage()


def _refuse_command_line(
    refusal: Diagnostic, *, as_json: bool, usage: bool = False,
) -> NoReturn:
    """Report a refusal of the command line itself (E901 to E904) and exit 1:
    under ``--json`` the envelope, which names no file, and otherwise the
    diagnostic, then the usage text when *usage*."""
    if as_json:
        print(dump_envelope({"ok": False, "file": "",
                          "diagnostics": [refusal.to_dict()]}, indent=2))
    else:
        print(refusal.format(), file=sys.stderr)
        if usage:
            print(USAGE, file=sys.stderr)
    sys.exit(1)


def main() -> None:
    # Read stdin and emit program output / diagnostics as UTF-8 regardless of
    # the host locale: a Vera program printing OR reading `→` / `—` (or any
    # non-ASCII — e.g. `IO.read_char` on piped UTF-8 input) must not hit cp1252
    # on a locale-default Windows shell (#645).  Guarded via getattr — a wrapped
    # or replaced stream (e.g. pytest's capture) may not expose reconfigure();
    # encoding to UTF-8 never raises (it covers all of Unicode).
    for _stream in (sys.stdin, sys.stdout, sys.stderr):
        _reconfigure = getattr(_stream, "reconfigure", None)
        if _reconfigure is not None:
            _reconfigure(encoding="utf-8")

    args = sys.argv[1:]
    if not args:
        print(USAGE, file=sys.stderr)
        sys.exit(1)
    if args[0] in command_line.HELP_FLAGS:
        print(USAGE)
        sys.exit(0)

    # #1872: the command line is read against the one table of what each
    # command takes (`vera.command_line.COMMANDS`), so an option is taken by
    # exactly the commands that list it, a command that reads a file takes
    # exactly one, and the tokens after `--` are the program's alone.  Every
    # refusal is made there, before any file is read.
    read = command_line.parse(args)
    if isinstance(read, command_line.Refusal):
        _refuse_command_line(read.diagnostic, as_json=read.as_json,
                             usage=read.usage)
    if read.help:
        print(command_line.command_help(read.name))
        sys.exit(0)

    command = read.command.name
    use_json = read.flag("--json")

    if command == "version":
        sys.exit(cmd_version())
    # `lsp` serves LSP over stdio until the client disconnects (#222 Phase C).
    if command == "lsp":
        sys.exit(cmd_lsp())
    # `builtins`/`effects`/`errors` enumerate the compiler's own registries
    # as JSON or a text table (#539).
    if command == "builtins":
        sys.exit(cmd_builtins(as_json=use_json))
    if command == "effects":
        sys.exit(cmd_effects(as_json=use_json))
    if command == "errors":
        sys.exit(cmd_errors(as_json=use_json))

    trials = 100
    raw_trials = read.value("--trials")
    if raw_trials is not None:
        try:
            trials = int(raw_trials)
        except ValueError:
            _refuse_command_line(command_errors.invalid_option_value(
                f"Invalid --trials value: {raw_trials}"), as_json=use_json)
    serve_port = 8000
    raw_port = read.value("--port")
    if raw_port is not None:
        try:
            serve_port = int(raw_port)
        except ValueError:
            _refuse_command_line(command_errors.invalid_option_value(
                f"--port requires an integer, not {raw_port!r}."),
                as_json=use_json)
    serve_host = read.value("--host") or "127.0.0.1"

    from vera.smt import Z3BudgetError, resolve_timeout_ms

    # #1350: resolve once, here, so a malformed budget is a clean CLI error
    # rather than a traceback out of the solver's construction seam.  Only
    # the commands that verify consult it — `compile`/`run` never build a
    # solver, so a stray env var must not fail them.  The flag comes first
    # in the budget's precedence, so the environment's value is validated
    # only where it is the one used (#1872): with `--timeout-ms`, it is
    # never read.
    timeout_ms: int | None = None
    raw_tm = read.value("--timeout-ms")
    if raw_tm is None and command in ("verify", "test"):
        try:
            resolve_timeout_ms()
        except Z3BudgetError as exc:
            _refuse_command_line(
                command_errors.invalid_option_value(str(exc)), as_json=use_json)
    if raw_tm is not None:
        try:
            timeout_ms = resolve_timeout_ms(raw_tm)
        except Z3BudgetError as exc:
            _refuse_command_line(command_errors.invalid_option_value(
                str(exc).replace("timeout_ms:", "--timeout-ms:")),
                as_json=use_json)

    target = read.value("--target") or "wasm"
    world = read.value("--world") or "cli"
    fn_name = read.value("--fn")
    output_path = read.value("-o")
    filepath = read.files[0]

    if command == "parse":
        sys.exit(cmd_parse(filepath))
    elif command in ("check", "typecheck"):
        sys.exit(cmd_check(
            filepath, as_json=use_json, quiet=read.flag("--quiet"),
            explain_slots=read.flag("--explain-slots"),
        ))
    elif command == "verify":
        sys.exit(cmd_verify(filepath, as_json=use_json,
                            quiet=read.flag("--quiet"), timeout_ms=timeout_ms,
                            reconcile=not read.flag("--no-reconcile")))
    elif command == "test":
        sys.exit(cmd_test(
            filepath, as_json=use_json, trials=trials, fn_name=fn_name,
            distrust=read.flag("--distrust"),
        ))
    elif command == "compile":
        sys.exit(cmd_compile(
            filepath, as_json=use_json, wat=read.flag("--wat"),
            output=output_path, target=target, world=world,
        ))
    elif command == "serve":
        sys.exit(cmd_serve(filepath, port=serve_port, host=serve_host))
    elif command == "run":
        sys.exit(cmd_run(
            filepath, as_json=use_json, fn_name=fn_name, fn_args=None,
            raw_fn_args=read.program_args, target=target, world=world,
        ))
    elif command == "ast":
        sys.exit(cmd_ast(filepath, as_json=use_json))
    elif command == "fmt":
        sys.exit(cmd_fmt(filepath, write=read.flag("--write"),
                         check=read.flag("--check")))
    # Every command the table holds is dispatched above.
    raise AssertionError(f"no dispatch for `vera {command}`")  # pragma: no cover


if __name__ == "__main__":  # pragma: no cover
    main()
