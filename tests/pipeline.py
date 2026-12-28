"""The test suite's one driver for the compiler pipeline.

A test that parses, checks, verifies, compiles, runs or contract-tests a
program drives it through this module rather than through a driver of its
own.  Each stage has one function, and each function runs the stages before
it in process, wired exactly as the CLI wires them, from the compiler's own
stage functions:

- ``parse``: parse and transform (``vera.parser.parse``, ``transform``).
- ``check``: ``parse``, then resolve the imports and type-check
  (``ModuleResolver``, ``typecheck_with_artifacts``), as ``vera check`` does.
- ``verify``: ``check``, then verify the contracts with the checker's tables
  (``vera.verifier.verify``), as ``vera verify --no-reconcile`` does; with
  ``reconcile=True``, also compile and join the records with the module's
  checks (``vera.reconcile.reconcile_verified``), as ``vera verify`` does by
  default.
- ``compile``: ``check``, then generate code with the checker's tables
  (``CodeGenerator.compile_program``), as ``vera compile`` does.
- ``run``: ``compile``, then execute one export (``vera.codegen.execute``).
- ``contract_test``: ``check``, then contract-driven testing with the
  checker's tables (``vera.tester.test``), as ``vera test`` does.
- ``cli``: ``vera.cli.main`` itself, in process, with its argv, stdin and
  output captured.

A stage takes source text (a ``str``) or the path of a file (any
``os.PathLike``).  Source text is labelled with *file*, or with nothing, as
the compiler's own functions label it; a path is read as UTF-8, labelled with
itself, and its imports are resolved from its directory (or *root*), as the
CLI resolves them.  Source text resolves nothing: modules built in memory go
in through *modules*, and a program whose imports should be resolved from
disk is written there first (:func:`write_tree`) and handed over by path.

A stage returns its result rather than raising: ``ok``, the diagnostics in
the order the CLI reports them, the artefact the stage made (the typed
program, the verification result with its obligations, the compiled module
with its WAT and bytes, the execution's value and output or its trap), and
``envelope()``, the JSON object ``vera <stage> --json`` prints for the same
input, which the stage builds with the functions the command builds it with
(``vera.cli``'s ``diagnostics_envelope``, ``verify_envelope`` and the rest),
so there is one serialisation of each to read.  An artefact the stage did
not make is not there to read: reading it
raises what stopped the stage, the parse or transform error itself, the
trap itself, or :class:`StageFailed` naming the errors of a stage that
refused the program.  A compiler crash is never a result: it propagates.

Every stage, and ``cli``, runs under a budget, as a process runs under its
caller's timeout: *budget_s* seconds, or :data:`DEFAULT_BUDGET_S` when the
caller names none and no budget is in force already.  A call still running
at the end of it ends the process, with every thread's traceback written to
the stderr the process started with, and pytest-xdist names the test the
worker was running (:func:`_budget`).

``compile`` also asserts the one invariant every compiled module must hold
whatever it is for (#1185): a module that holds a ``call_indirect`` declares
a function table.

``checks`` (and ``Compiled.checks``) reads the runtime checks a compiled
module holds from its record, ``CompileResult.emitted_checks``, by trap kind,
emitter, obligation, function, path or prelude: the one way a test asks
whether a module holds a check.  The WAT text answers how a check is
rendered.

Every stage after the check runs on a program the check accepts, as the
commands do: for a program the check refuses, ``verify``, ``compile``, ``run``
and ``contract_test`` stop at the check, and reading what they did not make
raises :class:`StageFailed` naming the check's errors.  ``check``'s
*collect_module_artifacts* collects each imported module's own tables, as
``vera verify``, ``compile`` and ``run`` do and ``vera check`` does not.

``tests/checker_helpers.py``, ``tests/verifier_helpers.py``,
``tests/codegen_helpers.py`` and ``tests/module_fixture_helpers.py`` keep
their names for the files that import them, as thin layers over this module.
``scripts/check_test_drivers.py`` fails a test helper that drives a stage
itself.
"""

from __future__ import annotations

import contextlib
import faulthandler
import io
import json
import os
import re
import sys
import tempfile
import threading
import time
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, TextIO

from vera import ast
from vera.checker import CheckArtifacts, typecheck_with_artifacts
from vera.cli import (
    compile_envelope,
    compile_failure_envelope,
    diagnostics_envelope,
    no_exports_refusal,
    run_envelope,
    run_refusal_envelope,
    trap_envelope,
    trap_sources,
    verify_envelope,
)
from vera.cli import main as _cli_main
from vera.codegen import CodeGenerator, CompileResult, ExecuteResult, execute
from vera.codegen.api import HttpRequestData
from vera.errors import Diagnostic, VeraError
from vera.parser import parse as _parse_tree
from vera.reconcile import Reconciled, reconcile_verified
from vera.resolver import ModuleResolver, ResolvedModule
from vera.runtime.traps import WasmTrapError
from vera.tester import TestResult
from vera.tester import test as _test_program
from vera.transform import transform
from vera.trap_registry import TRAP_EMITTERS, EmittedCheck
from vera.typed import TypedProgram
from vera.typed import build as _build_typed
from vera.verifier import VerifyResult
from vera.verifier import verify as _verify_program

#: What a stage takes: source text, or the path of a file.
Source = str | os.PathLike[str]

__all__ = [
    "CALL_INDIRECT_RE",
    "TABLE_DECL_RE",
    "Checked",
    "CliResult",
    "Compiled",
    "Parsed",
    "Ran",
    "Source",
    "StageFailed",
    "Tested",
    "Verified",
    "assert_no_orphan_call_indirect",
    "check",
    "typed",
    "checks",
    "cli",
    "compile",
    "contract_test",
    "parse",
    "run",
    "verify",
    "write_tree",
]


class StageFailed(AssertionError):
    """An artefact was read from a stage that refused the program.

    An ``AssertionError``, so a test that reads one fails the way an
    assertion fails, with the refusing stage's errors as its message.
    """


def _describe(diagnostics: Sequence[Diagnostic]) -> str:
    return "; ".join(
        f"[{d.error_code}] {d.description}" if d.error_code else d.description
        for d in diagnostics
    )


def _errors(diagnostics: Sequence[Diagnostic]) -> tuple[Diagnostic, ...]:
    return tuple(d for d in diagnostics if d.severity == "error")


def _raise_front_end_error(parsed: Parsed) -> None:
    """Raise the parse or transform error that stopped *parsed*, if one did."""
    if parsed.error is not None:
        raise parsed.error


def _warnings(diagnostics: Sequence[Diagnostic]) -> tuple[Diagnostic, ...]:
    return tuple(d for d in diagnostics if d.severity == "warning")


# =====================================================================
# The budget
# =====================================================================

#: The budget of a stage call, or a :func:`cli` call, whose caller names
#: none (*budget_s*): the run stage's own (``RUN_TIMEOUT_SECONDS`` in
#: scripts/conformance_golden.py) is the same 120 s.
DEFAULT_BUDGET_S = 120.0

#: The shortest timer the watchdog arms: an enclosing budget that ran out
#: while an inner one was in force ends the process at once.
_MIN_ARM_S = 0.001


def _stderr_fileno() -> int:
    """The descriptor of the stream ``sys.stderr`` writes to, which is not
    always 2: an execnet worker on Windows, which is what pytest-xdist
    starts there, moves the stderr it started with to a descriptor of its
    own, wraps that as ``sys.stderr``, and points descriptor 2 at the null
    device.  Descriptor 2 when no stream has a descriptor."""
    for stream in (sys.stderr, sys.__stderr__):
        try:
            fd = stream.fileno() if stream is not None else -1
        except (AttributeError, OSError, ValueError):
            continue
        if fd >= 0:
            return fd
    return 2


def _stderr_copy() -> int | None:
    """A descriptor of its own on the stream ``sys.stderr`` writes to now
    (:func:`_stderr_fileno`), or ``None`` when that is closed."""
    try:
        return os.dup(_stderr_fileno())
    except OSError:
        return None


#: Where the watchdog writes the traceback of the call it ends: a descriptor
#: of its own on the stderr this process started with, which a capture that
#: later points descriptor 2 elsewhere does not swallow.  Taken here, which
#: is right outside pytest.  Under pytest, collection imports this module
#: with the capture in place, which a process the watchdog ends never
#: reports, so tests/conftest.py takes it again at ``pytest_configure``,
#: where the capture is suspended (:func:`watch_stderr`).
_watchdog_fd: int | None = _stderr_copy()

#: The deadlines of the budgets in force, the innermost last.
_deadlines: list[float] = []


def watch_stderr() -> None:
    """Point the watchdog at a descriptor of its own on the stream
    ``sys.stderr`` writes to now, in place of the one it had.  Called before
    any budget is in force."""
    global _watchdog_fd
    fd = _stderr_copy()
    if fd is None:
        return
    previous, _watchdog_fd = _watchdog_fd, fd
    if previous is not None:
        os.close(previous)


#: How long after a budget ends `faulthandler`'s timer ends the process, if
#: the watchdog thread (:class:`_Watchdog`) has not: the time it has to take
#: the GIL, which only a thread that holds it in C code for good denies it.
FAULTHANDLER_GRACE_S = 10.0


def _watchdog_stream() -> Any:
    return (_watchdog_fd if _watchdog_fd is not None
            else sys.__stderr__ or sys.stderr)


def _timeout_header(seconds: float) -> str:
    """The line `faulthandler` writes before the traceback of a timer it
    was armed with for *seconds*."""
    whole = int(seconds)
    micros = int(round((seconds - whole) * 1e6))
    if micros >= 1_000_000:
        whole, micros = whole + 1, micros - 1_000_000
    clock = f"{whole // 3600}:{whole // 60 % 60:02d}:{whole % 60:02d}"
    return f"Timeout ({clock}.{micros:06d})!\n" if micros else f"Timeout ({clock})!\n"


class _Watchdog:
    """A thread that ends the process when the budget in force runs out,
    after writing every thread's traceback while it holds the GIL.

    `faulthandler`'s timer thread reads the other threads' frames without
    the GIL, which is what lets it fire while a thread holds the GIL in C
    code.  A thread that runs Python meanwhile pushes and pops frames under
    it, and a dump of a thread in recursion races the frames it reads: it
    stops partway, sometimes for good, before the ``_exit`` that follows it.
    A budget of 5 s once left a worker spinning for 19 minutes after
    writing "Timeout" and a few frames.  Holding the GIL, this thread reads
    frames no other thread is changing: a thread running Python lets the
    GIL go every switch interval, and one in a call that released it (Z3, a
    WASM run) has no frame to change.  So this thread ends the process at
    the deadline, and `faulthandler`'s timer, armed
    :data:`FAULTHANDLER_GRACE_S` later, only when this thread cannot take
    the GIL.

    The thread waits on a condition and is woken by an arm only when it
    must wait less than it does: it runs Python only at a deadline, or at
    an arm after a cancel, so it rarely triggers a garbage collection.
    """

    def __init__(self) -> None:
        self._cond = threading.Condition()
        self._deadline: float | None = None
        self._seconds = 0.0
        self._wake: float | None = None
        self._thread: threading.Thread | None = None

    def arm(self, seconds: float) -> None:
        with self._cond:
            self._deadline = time.monotonic() + seconds
            self._seconds = seconds
            if self._thread is None or not self._thread.is_alive():
                self._wake = None
                self._thread = threading.Thread(
                    target=self._watch, name="pipeline-budget", daemon=True)
                self._thread.start()
            elif self._wake is None or self._deadline < self._wake:
                self._cond.notify()

    def cancel(self) -> None:
        with self._cond:
            self._deadline = None

    def _watch(self) -> None:
        with self._cond:
            while True:
                if self._deadline is None:
                    self._wake = None
                    self._cond.wait()
                    continue
                left = self._deadline - time.monotonic()
                if left <= 0:
                    break
                self._wake = self._deadline
                self._cond.wait(left)
            seconds = self._seconds
        stream = _watchdog_stream()
        header = _timeout_header(seconds).encode("utf-8")
        try:
            if isinstance(stream, int):
                os.write(stream, header)
            else:
                stream.write(header.decode("utf-8"))
                stream.flush()
            faulthandler.dump_traceback(file=stream, all_threads=True)
        finally:
            os._exit(1)


_watchdog = _Watchdog()


def _fresh_watchdog() -> None:
    """A forked child has no watchdog thread, and its condition may have
    been held by the parent's at the fork: it starts with one of its own."""
    global _watchdog
    _watchdog = _Watchdog()


if hasattr(os, "register_at_fork"):  # POSIX alone
    os.register_at_fork(after_in_child=_fresh_watchdog)


def _arm(seconds: float) -> None:
    faulthandler.dump_traceback_later(
        seconds + FAULTHANDLER_GRACE_S, exit=True, file=_watchdog_stream())
    _watchdog.arm(seconds)


def _disarm() -> None:
    _watchdog.cancel()
    faulthandler.cancel_dump_traceback_later()


@contextlib.contextmanager
def _budget(seconds: float | None) -> Iterator[None]:
    """End this process if the block is still running after *seconds*.

    In process there is no child to stop: a call that never returns would
    hold its worker until the job's own timeout, and no test would be
    named.  The watchdog (:class:`_Watchdog`, with `faulthandler`'s timer
    behind it for a thread that holds the GIL in C code, so it fires inside
    compiled WASM as well) writes every thread's traceback to the stderr
    this process started with (:data:`_watchdog_fd`) and exits, and
    pytest-xdist reports the test the worker was running.  Without xdist
    the run itself ends there, with that traceback.

    The process has one timer, so budgets nest.  An inner *seconds* is
    armed for the inner block, and when the block ends the enclosing budget
    is armed again for what it has left.  ``None`` keeps the budget in
    force, or arms :data:`DEFAULT_BUDGET_S` when there is none, so a stage's
    call of the stages before it runs under its caller's budget rather than
    a default of its own.  The timer is cancelled on every path out of the
    outermost budget.
    """
    if seconds is None:
        if _deadlines:
            yield
            return
        seconds = DEFAULT_BUDGET_S
    _deadlines.append(time.monotonic() + seconds)
    try:
        _arm(seconds)
        yield
    finally:
        _deadlines.pop()
        if _deadlines:
            _arm(max(_deadlines[-1] - time.monotonic(), _MIN_ARM_S))
        else:
            _disarm()


# =====================================================================
# parse
# =====================================================================


@dataclass(frozen=True)
class Parsed:
    """The front end's result: the program, or the error that stopped it."""

    #: The text that was parsed.
    source: str
    #: The label every stage reports the program under (``None`` for source
    #: text given no *file*).
    file: str | None
    #: The file it was read from, for a path; ``None`` for source text.
    path: Path | None
    #: The parse or transform error, when there was one.
    error: VeraError | None
    _program: ast.Program | None

    @property
    def ok(self) -> bool:
        return self.error is None

    @property
    def diagnostics(self) -> tuple[Diagnostic, ...]:
        return (self.error.diagnostic,) if self.error is not None else ()

    @property
    def program(self) -> ast.Program:
        """The program; the parse or transform error, raised, if it failed."""
        _raise_front_end_error(self)
        assert self._program is not None
        return self._program


def _read(source: Source, file: str | None) -> tuple[str, str | None, Path | None]:
    if isinstance(source, str):
        return source, file, None
    path = Path(source)
    return path.read_text(encoding="utf-8"), file if file is not None else str(path), path


def parse(
    source: Source, *, file: str | None = None, budget_s: float | None = None,
) -> Parsed:
    """Parse and transform *source*, as every command does first."""
    with _budget(budget_s):
        text, label, path = _read(source, file)
        try:
            program = transform(_parse_tree(text, file=label))
        except VeraError as exc:
            return Parsed(text, label, path, exc, None)
        return Parsed(text, label, path, None, program)


# =====================================================================
# check
# =====================================================================


@dataclass(frozen=True)
class Checked:
    """``parse``, import resolution and the type check."""

    parsed: Parsed
    #: The modules the program was checked against, or ``None`` when none
    #: were resolved or given (source text with no *modules*).
    modules: tuple[ResolvedModule, ...] | None
    #: The resolver's diagnostics (an import it could not resolve, E011, or
    #: a cycle, E012).
    resolution_diagnostics: tuple[Diagnostic, ...]
    #: The checker's diagnostics.
    checker_diagnostics: tuple[Diagnostic, ...]
    _artifacts: CheckArtifacts | None
    #: The typed program, built on first read (:attr:`typed`).
    _typed: list[TypedProgram] = field(default_factory=list, repr=False,
                                       compare=False)

    @property
    def diagnostics(self) -> tuple[Diagnostic, ...]:
        """The parse error, or the resolver's diagnostics then the checker's."""
        return (self.parsed.diagnostics + self.resolution_diagnostics
                + self.checker_diagnostics)

    @property
    def ok(self) -> bool:
        return not self.errors

    @property
    def errors(self) -> tuple[Diagnostic, ...]:
        return _errors(self.diagnostics)

    @property
    def warnings(self) -> tuple[Diagnostic, ...]:
        return _warnings(self.diagnostics)

    @property
    def source(self) -> str:
        return self.parsed.source

    @property
    def file(self) -> str | None:
        return self.parsed.file

    @property
    def program(self) -> ast.Program:
        return self.parsed.program

    @property
    def artifacts(self) -> CheckArtifacts:
        """The checker's tables; the parse error, raised, if it failed."""
        _raise_front_end_error(self.parsed)
        assert self._artifacts is not None
        return self._artifacts

    @property
    def resolved(self) -> list[ResolvedModule] | None:
        """:attr:`modules` as the stage functions take them."""
        return list(self.modules) if self.modules is not None else None

    @property
    def typed(self) -> TypedProgram:
        """The typed program of a clean check (:func:`vera.typed.build`),
        the one input verification, code generation and contract testing
        read; the parse error, raised, or :class:`StageFailed` naming the
        check's errors for a program the check refused, which has none."""
        _raise_front_end_error(self.parsed)
        if not self.ok:
            raise StageFailed(
                "the check refused the program, so it has no typed program:\n"
                + _describe(self.errors))
        if not self._typed:
            self._typed.append(_build_typed(
                self.program, list(self.modules or ()), self.artifacts))
        return self._typed[0]

    def envelope(self) -> dict[str, Any]:
        """What ``vera check --json`` prints for this program."""
        return diagnostics_envelope(self.file, self.errors, self.warnings)


def _resolve(
    program: ast.Program, parsed: Parsed, root: Path | None,
    modules: Sequence[ResolvedModule] | None,
) -> tuple[tuple[ResolvedModule, ...] | None, list[Diagnostic]]:
    if modules is not None:
        return tuple(modules), []
    if parsed.path is None:
        return None, []
    resolver = ModuleResolver(_root=root if root is not None else parsed.path.parent)
    resolved = resolver.resolve_imports(program, parsed.path)
    return tuple(resolved), list(resolver.errors)


def check(
    source: Source,
    *,
    file: str | None = None,
    root: Path | None = None,
    modules: Sequence[ResolvedModule] | None = None,
    collect_module_artifacts: bool = False,
    budget_s: float | None = None,
) -> Checked:
    """Parse, resolve and type-check *source*, as ``vera check`` does.

    *root* is the directory imports resolve from, for a path (its own
    directory by default); *modules* replaces resolution with the modules
    given.
    """
    with _budget(budget_s):
        parsed = parse(source, file=file)
        if not parsed.ok:
            return Checked(parsed, None, (), (), None)
        program = parsed.program
        resolved, resolver_diagnostics = _resolve(program, parsed, root, modules)
        diagnostics, artifacts = typecheck_with_artifacts(
            program, parsed.source, file=parsed.file,
            resolved_modules=list(resolved) if resolved is not None else None,
            collect_module_artifacts=collect_module_artifacts,
        )
        return Checked(
            parsed, resolved, tuple(resolver_diagnostics), tuple(diagnostics),
            artifacts,
        )


def typed(
    source: Source = "",
    *,
    file: str | None = None,
    root: Path | None = None,
    modules: Sequence[ResolvedModule] | None = None,
) -> TypedProgram:
    """The typed program of *source* (an empty program by default), which
    must check clean: the input :class:`CodeGenerator` and
    :class:`~vera.verifier.ContractVerifier` take, for a test that drives
    one of their methods itself."""
    return check(source, file=file, root=root, modules=modules).typed


# =====================================================================
# verify
# =====================================================================


@dataclass(frozen=True)
class Verified:
    """``check``, then contract verification when the check passed, and,
    with ``reconcile``, the compile and the join ``vera verify`` adds by
    default."""

    checked: Checked
    #: The budget each solver query had, as the caller gave it.
    timeout_ms: int | None
    _result: VerifyResult | None
    #: The compile and the join, when asked for and verification ran.
    reconciled: Reconciled | None = None

    @property
    def ran(self) -> bool:
        """Whether verification ran: it does not when the check refused."""
        return self._result is not None

    @property
    def result(self) -> VerifyResult:
        """The verifier's result; raises what stopped the check, if it did."""
        if self._result is None:
            _raise_front_end_error(self.checked.parsed)
            raise StageFailed(
                "verification did not run: the check reported "
                + _describe(self.checked.errors))
        return self._result

    @property
    def diagnostics(self) -> tuple[Diagnostic, ...]:
        """The check's diagnostics, then the verifier's, then the compile's
        and the join's when it ran."""
        own = tuple(self._result.diagnostics) if self._result is not None else ()
        joined = (tuple(self.reconciled.diagnostics)
                  if self.reconciled is not None else ())
        return self.checked.diagnostics + own + joined

    @property
    def errors(self) -> tuple[Diagnostic, ...]:
        return _errors(self.diagnostics)

    @property
    def warnings(self) -> tuple[Diagnostic, ...]:
        return _warnings(self.diagnostics)

    @property
    def ok(self) -> bool:
        return self.ran and not self.errors

    @property
    def obligations(self) -> list[Any]:
        return list(self.result.obligations)

    def envelope(self) -> dict[str, Any]:
        """What ``vera verify --json`` prints for this program: the check's
        envelope when verification did not run, and the verifier's
        otherwise, built by the functions the command builds them with."""
        if self._result is None:
            return self.checked.envelope()
        envelope = verify_envelope(
            self.checked.file, self._result, self.errors, self.warnings,
            timeout_ms=self.timeout_ms, default_file=self.checked.file,
        )
        if self.reconciled is not None:
            envelope["reconciliation"] = self.reconciled.report()
        return envelope


def verify(
    source: Source,
    *,
    file: str | None = None,
    root: Path | None = None,
    modules: Sequence[ResolvedModule] | None = None,
    timeout_ms: int | None = None,
    budget_s: float | None = None,
    reconcile: bool = False,
) -> Verified:
    """Check *source*, then verify its contracts, as ``vera verify
    --no-reconcile`` does; with *reconcile*, as ``vera verify`` does.

    Verification runs only on a program the check accepts, with the
    checker's tables for the program and for each module it imports.  With
    ``reconcile=True`` the program is then compiled with the same tables and
    its records joined with the module's checks, and the stage's diagnostics
    and envelope are the command's default ones.
    """
    with _budget(budget_s):
        checked = check(source, file=file, root=root, modules=modules)
        if not checked.ok:
            return Verified(checked, timeout_ms, None)
        typed = checked.typed
        result = _verify_program(
            typed, checked.source, file=checked.file, timeout_ms=timeout_ms,
        )
        reconciled = reconcile_verified(
            typed, checked.source, checked.file, result,
        ) if reconcile else None
        return Verified(checked, timeout_ms, result, reconciled)


# =====================================================================
# compile
# =====================================================================


#: A ``call_indirect`` instruction, and a ``(table ...)`` declaration, in WAT.
CALL_INDIRECT_RE = re.compile(r"(?m)^\s*call_indirect\b")
TABLE_DECL_RE = re.compile(r"(?m)^\s*\(table\b")


@dataclass(frozen=True)
class LibraryVerified:
    """The standard library's bodies verified against their own contracts
    (spec section 9.1.2), under a program that reaches them, and the module
    compiled from the same typed program."""

    #: The typed program both read.
    typed: TypedProgram
    #: The verifier's result: the program's records, then the library's.
    result: VerifyResult
    #: How many of ``result.obligations`` are the program's own.
    program_records: int
    #: The compiled module.
    compiled: CompileResult


def verify_library(source: Source, *, file: str | None = None) -> LibraryVerified:
    """Check *source*, verify it, then verify each library function it
    reaches as the verifier verifies a program's own function: each one
    that is not generic once, each generic at the instances the program
    needs; and compile it from the same typed program, so the records and
    the module's checks name the same obligation table's rows."""
    from vera.verifier import ContractVerifier

    front = check(source, file=file)
    assert front.ok, _describe(front.errors)
    typed = front.typed
    verifier = ContractVerifier(typed, source=front.parsed.source,
                                file=front.parsed.file)
    verifier.verify_program(typed.program)
    own = len(verifier.obligations)
    for tld in typed.prelude:
        decl = tld.decl
        if not isinstance(decl, ast.FnDecl):
            continue
        if decl.forall_vars:
            verifier._verify_generic_instances(
                decl, tuple(sorted(verifier._instances.get(decl.name, set()))),
                clone_name=decl.name)
        else:
            verifier._verify_fn(decl)
    compiled = CodeGenerator(typed, source=front.parsed.source,
                             file=front.parsed.file).compile_program()
    return LibraryVerified(typed, verifier.result(), own, compiled)


def assert_no_orphan_call_indirect(wat: str) -> None:
    """#1185: every emitted ``call_indirect`` has a table to dispatch on.

    A ``call_indirect`` names no symbol, so the #1100 caller-drop pass
    (which scans the WAT for ``call $f``) cannot see it.  When an [E602]
    skip swallowed a module's only closure the lift rolled back, module
    assembly suppressed the ``(table)``/``(elem)`` sections, and any
    surviving ``apply_fn`` / ``array_map`` carrier kept an indirect call
    into a table that no longer existed: an uninstantiable module emitted
    with no diagnostics, which raised a raw ``WasmtimeError: unknown table
    0`` the moment any export ran.

    A differential over the two sides that must agree (the instruction
    stream and the table section), asserted on every module :func:`compile`
    builds.  Only this direction is universal: a table with no indirect call
    is inert, and happens whenever a lift succeeds and its sole carrier is
    dropped for an unrelated reason (the [E616] fixture in
    ``tests/test_codegen_interpolation.py``).
    """
    if CALL_INDIRECT_RE.search(wat) and not TABLE_DECL_RE.search(wat):
        raise AssertionError(
            "#1185: emitted WAT contains `call_indirect` but declares no "
            "function table — the module cannot be instantiated, and the "
            "user gets a raw `unknown table 0` from wasmtime instead of a "
            "located diagnostic.  The carrier must be dropped instead."
        )


#: Each function a module defines, as its ``(func $name`` header spells it.
_FUNC_DEF_RE = re.compile(r"(?m)^\s*\(func \$:?([^\s()]+)")

#: What a recorded check can carry: the kinds, emitters and obligation kinds
#: of the emitters that record each check they emit (``TrapEmitter.per_site``).
_RECORDING = [row for row in TRAP_EMITTERS.values() if row.per_site]
_RECORDED: dict[str, frozenset[str]] = {
    "kind": frozenset(row.kind for row in _RECORDING),
    "emitter": frozenset(row.emitter for row in _RECORDING),
    "obligation": frozenset(o for row in _RECORDING for o in row.obligations),
}


def checks(
    result: CompileResult,
    *,
    kind: str | None = None,
    emitter: str | None = None,
    obligation: str | None = None,
    function: str | None = None,
    path: tuple[str, ...] | None = None,
    prelude: bool | None = None,
) -> tuple[EmittedCheck, ...]:
    """The runtime checks *result* holds that match every filter given.

    The record of the checks a compiled module holds is
    ``CompileResult.emitted_checks``: each check's trap kind, its emitter
    (a ``vera.trap_registry.TRAP_EMITTERS`` key), the obligation kinds it is
    the runtime half of, the function it sits in and the path of the value it
    checks.  A test asks the record whether a module, or one of its
    functions, holds a check, which one and how many: a presence is a
    non-empty answer, a count its length, an absence ``== ()``.  It asks the
    WAT text only how a check is rendered: which instructions, which import,
    which message, in which order.  The record is read back from the
    assembled module, and ``tests/test_emitted_checks_1479.py``
    (``test_the_record_matches_the_signals_in_the_module``,
    ``_record_mismatches``) and, over the corpus, ``tests/test_named_traps_1479.py``
    (``test_the_record_matches_every_signal_the_corpus_emits``) hold it to
    the signals the text calls.  ``scripts/check_record_assertions.py``
    fails a test that asks the text what the record answers.

    Each filter is an equality, bar *obligation*, which keeps a check that
    is the runtime half of that obligation kind.  *function* is the function
    as the record spells it: a declaration's symbol, a monomorphised clone's
    (``f$Int``), a lifted closure's (``anon_0``).  A *kind*, *emitter* or
    *obligation* no recorded check can carry raises ``ValueError``, and a
    *function* the module does not define raises ``AssertionError``, so a
    misspelt filter cannot make an absence hold.
    """
    for name, value in (("kind", kind), ("emitter", emitter),
                        ("obligation", obligation)):
        if value is not None and value not in _RECORDED[name]:
            raise ValueError(
                f"no recorded check carries the {name} {value!r}; the "
                f"emitters that record their checks carry "
                f"{sorted(_RECORDED[name])}")
    if function is not None and function not in _FUNC_DEF_RE.findall(result.wat):
        raise AssertionError(
            f"the module defines no `(func ${function} …)`, so no check sits "
            f"in it and an absence asked of it would hold vacuously")
    return tuple(
        c for c in result.emitted_checks
        if (kind is None or c.kind == kind)
        and (emitter is None or c.emitter == emitter)
        and (obligation is None or obligation in c.obligations)
        and (function is None or c.function == function)
        and (path is None or c.path == tuple(path))
        and (prelude is None or c.prelude is prelude))


@dataclass(frozen=True)
class Compiled:
    """``check``, then code generation."""

    parsed: Parsed
    #: The check.
    checked: Checked
    _result: CompileResult | None
    #: The generator that built the module, for a test that reads what it
    #: registered; ``None`` when code generation did not run.
    generator: CodeGenerator | None

    @property
    def result(self) -> CompileResult:
        """The compiled module; raises what stopped the check, if it did."""
        if self._result is None:
            _raise_front_end_error(self.parsed)
            raise StageFailed(
                "code generation did not run: the check reported "
                + _describe(self.checked.errors))
        return self._result

    @property
    def diagnostics(self) -> tuple[Diagnostic, ...]:
        """The check's diagnostics, then code generation's."""
        own = tuple(self._result.diagnostics) if self._result is not None else ()
        return self.checked.diagnostics + own

    @property
    def errors(self) -> tuple[Diagnostic, ...]:
        return _errors(self.diagnostics)

    @property
    def warnings(self) -> tuple[Diagnostic, ...]:
        return _warnings(self.diagnostics)

    @property
    def ok(self) -> bool:
        """The check accepted the program, and code generation ran and
        reported no error."""
        return self._result is not None and not self.errors

    @property
    def wat(self) -> str:
        return self.result.wat

    @property
    def wasm_bytes(self) -> bytes:
        return self.result.wasm_bytes

    @property
    def exports(self) -> list[str]:
        return self.result.exports

    def checks(
        self,
        *,
        kind: str | None = None,
        emitter: str | None = None,
        obligation: str | None = None,
        function: str | None = None,
        path: tuple[str, ...] | None = None,
        prelude: bool | None = None,
    ) -> tuple[EmittedCheck, ...]:
        """:func:`checks` over this module's record; raises what stopped the
        check, if it did, as :attr:`result` does."""
        return checks(self.result, kind=kind, emitter=emitter,
                      obligation=obligation, function=function, path=path,
                      prelude=prelude)

    def envelope(self) -> dict[str, Any]:
        """What ``vera compile --json`` prints for this program, built by the
        functions the command builds it with: the refusal of the stage that
        refused it, the refusal of a module that exports nothing, or the
        module's exports."""
        label = self.parsed.file
        if self._result is None:
            if not self.parsed.ok:
                return diagnostics_envelope(label, self.parsed.diagnostics, ())
            return self.checked.envelope()
        result = self._result
        if self.errors:
            return diagnostics_envelope(
                label, _errors(result.diagnostics), self.warnings)
        no_exports = no_exports_refusal(
            label, self.parsed.program, result.exports)
        if no_exports is not None:
            return compile_failure_envelope(
                label, no_exports, self.warnings, extra={"exports": []})
        return compile_envelope(label, result.exports, self.warnings)


def compile(
    source: Source,
    *,
    file: str | None = None,
    root: Path | None = None,
    modules: Sequence[ResolvedModule] | None = None,
    budget_s: float | None = None,
) -> Compiled:
    """Check *source*, then compile it, as ``vera compile`` does.

    Code generation runs only on a program the check accepts, with the
    checker's tables for the program and each module it imports.
    """
    with _budget(budget_s):
        front = check(source, file=file, root=root, modules=modules)
        parsed = front.parsed
        if not front.ok:
            return Compiled(parsed, front, None, None)
        generator = CodeGenerator(
            front.typed, source=parsed.source, file=parsed.file)
        result = generator.compile_program()
        assert_no_orphan_call_indirect(result.wat)
        return Compiled(parsed, front, result, generator)


# =====================================================================
# run
# =====================================================================


@dataclass(frozen=True)
class Ran:
    """``compile``, then the execution of one export."""

    #: The compile, or ``None`` when ``run`` was handed a compiled module.
    compiled: Compiled | None
    #: The module that ran, or ``None`` when the compile refused.
    module: CompileResult | None
    #: The function asked for (``None``: the module's default entry).
    fn: str | None
    _execution: ExecuteResult | None
    #: The trap that ended the execution, if one did.
    trap: WasmTrapError | None

    @property
    def ok(self) -> bool:
        """The module compiled and the call returned without a trap."""
        return self._execution is not None

    def _refusal(self) -> tuple[Diagnostic, ...]:
        """The errors of the stage that refused the program."""
        assert self.compiled is not None
        if self.compiled._result is None:
            return self.compiled.checked.errors
        return _errors(self.compiled._result.diagnostics)

    @property
    def execution(self) -> ExecuteResult:
        """The execution's result; raises the trap, if there was one."""
        if self.trap is not None:
            raise self.trap
        if self._execution is None:
            assert self.compiled is not None
            _ = self.compiled.result  # raises what refused it, if the check did
            raise StageFailed(
                "the module did not run: code generation reported "
                + _describe(self._refusal()))
        return self._execution

    @property
    def value(self) -> int | float | str | None:
        return self.execution.value

    @property
    def stdout(self) -> str:
        """What the program printed, up to its trap if it trapped."""
        if self.trap is not None:
            return self.trap.stdout
        return self.execution.stdout

    @property
    def stderr(self) -> str:
        if self.trap is not None:
            return self.trap.stderr
        return self.execution.stderr

    @property
    def exit_code(self) -> int | None:
        """The code the program passed to ``IO.exit``, if it called it."""
        return self.execution.exit_code if self.trap is None else None

    @property
    def returncode(self) -> int:
        """The status ``vera run`` exits with after this execution."""
        if self._execution is None:
            return 1
        return self._execution.exit_code or 0

    @property
    def diagnostics(self) -> tuple[Diagnostic, ...]:
        """The compile's diagnostics (the trap is :attr:`trap`)."""
        if self.compiled is not None:
            return self.compiled.diagnostics
        return tuple(self.module.diagnostics) if self.module is not None else ()

    def envelope(self) -> dict[str, Any]:
        """What ``vera run --json`` prints for a program it runs.

        The compile's refusal, the completed call, or the trap, built by the
        functions the command builds them with.  ``vera run``'s refusals of
        an entry it will not call are the CLI's own, and :func:`cli` reports
        them.
        """
        label = self.compiled.parsed.file if self.compiled is not None else None
        if self.module is None:
            return run_refusal_envelope(label, self._refusal())
        if self.trap is not None:
            # A run handed a CompileResult has no source in hand, so its
            # trap is placed as `trap_envelope` places one with no sources.
            compiled = self.compiled
            sources = None if compiled is None else trap_sources(
                compiled.parsed.file or "", compiled.parsed.source,
                compiled.checked.resolved or ())
            return trap_envelope(label, self.trap, sources)
        module = self.module
        notes = [d for d in module.diagnostics if d.severity == "warning"]
        return run_envelope(label, self.fn, module.exports, self.execution, notes)


def run(
    target: Source | Compiled | CompileResult,
    fn: str | None = None,
    args: Sequence[int | float] | None = None,
    *,
    file: str | None = None,
    root: Path | None = None,
    modules: Sequence[ResolvedModule] | None = None,
    raw_args: list[str] | None = None,
    initial_state: dict[str, int | float] | None = None,
    stdin: str | bytes | None = None,
    cli_args: list[str] | None = None,
    env_vars: dict[str, str] | None = None,
    capture_stderr: bool = True,
    tee_stdout: bool = False,
    http_request: HttpRequestData | None = None,
    budget_s: float | None = None,
) -> Ran:
    """Compile *target* (unless it is compiled already) and call *fn*.

    *target* is source text, a path, or a module :func:`compile` (or
    ``vera.codegen.compile``) built.  The keyword arguments after *modules*,
    bar *budget_s*, are :func:`vera.codegen.execute`'s own.
    ``capture_stderr`` is on, as ``vera run`` has it, so a program's
    ``IO.stderr`` is the result's :attr:`Ran.stderr`; off, it reaches
    ``sys.stderr`` as it is written.
    """
    with _budget(budget_s):
        compiled: Compiled | None
        if isinstance(target, Compiled):
            compiled, module = target, target._result
        elif isinstance(target, CompileResult):
            compiled, module = None, target
        else:
            compiled = compile(target, file=file, root=root, modules=modules)
            module = compiled._result
        if compiled is not None and not compiled.ok:
            return Ran(compiled, None, fn, None, None)
        assert module is not None
        try:
            execution = execute(
                module, fn_name=fn,
                args=list(args) if args is not None else None,
                raw_args=raw_args, initial_state=initial_state, stdin=stdin,
                cli_args=cli_args, env_vars=env_vars,
                capture_stderr=capture_stderr, tee_stdout=tee_stdout,
                http_request=http_request,
            )
        except WasmTrapError as trap:
            return Ran(compiled, module, fn, None, trap)
        return Ran(compiled, module, fn, execution, None)


# =====================================================================
# contract_test
# =====================================================================


@dataclass(frozen=True)
class Tested:
    """``check``, then contract-driven testing when the check passed."""

    checked: Checked
    _result: TestResult | None

    @property
    def result(self) -> TestResult:
        """The tester's result; raises what stopped the check, if it did."""
        if self._result is None:
            _raise_front_end_error(self.checked.parsed)
            raise StageFailed(
                "testing did not run: the check reported "
                + _describe(self.checked.errors))
        return self._result

    @property
    def diagnostics(self) -> tuple[Diagnostic, ...]:
        """The check's diagnostics, then the tester's."""
        own = tuple(self._result.diagnostics) if self._result is not None else ()
        return self.checked.diagnostics + own

    @property
    def errors(self) -> tuple[Diagnostic, ...]:
        return _errors(self.diagnostics)

    @property
    def ok(self) -> bool:
        """The ``ok`` of ``vera test --json``: nothing failed or was refuted,
        and no error was reported."""
        if self._result is None:
            return False
        summary = self._result.summary
        return not (summary.failed or summary.refuted or self.errors)


def contract_test(
    source: Source,
    *,
    file: str | None = None,
    root: Path | None = None,
    modules: Sequence[ResolvedModule] | None = None,
    trials: int = 100,
    fn: str | None = None,
    distrust: bool = False,
    budget_s: float | None = None,
) -> Tested:
    """Check *source*, then test its contracts, as ``vera test`` does.

    Testing runs only on a program the check accepts, with the checker's
    tables for the program and each module it imports.  *distrust* also runs
    the functions the verifier proved (``vera test --distrust``).
    """
    with _budget(budget_s):
        checked = check(source, file=file, root=root, modules=modules)
        if not checked.ok:
            return Tested(checked, None)
        result = _test_program(
            checked.typed, source=checked.source, file=checked.file,
            trials=trials, fn_name=fn,
            alias_env=checked.artifacts.alias_env, distrust=distrust,
        )
        return Tested(checked, result)


# =====================================================================
# The CLI, in process
# =====================================================================


@dataclass(frozen=True)
class CliResult:
    """One ``vera`` command's exit status and output.

    The attribute names are ``subprocess.CompletedProcess``'s, so a test
    that ran the CLI as a process reads this the same way: ``stdout`` and
    ``stderr`` are the text the command wrote.  ``stdout_bytes`` and
    ``stderr_bytes`` are the bytes a pipe from ``vera`` carries: the text a
    command writes for itself in UTF-8 with each newline the platform's line
    separator, and what a program writes as its own bytes (spec §9.5.1).
    """

    args: tuple[str, ...]
    returncode: int
    stdout: str
    stderr: str
    stdout_bytes: bytes
    stderr_bytes: bytes

    def json(self) -> Any:
        """The command's ``--json`` output, parsed."""
        return json.loads(self.stdout)


def _stream(newline: str | None = None) -> tuple[io.BytesIO, io.TextIOWrapper]:
    """A stream that writes as a process's text-mode stdout writes, and the
    bytes it writes them to: UTF-8, each newline the platform's line
    separator.  CPython opens a standard stream on Windows with
    ``newline=None``, which writes ``\\r\\n`` for each newline; on POSIX the
    separator is the newline itself, so nothing changes.  *newline* names the
    separator instead: ``"\\r\\n"`` is a Windows stream on any platform."""
    raw = io.BytesIO()
    return raw, io.TextIOWrapper(
        raw, encoding="utf-8", newline=newline, write_through=True)


def written_text(written: bytes, newline: str | None = None) -> str:
    """The text a text-mode stream was handed, from the bytes it wrote: a
    :func:`_stream`'s, or a ``vera`` process's stdout or stderr, which a
    test that crosses the process boundary reads through this.  Each
    newline became the line separator and nothing else changed, so the
    separator back to a newline is the text exactly, a carriage return the
    command wrote included.  What a Vera program writes does not go through
    a text-mode stream: a test of a program that prints ``\\r\\n`` compares
    bytes, since on Windows this would read each as a newline.  *newline* is
    the one the stream was opened with, and names the separator as it does
    there: ``None`` is the platform's, and ``""`` is the newline itself."""
    separator = os.linesep if newline is None else newline or "\n"
    return written.decode("utf-8").replace(separator, "\n")


@contextlib.contextmanager
def _environment(changes: Mapping[str, str | None]) -> Iterator[None]:
    saved = {name: os.environ.get(name) for name in changes}
    try:
        for name, value in changes.items():
            if value is None:
                os.environ.pop(name, None)
            else:
                os.environ[name] = value
        yield
    finally:
        for name, value in saved.items():
            if value is None:
                os.environ.pop(name, None)
            else:
                os.environ[name] = value


def stdin_bytes(text: str) -> bytes:
    """The bytes a parent writing *text* to a child's stdin in text mode
    puts through the pipe: UTF-8, each newline the platform's line
    separator."""
    return text.replace("\n", os.linesep).encode("utf-8")


#: The newline mode CPython opens a standard stream with: universal newlines
#: on Windows, so a ``\r\n`` reaches the program as ``\n``, and ``\n``
#: elsewhere, which translates nothing.
_STD_NEWLINE: str | None = None if os.name == "nt" else "\n"


@contextlib.contextmanager
def _stdin(text: str | bytes) -> Iterator[TextIO]:
    """A stdin with a descriptor, as a process has, that holds *text*.

    The runtime asks stdin for its descriptor before it reads a character,
    to tell a terminal from a pipe, so a stream with none (an
    ``io.StringIO``) answers ``IO.read_char`` differently from a process.
    An empty *text* is a pipe whose writing end is closed, which reads as
    end of input at once: the null device would do the same on POSIX, but on
    Windows it is a character device, which ``os.isatty`` reports as a
    terminal.  Otherwise *text* goes into a scratch file as
    :func:`stdin_bytes` writes it, or, given as ``bytes``, as they are,
    read back as CPython reads a standard stream.  The stream is closed,
    and the file removed, on every path.
    """
    if not text:
        read_end, write_end = os.pipe()
        os.close(write_end)
        with open(read_end, encoding="utf-8", newline=_STD_NEWLINE) as stream:
            yield stream
        return
    handle, name = tempfile.mkstemp(prefix="vera-stdin-", suffix=".txt")
    try:
        with os.fdopen(handle, "wb") as raw:
            raw.write(text if isinstance(text, bytes) else stdin_bytes(text))
        with open(name, encoding="utf-8", newline=_STD_NEWLINE) as stream:
            yield stream
    finally:
        os.unlink(name)


def _exit_status(code: object) -> int:
    if code is None:
        return 0
    if isinstance(code, int):
        return int(code)  # a bool too: `sys.exit(True)` exits with 1
    print(code, file=sys.stderr)
    return 1


def cli(
    *args: str | os.PathLike[str],
    stdin: str | bytes = "",
    env: Mapping[str, str | None] | None = None,
    budget_s: float | None = None,
    newline: str | None = None,
) -> CliResult:
    """Run ``vera <args>`` through ``vera.cli.main``, in process.

    ``sys.argv``, ``sys.stdin``, ``sys.stdout`` and ``sys.stderr`` are the
    command's for the call and restored after it, and so is each variable
    *env* names (a value of ``None`` unsets it).  The command reads *stdin*,
    which is empty unless given, from a stream with a descriptor, as a
    process reads a pipe (:func:`_stdin`): a ``str`` as a parent writes text,
    ``bytes`` as they are.  It writes to streams that write
    as a process's do (:func:`_stream`, which takes *newline*), so the
    result holds both the text and the bytes.  Its exit status is the code it exits with.  An exception
    ``main`` does not handle propagates, where a process would print its
    traceback and exit 1.  It runs under *budget_s* (:func:`_budget`), as a
    process runs under its caller's timeout.
    """
    argv = ["vera", *(os.fspath(a) for a in args)]
    out_bytes, out = _stream(newline)
    err_bytes, err = _stream(newline)
    saved_argv, saved_stdin = sys.argv, sys.stdin
    status = 0
    with contextlib.ExitStack() as stack:
        stack.enter_context(_budget(budget_s))
        stack.enter_context(_environment(env or {}))
        stack.enter_context(contextlib.redirect_stdout(out))
        stack.enter_context(contextlib.redirect_stderr(err))
        command_stdin = stack.enter_context(_stdin(stdin))
        sys.argv, sys.stdin = argv, command_stdin
        try:
            _cli_main()
        except SystemExit as exc:
            status = _exit_status(exc.code)
        finally:
            sys.argv, sys.stdin = saved_argv, saved_stdin
    out.flush()
    err.flush()
    stdout, stderr = out_bytes.getvalue(), err_bytes.getvalue()
    return CliResult(
        tuple(argv[1:]), status, written_text(stdout, newline),
        written_text(stderr, newline), stdout, stderr)


# =====================================================================
# Programs on disk
# =====================================================================


def write_tree(
    root: Path, files: Mapping[str, str], entry: str = "main.vera",
) -> Path:
    """Write *files* (name to source) under *root* and return the entry's path.

    The program a stage resolves imports for is handed over by path, so its
    modules have to exist; this writes them, as UTF-8.
    """
    for name, text in files.items():
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
    return root / entry
