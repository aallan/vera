"""A command that waits on the solver says so while it waits (#2145).

``vera verify`` wrote nothing until every obligation was decided, so a
contract the solver could not decide held the terminal silent for twice its
budget.  Now an obligation that has been with the solver for longer than
`vera.waiting.NOTICE_AFTER_S` earns one line on stderr, during the wait.

The class is every command that can wait on the solver, in every mode it
takes.  Four layers:

1. **The matrix**: {``verify`` plain, ``--json``, ``--quiet``, both; ``test``
   plain, ``--json``} crossed with what the solver does (under the threshold;
   over it and then decided; to the budget, on each pass that asks; two
   obligations over it; over it in two questions of one obligation, ending in
   a refutation).  Each cell holds the lines, each present on stderr BEFORE
   the question it is about ended, and stdout, the rest of stderr and the exit
   status equal to a run that says nothing.  The solver's time is the test's:
   a scripted clock that a stub of ``z3.Solver.check`` moves.
2. **The identity differential**: over the corpus, every question is asked
   about something with a function and a line, and one about an obligation
   names the function, kind, file and line of a record the verifier makes.
3. **The wiring**: one place asks the solver, one listens, and the language
   server, which listens nowhere, writes nothing and starts no thread.
4. **The real solver**, once, in a process of its own: the line arrives long
   before the rest of the output.
"""

from __future__ import annotations

import ast as pyast
import contextlib
import gc
import json
import os
import subprocess
import sys
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, get_args

import pytest
import z3

from tests import pipeline
from tests.corpus_helpers import parseable
from vera import cli, waiting
from vera.binding import display_link_names
from vera.obligations.core import ObligationKind
from vera.verifier import ContractVerifier

pytestmark = pytest.mark.matrix(decides=["vera/waiting.py", "vera/cli.py"])

ROOT = Path(__file__).resolve().parent.parent


def _waiters() -> list[threading.Thread]:
    return [t for t in threading.enumerate() if t.name == waiting.WAITER]


# =====================================================================
# The scripted solver
# =====================================================================


@dataclass
class Script:
    """What the solver takes to answer each question about an obligation, in
    seconds, by (function, kind), in the order asked; a question past the
    list takes no time."""

    costs: dict[tuple[str, str], list[float]]
    #: The obligations never decided: each question takes the first cost.
    undecided: frozenset[tuple[str, str]] = frozenset()


@dataclass
class ScriptedTime:
    """The clock `vera.waiting` reads, moved by the stub solver alone."""

    script: Script
    t: float = 100.0
    #: Each (function, kind) and how many questions were asked of it.
    asked: dict[tuple[str, str], int] = field(default_factory=dict)
    #: What stderr held each time a scripted question was about to end.
    during: list[str] = field(default_factory=list)
    _deadline: float | None = None
    _arrived: threading.Event = field(default_factory=threading.Event)

    def now(self) -> float:
        return self.t

    def ended_within(self, over: threading.Lock, seconds: float) -> bool:
        self._deadline = self.t + seconds
        self._arrived.set()
        while not over.acquire(timeout=0.001):
            if self.t >= self._deadline:
                return False
        return True

    def work(self, seconds: float) -> None:
        """Let *seconds* pass inside the solver, the waiter keeping up."""
        waiters = _waiters()
        if waiters:
            assert self._arrived.wait(10)
        for _ in range(round(seconds / 0.5)):
            self.t += 0.5
            if waiters and self._deadline is not None and (
                    self.t >= self._deadline):
                waiters[0].join(10)
                assert not waiters[0].is_alive()
                waiters = []
        self._arrived.clear()

    def check(
        self, real: Callable[..., z3.CheckSatResult],
    ) -> Callable[..., z3.CheckSatResult]:
        def stub(solver: z3.Solver, *assumptions: Any) -> z3.CheckSatResult:
            asked = waiting._asked.get()
            assert asked is not None
            key = (asked.fn_name, str(asked.kind))
            n = self.asked[key] = self.asked.get(key, 0) + 1
            costs = self.script.costs.get(key, [])
            if key in self.script.undecided:
                self.work(costs[0])
            elif n <= len(costs):
                self.work(costs[n - 1])
            else:
                self._arrived.clear()
                return real(solver, *assumptions)
            sys.stderr.flush()
            self.during.append(
                sys.stderr.buffer.getvalue().decode("utf-8"))  # type: ignore[attr-defined]
            if key in self.script.undecided:
                return z3.unknown
            return real(solver, *assumptions)
        return stub


def _scripted(
    monkeypatch: pytest.MonkeyPatch, script: Script, *argv: str,
    listening: bool = True,
) -> tuple[pipeline.CliResult, ScriptedTime]:
    """``vera <argv>`` with the solver *script* describes, and, unless
    *listening*, with the command line's listener left out."""
    clock = ScriptedTime(script)
    with monkeypatch.context() as m:
        m.setattr(waiting, "_now", clock.now)
        m.setattr(waiting, "_ended_within", clock.ended_within)
        m.setattr(z3.Solver, "check", clock.check(z3.Solver.check))
        if not listening:
            m.setattr(cli, "_say_still_working",
                      lambda *a, **k: contextlib.nullcontext())
        return pipeline.cli(*argv), clock


# =====================================================================
# 1. The matrix
# =====================================================================

#: `ensures` stands on line 3 of `first`, 9 of `second`, 16 of `third`.
_PROGRAM = """\
public fn first(@Int -> @Int)
  requires(@Int.0 < 1000)
  ensures(@Int.result > @Int.0)
  effects(pure)
{ @Int.0 + 1 }

public fn second(@Int -> @Int)
  requires(@Int.0 < 1000)
  ensures(@Int.result > @Int.0)
  effects(pure)
{ @Int.0 + 2 }

public fn third(@Int -> @Int)
  requires(@Int.0 < 1000)
  requires(@Int.0 > 0)
  ensures(@Int.result > @Int.0 && @Int.result < 5)
  effects(pure)
{ @Int.0 + 3 }
"""
_PROVED = _PROGRAM.replace(" && @Int.result < 5", "")

_FIRST, _SECOND, _THIRD = (
    ("first", "ensures"), ("second", "ensures"), ("third", "ensures"))


@dataclass(frozen=True)
class Shape:
    source: str
    script: Script
    #: (function, line of the contract, seconds shown), in the order told.
    said: tuple[tuple[str, int, str], ...]
    returncode: int = 0


SHAPES = {
    "under": Shape(_PROVED, Script({_FIRST: [1.5], _SECOND: [1.5]}), ()),
    "decided": Shape(
        _PROVED, Script({_FIRST: [1.0], _SECOND: [3.0]}),
        (("second", 9, "2.0"),)),
    "to-the-budget": Shape(
        _PROVED, Script({_FIRST: [10.0]}, frozenset({_FIRST})),
        (("first", 3, "2.0"),)),
    "two": Shape(
        _PROVED, Script({_FIRST: [4.0], _SECOND: [1.0], _THIRD: [2.5]}),
        (("first", 3, "2.0"), ("third", 16, "2.0"))),
    "two-questions-of-one": Shape(
        _PROGRAM, Script({_FIRST: [1.0], _THIRD: [1.5, 1.0]}),
        (("third", 16, "2.0"),), returncode=1),
}

#: Each command that waits on the solver, in each mode it takes: `vera test`
#: takes no `--quiet` (`vera.command_line.COMMANDS`).
MODES = {
    "verify": ("verify",),
    "verify-json": ("verify", "--json"),
    "verify-quiet": ("verify", "--quiet"),
    "verify-json-quiet": ("verify", "--json", "--quiet"),
    "test": ("test",),
    "test-json": ("test", "--json"),
}


def _line(command: str, path: str, fn: str, line: int, seconds: str) -> str:
    setter = "--timeout-ms" if command == "verify" else "VERA_Z3_TIMEOUT_MS"
    return (
        f"still working: the solver has spent {seconds} s on the "
        f"postcondition of '{fn}' ({path}, line {line}). That can take "
        f"several questions of up to 10 s each; `{setter}` sets that "
        f"limit.\n")


@pytest.mark.parametrize("mode", MODES)
@pytest.mark.parametrize("shape", SHAPES)
def test_each_command_says_what_the_solver_is_still_working_on(
    shape: str, mode: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    given, argv = SHAPES[shape], MODES[mode]
    path = (tmp_path / "main.vera")
    path.write_text(given.source, encoding="utf-8")
    run, clock = _scripted(monkeypatch, given.script, *argv, str(path))
    silent, _ = _scripted(
        monkeypatch, given.script, *argv, str(path), listening=False)

    # The script ran: each scripted question was asked.
    for key, costs in given.script.costs.items():
        assert clock.asked[key] >= len(costs), clock.asked
    expected = [] if "--quiet" in argv else [
        _line(argv[0], str(path), *said) for said in given.said]
    told = [text for text in run.stderr.splitlines(keepends=True)
            if text.startswith("still working")]
    assert told == expected
    # Each was on stderr while a question was with the solver, not after it.
    assert not expected or expected[-1] in clock.during[-1]
    for text in expected:
        first = next(i for i, held in enumerate(clock.during) if text in held)
        assert first < len(clock.during)
        assert clock.during[first].endswith(text)
    # Nothing else moved.
    assert "still working" not in silent.stderr
    assert "".join(
        text for text in run.stderr.splitlines(keepends=True)
        if text not in told) == silent.stderr
    assert (run.stdout_bytes, run.returncode) == (
        silent.stdout_bytes, silent.returncode)
    assert run.returncode == given.returncode
    if "--json" in argv:
        assert "still working" not in run.stdout
        json.loads(run.stdout)


def test_every_command_that_reaches_the_solver_is_in_the_matrix() -> None:
    """A command reaches the solver through `verify` or the tester, and the
    command line calls each in one command."""
    tree = pyast.parse((ROOT / "vera/cli.py").read_text(encoding="utf-8"))
    reach: dict[str, set[str]] = {}
    for fn in tree.body:
        if isinstance(fn, pyast.FunctionDef):
            for node in pyast.walk(fn):
                if (isinstance(node, pyast.Call)
                        and isinstance(node.func, pyast.Name)
                        and node.func.id in ("verify", "run_test")):
                    reach.setdefault(fn.name, set()).add(node.func.id)
    assert reach == {"cmd_verify": {"verify"}, "cmd_test": {"run_test"}}
    from vera.command_line import COMMANDS
    options = {c: {o.name for o in COMMANDS[c].options}
               for c in ("verify", "test")}
    for command, has in options.items():
        modes = {m[1:] for m in MODES.values() if m[0] == command}
        taken = [o for o in ("--json", "--quiet") if o in has]
        assert modes == {
            tuple(o for i, o in enumerate(taken) if bits >> i & 1)
            for bits in range(2 ** len(taken))}


# =====================================================================
# The reported instance, and what the matrix does not vary
# =====================================================================


def test_repro_2145_an_obligation_is_named_while_the_solver_has_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The reported program: one contract the solver never decides, asked
    again on the second pass (#2147).  One line, though both passes wait."""
    path = tmp_path / "cubes.vera"
    path.write_text(_CUBES, encoding="utf-8")
    key = ("cubes", "ensures")
    run, clock = _scripted(
        monkeypatch, Script({key: [4.0]}, frozenset({key})),
        "verify", "--timeout-ms", "4000", str(path))
    assert run.returncode == 0
    line = (
        "still working: the solver has spent 2.0 s on the postcondition of "
        f"'cubes' ({path}, line 3). That can take several questions of up to "
        "4 s each; `--timeout-ms` sets that limit.\n")
    assert clock.asked[key] >= 2, "the second pass asks again"
    assert clock.during[0] == line
    assert run.stderr.count("still working") == 1
    assert run.stderr.startswith(line)


def test_repro_the_search_for_test_inputs_is_named(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`vera test` asks the solver for inputs too, under a budget nothing
    sets, so the line names none."""
    path = tmp_path / "main.vera"
    path.write_text(_PROVED, encoding="utf-8")
    script = Script(
        {_FIRST: [0.5], ("first", "inputs"): [1.0, 1.5]}, frozenset({_FIRST}))
    run, _ = _scripted(monkeypatch, script, "test", str(path))
    assert [t for t in run.stderr.splitlines() if "still" in t] == [
        "still working: the solver has spent 2.0 s on finding test inputs for "
        f"'first' ({path}, line 1). That can take several questions of up to "
        "5 s each."]


def test_repro_a_module_s_obligation_is_named_in_its_own_file(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An imported generic's clone is verified by the importer, under a link
    name (#1694); the line spells the name the module writes, and its file."""
    entry = pipeline.write_tree(tmp_path, {
        "main.vera": """\
import lib(same);

public fn use(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{ same(@Int.0) }
""",
        "lib.vera": """\


public forall<T> fn same(@T -> @T)
  requires(true)
  ensures(@T.result == @T.0)
  effects(pure)
{ @T.0 }
"""})
    seen: list[waiting.Asked] = []
    real = z3.Solver.check

    def spy(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        asked = waiting._asked.get()
        assert asked is not None
        seen.append(asked)
        return real(solver, *a)

    monkeypatch.setattr(z3.Solver, "check", spy)
    run = pipeline.cli("verify", str(entry))
    assert run.returncode == 0, run
    about = {(a.fn_name, a.line, Path(a.file or "").name)
             for a in seen if a.kind == "ensures"}
    assert about == {("same", 5, "lib.vera")}


def test_repro_no_collection_runs_and_no_thread_is_left(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The waiter runs Python while the solver runs.  A collection there
    would release Z3 terms in the context the solver is using (#1673), so
    none can run, and the waiter is gone before the solver's caller goes on.
    The collector is as it was after, whichever way it was."""
    asked = waiting.Asked("f", "ensures", None, 1, 10)
    during: list[bool] = []

    def solve(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        during.append(gc.isenabled())
        assert len(_waiters()) == 1
        return z3.unknown

    monkeypatch.setattr(z3.Solver, "check", solve)
    was = gc.isenabled()
    try:
        for enabled in (True, False):
            (gc.enable if enabled else gc.disable)()
            with waiting.watching(lambda wait: None), waiting.asking(asked):
                assert waiting.WatchedSolver().check() == z3.unknown
            assert _waiters() == []
            assert gc.isenabled() is enabled
    finally:
        (gc.enable if was else gc.disable)()
    assert during == [False, False]


def test_repro_a_solver_that_raises_leaves_no_waiter(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def solve(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        raise z3.Z3Exception("out of luck")

    monkeypatch.setattr(z3.Solver, "check", solve)
    was, told = gc.isenabled(), []
    with waiting.watching(told.append), waiting.asking(
            waiting.Asked("f", "ensures", None, 1, 10)):
        with pytest.raises(z3.Z3Exception):
            waiting.WatchedSolver().check()
    assert _waiters() == [] and told == [] and gc.isenabled() is was


def test_repro_a_closed_stderr_stops_no_run(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class Closed:
        def write(self, text: str) -> int:
            raise BrokenPipeError

        def flush(self) -> None:
            raise BrokenPipeError

    watch: list[waiting.SolverWatch] = []
    with cli._say_still_working("--timeout-ms"):
        found = waiting._watch.get()
        assert found is not None
        watch.append(found)
    monkeypatch.setattr(sys, "stderr", Closed())
    watch[0]._tell(waiting.Wait(
        waiting.Asked("f", "ensures", None, 1, 10), 2.0))


# =====================================================================
# 2. The identity differential
# =====================================================================


def _corpus() -> list[Path]:
    """The examples, and the conformance programs held at `verify` or `run`."""
    manifest = json.loads((ROOT / "tests/conformance/manifest.json").read_text(
        encoding="utf-8"))
    return parseable([
        *sorted((ROOT / "examples").glob("*.vera")),
        *(ROOT / "tests/conformance" / entry["file"] for entry in manifest
          if entry["level"] in ("verify", "run")
          and not entry.get("expected_error"))])


@pytest.mark.parametrize(
    "program", _corpus(), ids=lambda path: path.relative_to(ROOT).as_posix())
def test_a_question_is_about_the_obligation_the_run_records(
    program: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The records are read where the verifier makes them: it later merges
    the records of one site and moves some to a branch of their value, and a
    question is about the record its answer makes."""
    seen: set[waiting.Asked | None] = set()
    recorded: set[tuple[str, str, str | None, int]] = set()
    real, record = z3.Solver.check, ContractVerifier._record_obligation

    def recording(self: ContractVerifier, *a: Any, **k: Any) -> None:
        record(self, *a, **k)
        made = self.obligations[-1]
        [name] = display_link_names([made.fn_name], self._fn_source_names())
        recorded.add((name, made.kind, made.file, made.line))

    def spy(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        seen.add(waiting._asked.get())
        return real(solver, *a)

    monkeypatch.setattr(z3.Solver, "check", spy)
    monkeypatch.setattr(ContractVerifier, "_record_obligation", recording)
    pipeline.verify(program)
    assert None not in seen
    kinds = set(get_args(ObligationKind))
    for asked in seen:
        assert asked is not None
        assert asked.fn_name and "$" not in asked.fn_name, asked
        assert asked.line > 0 and asked.budget_ms > 0, asked
        if asked.kind in kinds:
            assert (asked.fn_name, asked.kind, asked.file,
                    asked.line) in recorded, asked


# =====================================================================
# 3. The wiring
# =====================================================================


def _calls(name: str) -> dict[str, int]:
    """The calls of *name*, bare or as an attribute, under ``vera/``."""
    found: dict[str, int] = {}
    for path in sorted((ROOT / "vera").rglob("*.py")):
        for node in pyast.walk(pyast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, pyast.Call):
                fn = node.func
                called = (fn.attr if isinstance(fn, pyast.Attribute)
                          else fn.id if isinstance(fn, pyast.Name) else "")
                if called == name:
                    key = path.relative_to(ROOT).as_posix()
                    found[key] = found.get(key, 0) + 1
    return found


def test_one_place_asks_one_place_listens() -> None:
    """Every solver is a `WatchedSolver`, so no question is asked past the
    watch, and one function of the command line listens."""
    assert _calls("Solver") == {} and _calls("SimpleSolver") == {}
    assert _calls("Optimize") == {}
    assert _calls("watching") == {"vera/cli.py": 1}
    assert _calls("_say_still_working") == {"vera/cli.py": 2}
    writers = [
        path.relative_to(ROOT).as_posix()
        for path in sorted((ROOT / "vera").rglob("*.py"))
        for node in pyast.walk(pyast.parse(path.read_text(encoding="utf-8")))
        if isinstance(node, pyast.Constant) and isinstance(node.value, str)
        and node.value.startswith("still working")]
    assert writers == ["vera/cli.py"]


def test_the_command_line_has_words_for_everything_asked() -> None:
    kinds = {k for part in get_args(waiting.AskedKind)
             for k in (get_args(part) or (part,))}
    assert {"ensures", "body", "inputs"} <= kinds
    assert set(cli._WAITING_ON) == kinds


@pytest.mark.parametrize("asks", ["speculative-edit", "session"])
def test_the_language_server_writes_nothing_and_starts_no_thread(
    asks: str, monkeypatch: pytest.MonkeyPatch,
    capfd: pytest.CaptureFixture[str],
) -> None:
    """Its stdout is the protocol's.  It drives the same solver with no
    listener, so a question is asked as `z3.Solver` asks it, however long."""
    from vera.lsp import extensions
    from vera.obligations.session import VerificationSession

    questions = [0]
    real = z3.Solver.check

    def slow(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        questions[0] += 1
        assert _waiters() == []
        return real(solver, *a)

    monkeypatch.setattr(z3.Solver, "check", slow)
    monkeypatch.setattr(waiting, "NOTICE_AFTER_S", 0.0)
    session = VerificationSession()
    if asks == "session":
        assert session.verify_source(_PROVED, file="main.vera").ok
    else:
        extensions.speculative_edit(
            session, [], (ROOT / "main.vera").as_uri(), _PROGRAM)
    assert questions[0] > 0
    assert capfd.readouterr() == ("", "")


# =====================================================================
# 4. The real solver
# =====================================================================

_CUBES = """\
public fn cubes(@Int, @Int, @Int -> @Bool)
  requires(@Int.0 > 0 && @Int.1 > 0 && @Int.2 > 0)
  ensures(@Bool.result)
  effects(pure)
{
  @Int.0 * @Int.0 * @Int.0 + @Int.1 * @Int.1 * @Int.1 != @Int.2 * @Int.2 * @Int.2
}
"""


def test_repro_2145_the_line_arrives_during_the_real_wait(
    tmp_path: Path,
) -> None:
    """The solver's ``check`` blocks in native code.  The line is read from
    the process's stderr while its stdout is still empty and the process
    still runs, at least a second before anything else is written."""
    path = tmp_path / "cubes.vera"
    path.write_text(_CUBES, encoding="utf-8")
    process = subprocess.Popen(
        [sys.executable, "-m", "vera.cli", "verify", "--no-reconcile",
         "--timeout-ms", "4000", str(path)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        encoding="utf-8", cwd=ROOT,
        env={**os.environ, "PYTHONPATH": str(ROOT)})
    assert process.stderr is not None
    first = process.stderr.readline()
    at = time.monotonic()
    running = process.poll() is None
    second = process.stderr.readline()
    waited = time.monotonic() - at
    out, _ = process.communicate(timeout=120)
    assert first.startswith(
        "still working: the solver has spent 2.0 s on the postcondition of "
        "'cubes' ("), first
    assert running and waited > 1.0, waited
    assert second.startswith("warning: [E524]"), second
    assert process.returncode == 0 and out.startswith("OK: ")
