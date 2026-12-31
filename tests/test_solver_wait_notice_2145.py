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
2. **The labels**: over the corpus and a program refuted at every kind,
   every question is said to be about the kind of obligation that asked it.
   The kinds are the verifier's own list, and the places that ask are read
   from the source, so a new one of either fails here until it has its label.
   A question about an obligation also names the function, file, line and column
   of a record the verifier makes.
3. **The wiring**: one place asks the solver, one listens, and the language
   server, which listens nowhere, writes nothing and starts no thread.
4. **The process**: the real solver, in a process of its own, whose
   line arrives while the question is still with the solver; and every command
   and mode with a stderr that cannot be written, which ends as it does with
   no line.
"""

from __future__ import annotations

import ast as pyast
import contextlib
import gc
import json
import os
import re
import subprocess
import sys
import threading
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from types import FrameType
from typing import Any, get_args

import pytest
import z3

from tests import pipeline
from tests.corpus_helpers import parseable
from vera import cli, waiting
from vera.binding import display_link_names
from vera.obligations.core import ObligationKind
from vera.verifier import ContractVerifier

pytestmark = pytest.mark.matrix(decides=[
    "vera/waiting.py", "vera/cli.py", "vera/verifier.py", "vera/smt.py",
    "vera/tester.py"])

ROOT = Path(__file__).resolve().parent.parent


#: How long a test waits for another thread or process before it calls it
#: stuck.  It bounds a hang and measures nothing: every pass ends at an event.
_STUCK_S = 120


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
    #: The line separator of the run's streams (`pipeline.cli`).
    newline: str | None = None
    t: float = 100.0
    #: Each (function, kind) and how many questions were asked of it.
    asked: dict[tuple[str, str], int] = field(default_factory=dict)
    #: The text stderr held each time a scripted question was about to end.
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

    def arrive(self) -> None:
        """Wait until this question's waiter, if it has one, has its
        deadline, which it reads from the clock: before any time passes, and
        before the next question's waiter can be taken for it."""
        if _waiters():
            assert self._arrived.wait(_STUCK_S)
        self._arrived.clear()

    def work(self, seconds: float) -> None:
        """Let *seconds* pass inside the solver, the waiter keeping up."""
        waiters = _waiters()
        for _ in range(round(seconds / 0.5)):
            self.t += 0.5
            if waiters and self._deadline is not None and (
                    self.t >= self._deadline):
                waiters[0].join(_STUCK_S)
                assert not waiters[0].is_alive()
                waiters = []

    def check(
        self, real: Callable[..., z3.CheckSatResult],
    ) -> Callable[..., z3.CheckSatResult]:
        def stub(solver: z3.Solver, *assumptions: Any) -> z3.CheckSatResult:
            asked = waiting._asked.get()
            assert asked is not None
            key = (asked.fn_name, str(asked.kind))
            n = self.asked[key] = self.asked.get(key, 0) + 1
            costs = self.script.costs.get(key, [])
            self.arrive()
            if key in self.script.undecided:
                self.work(costs[0])
            elif n <= len(costs):
                self.work(costs[n - 1])
            else:
                return real(solver, *assumptions)
            sys.stderr.flush()
            self.during.append(pipeline.written_text(
                sys.stderr.buffer.getvalue(), self.newline))  # type: ignore[attr-defined]
            if key in self.script.undecided:
                return z3.unknown
            return real(solver, *assumptions)
        return stub


def _scripted(
    monkeypatch: pytest.MonkeyPatch, script: Script, *argv: str,
    listening: bool = True, newline: str | None = None,
) -> tuple[pipeline.CliResult, ScriptedTime]:
    """``vera <argv>`` with the solver *script* describes, and, unless
    *listening*, with the command line's listener left out.  *newline* is the
    platform's line separator, and its streams'; None for this platform's."""
    clock = ScriptedTime(script, newline)
    with monkeypatch.context() as m:
        if newline is not None:
            m.setattr(os, "linesep", newline)
        m.setattr(waiting, "_now", clock.now)
        m.setattr(waiting, "_ended_within", clock.ended_within)
        m.setattr(z3.Solver, "check", clock.check(z3.Solver.check))
        if not listening:
            m.setattr(cli, "_say_still_working",
                      lambda *a, **k: contextlib.nullcontext())
        return pipeline.cli(*argv, newline=newline), clock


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
        f"postcondition of '{fn}' ({path}, line {line}, column 3). No action "
        f"is needed. It can take several questions of up to 10 s each; `{setter}` sets that "
        f"limit.\n")


#: The line separator a process writes, by platform: `pipeline.cli` runs a
#: command on either's streams, on any platform.
NEWLINES = {"posix": "\n", "windows": "\r\n"}


@pytest.mark.parametrize("platform", NEWLINES)
@pytest.mark.parametrize("mode", MODES)
@pytest.mark.parametrize("shape", SHAPES)
def test_each_command_says_what_the_solver_is_still_working_on(
    shape: str, mode: str, platform: str, tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    newline = NEWLINES[platform]
    given, argv = SHAPES[shape], MODES[mode]
    path = (tmp_path / "main.vera")
    path.write_text(given.source, encoding="utf-8")
    run, clock = _scripted(
        monkeypatch, given.script, *argv, str(path), newline=newline)
    silent, _ = _scripted(
        monkeypatch, given.script, *argv, str(path), listening=False,
        newline=newline)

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
    # Its line ends as every other line on stderr does.
    assert run.stderr_bytes.count(b"\n") == run.stderr_bytes.count(
        newline.encode())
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
    line = (
        "still working: the solver has spent 2.0 s on the postcondition of "
        f"'cubes' ({path}, line 3, column 3). No action is needed. It can take several "
        "questions of up to 4 s each; `--timeout-ms` sets that limit.\n")
    for newline in NEWLINES.values():
        run, clock = _scripted(
            monkeypatch, Script({key: [4.0]}, frozenset({key})),
            "verify", "--timeout-ms", "4000", str(path), newline=newline)
        assert run.returncode == 0
        assert clock.asked[key] >= 2, "the second pass asks again"
        assert clock.during[0] == line
        assert run.stderr.count("still working") == 1
        assert run.stderr.startswith(line)
        assert run.stderr_bytes.startswith(
            line.replace("\n", newline).encode())


#: Two obligations of one kind on one line, three times: two divisions (line
#: 5), and two calls with a precondition, side by side (17) and piped (23),
#: where both calls' spans begin at the pipe's and each stands at its stage.
_ONE_LINE = """\
public fn divides(@Int, @Int -> @Int)
  requires(@Int.0 > 0 && @Int.1 > 0)
  ensures(true)
  effects(pure)
{ 10 / @Int.1 + 20 / @Int.0 }

public fn positive(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(@Int.result > 0)
  effects(pure)
{ @Int.0 }

public fn calls(@Int, @Int -> @Bool)
  requires(@Int.0 > 0 && @Int.1 > 0)
  ensures(true)
  effects(pure)
{ positive(@Int.1) == positive(@Int.0) }

public fn pipes(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{ @Int.0 |> positive() |> positive() }
"""

#: Each pair above: its kind, its function, the command line's words for it, its line,
#: and the two columns.
_TWO_PLACES = (
    ("div_zero", "divides", "a division in", 5, (3, 17)),
    ("call_pre", "calls", "the precondition of a call in", 17, (3, 23)),
    ("call_pre", "pipes", "the precondition of a call in", 23, (13, 27)),
)


def _told(run: pipeline.CliResult) -> list[str]:
    """What each line of *run* says the solver has spent its time on."""
    return [line.partition(" s on ")[2].partition(". No action")[0]
            for line in run.stderr.splitlines()
            if line.startswith("still working")]


def test_repro_2145_two_obligations_on_one_line_are_two(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """They were one, told apart by their line alone: the second was never
    named, and two of 1.5 s each were named as one of two seconds."""
    path = tmp_path / "main.vera"
    path.write_text(_ONE_LINE, encoding="utf-8")
    for kind, fn, words, line, columns in _TWO_PLACES:
        long, clock = _scripted(
            monkeypatch, Script({(fn, kind): [2.5, 2.5]}),
            "verify", str(path))
        assert clock.asked[fn, kind] >= 2
        assert _told(long) == [
            f"{words} '{fn}' ({path}, line {line}, column {column})"
            for column in columns]
        short, clock = _scripted(
            monkeypatch, Script({(fn, kind): [1.5, 1.5]}),
            "verify", str(path))
        assert clock.asked[fn, kind] >= 2
        assert _told(short) == []


def test_repro_2145_an_obligation_asked_again_is_still_one(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Two instances of a generic ask about each division and each call of
    its body, and one body asks about a call twice; every one is named once."""
    path = tmp_path / "main.vera"
    path.write_text(_ONE_LINE.replace(
        "fn divides(@Int, @Int", "forall<T> fn divides(@T, @Int, @Int"
    ).replace(
        "fn calls(@Int, @Int", "forall<T> fn calls(@T, @Int, @Int"
    ).replace("public forall", "private forall") + """
public fn main(-> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  divides(true, 1, 2) == divides("a", 1, 2) && calls(true, 1, 2) == calls("a", 1, 2)
}
""", encoding="utf-8")
    for kind, fn, words, line, columns in _TWO_PLACES:
        run, clock = _scripted(
            monkeypatch, Script({(fn, kind): [2.5]}, frozenset({(fn, kind)})),
            "verify", str(path))
        assert clock.asked[fn, kind] >= 4, run
        assert _told(run) == [
            f"{words} '{fn}' ({path}, line {line}, column {column})"
            for column in columns]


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
        f"'first' ({path}, line 1, column 8). No action is needed. It can take several "
        "questions of up to 5 s each."]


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


def _until_it_ends(over: threading.Lock, seconds: float) -> bool:
    """`waiting._ended_within` for a question that is never over the
    threshold, however long the machine takes to run it."""
    return over.acquire()


def test_repro_no_collection_runs_and_no_thread_is_left(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The waiter runs Python while the solver runs.  A collection there
    would release Z3 terms in the context the solver is using (#1673), so
    none can run, and the waiter is gone before the solver's caller goes on.
    The collector is as it was after, whichever way it was."""
    asked = waiting.Asked("f", "ensures", None, 1, 1, 10)
    during: list[bool] = []

    def solve(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        during.append(gc.isenabled())
        assert len(_waiters()) == 1
        return z3.unknown

    monkeypatch.setattr(z3.Solver, "check", solve)
    monkeypatch.setattr(waiting, "_ended_within", _until_it_ends)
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
    monkeypatch.setattr(waiting, "_ended_within", _until_it_ends)
    was, told = gc.isenabled(), []
    with waiting.watching(told.append), waiting.asking(
            waiting.Asked("f", "ensures", None, 1, 1, 10)):
        with pytest.raises(z3.Z3Exception):
            waiting.WatchedSolver().check()
    assert _waiters() == [] and told == [] and gc.isenabled() is was


def test_repro_the_time_adds_up_over_every_question(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each question waits for what is left of the threshold after ALL the
    questions before it, not the last alone, which takes three to tell."""
    clock, waits = [100.0], []

    def ended_within(over: threading.Lock, seconds: float) -> bool:
        waits.append(seconds)
        return over.acquire()

    def solve(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        clock[0] += 0.5
        return z3.unknown

    monkeypatch.setattr(waiting, "_now", lambda: clock[0])
    monkeypatch.setattr(waiting, "_ended_within", ended_within)
    monkeypatch.setattr(z3.Solver, "check", solve)
    with waiting.watching(lambda wait: None), waiting.asking(
            waiting.Asked("f", "ensures", None, 1, 1, 10)):
        for _ in range(4):
            waiting.WatchedSolver().check()
    assert waits == [2.0, 1.5, 1.0, 0.5]


def test_repro_a_waiter_that_wakes_late_says_the_time_it_is(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """On a busy machine the thread runs after the threshold has passed; the
    seconds told are the real ones."""
    clock, told = [100.0], []

    def ended_within(over: threading.Lock, seconds: float) -> bool:
        clock[0] += seconds + 0.4
        return False

    monkeypatch.setattr(waiting, "_now", lambda: clock[0])
    monkeypatch.setattr(waiting, "_ended_within", ended_within)
    monkeypatch.setattr(z3.Solver, "check", lambda solver, *a: z3.unknown)
    asked = waiting.Asked("f", "ensures", None, 1, 1, 10)
    with waiting.watching(told.append), waiting.asking(asked):
        waiting.WatchedSolver().check()
    assert told == [waiting.Wait(asked, pytest.approx(2.4))]


# =====================================================================
# 2. The labels
# =====================================================================

#: The kind of obligation each caller of `SmtContext.check_valid` decides:
#: what its questions are said to be about.  `_verify_fn_contracts` decides
#: two, told apart by the goal it asks.  `None` is a helper, whose questions
#: are its caller's.
CHECK_VALID_CALLERS: dict[str, str | dict[str, str] | None] = {
    "_verify_fn_contracts": {"z3_post": "ensures", "goal": "refine_bind"},
    "_check_generic_refined_return": "refine_bind",
    "_verify_decreases": "decreases",
    "_check_subtraction_obligation": "nat_sub",
    "_check_div_zero_obligation": "div_zero",
    "_check_assert_obligation": "assert",
    "_check_index_bounds_obligation": "index_bounds",
    "_check_overflow_obligation": "int_overflow",
    "_check_quotient_obligation": "int_overflow",
    "_check_nat_binding_obligation": "nat_bind",
    "_check_nat_binding_obligation_term": "nat_bind",
    "_check_refined_binding_obligation": "refine_bind",
    "_check_refined_binding_obligation_term": "refine_bind",
    "_nested_refinement_discharge": "refine_bind",
    "_reject_or_excuse_concrete_violation": "refine_bind",
    "_check_call_preconditions": "call_pre",
    "_check_builtin_clause": "call_pre",
    "_decide_below_head": "its row's own kind",
    "_refuted_only_over_a_placeholder": None,
    "_discharging_clause": None,
    "_no_new_trap": None,
}

#: What a question that reaches the solver past `check_valid` is about.
#: `None` is asked while an expression is translated: about the obligation it
#: is translated for, or the body.
SOLVER_CALLERS: dict[str, str | None] = {
    "_full_premises_satisfiable": "premises",
    "_quantifier_free_premises_satisfiable": "premises",
    "_contract_premises_satisfiable": "premises",
    "_generate_inputs_and_search": "inputs",
    "_seed_boundaries": "inputs",
    "_leaves_no_run": None,
    "_literal_satisfies": None,
}

#: The parts of `check_valid` that ask on its behalf.
ANSWERING = {
    "_known_verdict", "_no_value_meets", "_never_reached",
    "_attempt_refutation", "_chosen_for_a_stand_in", "refined_check",
    "_model_at_a_met_point", "_refined_in_fresh_context",
    "_reproduced_counterexample", "_in_its_share",
}

#: The kinds no question is asked of, with the reason.
NOT_ASKED = {
    "requires": "assumed for the body, and its translation is its record",
    "float_to_int_domain": "decided by reading the argument, with no question",
    "state_decl": "recorded from the declaration's types",
}

_KINDS = set(get_args(ObligationKind))


def _callers(method: str) -> dict[str, list[pyast.Call]]:
    """The calls of *method* in the three modules that ask, by function."""
    found: dict[str, list[pyast.Call]] = {}

    def visit(node: pyast.AST, fn: str) -> None:
        for child in pyast.iter_child_nodes(node):
            if (isinstance(child, pyast.Call)
                    and isinstance(child.func, pyast.Attribute)
                    and child.func.attr == method):
                found.setdefault(fn, []).append(child)
            visit(child, child.name if isinstance(child, pyast.FunctionDef)
                  else fn)

    for name in ("smt", "verifier", "tester"):
        visit(pyast.parse((ROOT / f"vera/{name}.py").read_text(
            encoding="utf-8")), "")
    return found


def test_every_place_that_asks_and_every_kind_has_its_label() -> None:
    assert set(_callers("check_valid")) == set(CHECK_VALID_CALLERS)
    assert set(_callers("check")) == set(SOLVER_CALLERS) | ANSWERING
    goals = {pyast.unparse(call.args[0]) for call in
             _callers("check_valid")["_verify_fn_contracts"]}
    assert goals == set(CHECK_VALID_CALLERS["_verify_fn_contracts"] or ())
    asked = {kind for label in CHECK_VALID_CALLERS.values()
             for kind in (label.values() if isinstance(label, dict)
                          else [label]) if kind in _KINDS}
    assert not asked & set(NOT_ASKED)
    assert asked | set(NOT_ASKED) == _KINDS, "a kind with no label"


_CONTRACT_GOALS = {
    line: pyast.unparse(call.args[0])
    for call in _callers("check_valid")["_verify_fn_contracts"]
    for line in range(call.lineno, (call.end_lineno or call.lineno) + 1)}


def _frames(frame: FrameType | None) -> Iterator[FrameType]:
    while frame is not None:
        if frame.f_code.co_filename.endswith(
                ("smt.py", "verifier.py", "tester.py")):
            yield frame
        frame = frame.f_back


def _expected(asker: FrameType) -> tuple[str | None, FrameType]:
    """The label the question asked at *asker* must have, from who asks it,
    and the frame that says so; None for one asked in translating."""
    frames = list(_frames(asker))
    names = [frame.f_code.co_name for frame in frames]
    first = next((
        i for i, name in enumerate(names)
        if name == "check_valid" or name in SOLVER_CALLERS), None)
    assert first is not None, names
    if names[first] != "check_valid":
        return SOLVER_CALLERS[names[first]], frames[first]
    for frame in frames[first + 1:]:
        label = CHECK_VALID_CALLERS.get(frame.f_code.co_name)
        if isinstance(label, dict):  # a helper reaches it for a refinement
            label = label[_CONTRACT_GOALS.get(frame.f_lineno, "goal")]
        elif label == "its row's own kind":
            label = frame.f_locals["row"].kind
        if label is not None:
            return label, frame
    raise AssertionError(names)


@dataclass
class Labels:
    """What each question of a run was said to be about, and had to be."""

    seen: list[tuple[str | None, waiting.Asked, int]] = field(
        default_factory=list)
    recorded: set[tuple[str, str, str | None, int, int]] = field(
        default_factory=set)
    #: The questions no caller in the tables accounts for.
    unplaced: list[str] = field(default_factory=list)
    run: pipeline.CliResult | None = None

    def hold(self) -> None:
        assert self.seen and not self.unplaced, self.unplaced
        for expected, asked, line in self.seen:
            assert asked.fn_name and "$" not in asked.fn_name, asked
            assert asked.line > 0 and asked.column > 0
            assert asked.budget_ms > 0, asked
            if asked.kind in _KINDS:
                assert (asked.fn_name, asked.kind, asked.file,
                        asked.line, asked.column) in self.recorded, asked
            if expected is None:
                assert asked.kind == "body" or asked.kind in _KINDS, asked
            elif expected == "call_pre" != asked.kind:
                # A call in a callee's contract has no record here.
                assert not any(
                    (fn, kind, at) == (asked.fn_name, "call_pre", line)
                    for fn, kind, _file, at, _column in self.recorded), (asked, line)
            else:
                assert asked.kind == expected, (expected, asked)


def _labels(
    program: Path, monkeypatch: pytest.MonkeyPatch, *argv: str,
) -> Labels:
    """The records are read where the verifier makes them: it later merges
    the records of one site and moves some to a branch of their value, and a
    question is about the record its answer makes."""
    labels = Labels()
    real, record = z3.Solver.check, ContractVerifier._record_obligation

    def recording(self: ContractVerifier, *a: Any, **k: Any) -> None:
        record(self, *a, **k)
        made = self.obligations[-1]
        [name] = display_link_names([made.fn_name], self._fn_source_names())
        labels.recorded.add(
            (name, made.kind, made.file, made.line, made.column))

    def spy(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        asked = waiting._asked.get()
        assert asked is not None
        try:
            expected, frame = _expected(sys._getframe(1))
        except AssertionError as unplaced:  # which the verifier would catch
            labels.unplaced.append(str(unplaced))
            return real(solver, *a)
        call = frame.f_locals.get("call_node") or frame.f_locals.get("call")
        span = getattr(call, "span", None)
        labels.seen.append((expected, asked, span.line if span else 0))
        return real(solver, *a)

    with monkeypatch.context() as m:
        m.setattr(z3.Solver, "check", spy)
        m.setattr(ContractVerifier, "_record_obligation", recording)
        labels.run = pipeline.cli(*(argv or ("verify",)), str(program))
    return labels


#: Every kind the solver is asked of, each proved once and refuted once.
_EVERY_KIND = """\
type Small = { @Int | @Int.0 < 10 };

public fn positive(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(@Int.result == @Int.0)
  effects(pure)
{ @Int.0 }

public fn proved(@Int, @Nat, @Nat, @Array<Int> -> @Int)
  requires(@Int.0 > 0 && @Int.0 < 9 && @Nat.1 > @Nat.0)
  requires(array_length(@Array<Int>.0) > 9)
  ensures(@Int.result > 0)
  effects(pure)
{
  let @Small = @Int.0 + 1;
  let @Nat = @Nat.1 - @Nat.0;
  let @Nat = @Int.0;
  assert(@Int.0 / @Int.0 == 1);
  let @Int = @Array<Int>.0[@Int.0];
  positive(@Int.1)
}

public fn count(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{ if @Nat.0 == 0 then { 0 } else { count(@Nat.0 - 1) } }

public fn refuted(@Int, @Nat, @Nat, @Array<Int> -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
  let @Bool = positive(@Int.0) / @Int.0 > @Array<Int>.0[@Int.0];
  let @Small = @Int.0;
  let @Nat = @Nat.1 - @Nat.0;
  let @Nat = @Int.0;
  assert(@Int.0 == 1);
  @Int.0 + 1
}

public forall<T> fn refuted_generic(@T, @Int -> @Small)
  requires(true)
  ensures(true)
  effects(pure)
{ @Int.0 }

public fn refuted_built_in(@Nat, @Bool -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{ string_repeat("ab", if @Bool.0 then { 0 } else { @Nat.0 }) }

public fn refuted_return(@Int -> @Small)
  requires(true)
  ensures(true)
  effects(pure)
{ @Int.0 }

public fn stuck(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{ if @Nat.0 == 0 then { 0 } else { stuck(@Nat.0) } }
"""


def test_repro_a_question_of_each_kind_is_said_to_be_about_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Three edits that lost the names of the call preconditions, the
    termination measures and every row inside a body passed the suite: it
    held that a question had a label, not which."""
    path = tmp_path / "main.vera"
    path.write_text(_EVERY_KIND, encoding="utf-8")
    labels = _labels(path, monkeypatch)
    assert labels.run is not None and labels.run.returncode == 1, labels.run
    labels.hold()
    for fns in ({"positive", "proved", "count"},
                {"refuted", "refuted_return", "stuck"}):
        asked = {a.kind for _e, a, _l in labels.seen if a.fn_name in fns}
        assert asked >= _KINDS - set(NOT_ASKED), (
            _KINDS - set(NOT_ASKED) - asked)
    assert {a.kind for _e, a, _l in labels.seen} >= {"premises"}
    inputs = _labels(path, monkeypatch, "test")
    inputs.hold()
    assert "inputs" in {a.kind for _e, a, _l in inputs.seen}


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
def test_a_question_is_about_the_obligation_that_asks_it(
    program: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    _labels(program, monkeypatch).hold()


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
    bases = {(path.relative_to(ROOT).as_posix(), node.name)
             for path in sorted((ROOT / "vera").rglob("*.py"))
             for node in pyast.walk(pyast.parse(
                 path.read_text(encoding="utf-8")))
             if isinstance(node, pyast.ClassDef) and any(
                 pyast.unparse(base).split(".")[-1] == "Solver"
                 for base in node.bases)}
    assert bases == {("vera/waiting.py", "WatchedSolver")}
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

    threads: list[int] = []
    real = z3.Solver.check

    def slow(solver: z3.Solver, *a: Any) -> z3.CheckSatResult:
        threads.append(len(_waiters()))
        return real(solver, *a)

    def ask() -> None:
        session = VerificationSession()
        if asks == "session":
            assert session.verify_source(_PROVED, file="main.vera").ok
        else:
            extensions.speculative_edit(
                session, [], (ROOT / "main.vera").as_uri(), _PROGRAM)

    monkeypatch.setattr(z3.Solver, "check", slow)
    # Every question outlasts the threshold.
    monkeypatch.setattr(waiting, "_ended_within", lambda over, seconds: False)
    ask()
    assert threads and set(threads) == {0}
    assert capfd.readouterr() == ("", "")
    # The same questions, with a listener: it is told of each obligation.
    told: list[waiting.Wait] = []
    with waiting.watching(told.append):
        ask()
    assert {wait.asked.kind for wait in told} >= {"ensures", "int_overflow"}


# =====================================================================
# 4. The process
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


#: ``vera``, whose solver sleeps on each question of the kind the first
#: argument names, if it names one.
_SLOW = """\
import sys, time
import z3
from vera import cli, waiting
slow, check = sys.argv.pop(1), z3.Solver.check
def slowed(solver, *assumptions):
    if waiting._asked.get().kind == slow:
        time.sleep(600)
    return check(solver, *assumptions)
z3.Solver.check = slowed
cli.main()
"""


def _could_be_named(path: Path) -> dict[str, str]:
    """What a notice may say it is working on in the program at *path*, and
    the kind of obligation that is: the verifier's own records, each in the
    command line's words for its kind.  A record is made whatever the solver
    answers, so the budget is the least there is."""
    return {
        f"{cli._WAITING_ON[row.kind]} '{row.fn_name}' "
        f"({path}, line {row.line}, column {row.column})": row.kind
        for row in pipeline.verify(path, timeout_ms=1).obligations
        if row.kind not in NOT_ASKED}


@pytest.mark.parametrize("slow", ["", "int_overflow"])
def test_repro_2145_the_line_arrives_during_the_real_wait(
    slow: str, tmp_path: Path,
) -> None:
    """The solver's ``check`` blocks in native code.  The line is read while
    the process still works on a question whose budget is far off.

    WHICH obligation is the first to reach the threshold is the machine's to
    say: the postcondition is never decided, and on a slow runner the
    arithmetic before it took two seconds of its own.  So each line names
    some obligation of the program, and *slow* makes that second order
    happen on any machine.  The exact figure and the count are held where
    the clock is the test's (`test_repro_2145_an_obligation_is_named_...`)."""
    path = tmp_path / "cubes.vera"
    path.write_text(_CUBES, encoding="utf-8")
    could = _could_be_named(path)
    assert {"ensures", "int_overflow"} <= set(could.values()), could
    process = subprocess.Popen(
        [sys.executable, "-c", _SLOW, slow, "verify", "--no-reconcile",
         "--timeout-ms", "600000", str(path)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        encoding="utf-8", cwd=ROOT,
        env={**os.environ, "PYTHONPATH": str(ROOT)})
    assert process.stderr is not None
    stuck = threading.Timer(_STUCK_S, process.kill)  # a line that never comes
    stuck.start()
    try:
        first = process.stderr.readline()
        running = process.poll() is None
    finally:
        stuck.cancel()
        process.kill()
    stdout, more = process.communicate(timeout=_STUCK_S)
    assert running and stdout == ""
    named = []
    # The next obligation's line may come before the process is stopped.
    for line in [first, *more.splitlines(keepends=True)]:
        said = re.fullmatch(
            r"still working: the solver has spent (\d+\.\d) s on (.*)\. "
            r"No action is needed\. It can take several questions of up to "
            r"600 s each; `--timeout-ms` sets that limit\.\n", line)
        assert said is not None, line
        assert waiting.NOTICE_AFTER_S <= float(said[1]) < 600
        assert said[2] in could, (line, could)
        named.append(said[2])
    assert len(set(named)) == len(named), named
    assert not slow or could[named[0]] == slow


#: ``vera`` with every question outlasting the threshold, and, where the
#: first argument is ``silent``, with no listener.  Where stderr is closed, a
#: file opened next takes its descriptor, and starts with that number.
_RUN = """\
import contextlib, sys
from vera import cli, waiting
waiting._ended_within = lambda over, seconds: False
if sys.argv.pop(1) == "silent":
    cli._say_still_working = lambda *a, **k: contextlib.nullcontext()
if sys.stderr is None:
    taken = open(sys.argv[-1] + ".taken", "wb", buffering=0)
    taken.write(b"%d" % taken.fileno())
cli.main()
"""


def _process(
    stderr: str, listens: str, *argv: str,
) -> tuple[int, bytes, bytes]:
    """``vera <argv>``'s exit status, stdout and stderr (what of it can be
    read), with a stderr that is a file, a pipe whose reader has exited,
    closed, or the null device."""
    command = [sys.executable, "-c", _RUN, listens, *argv]
    env = {**os.environ, "PYTHONPATH": str(ROOT)}
    if stderr == "closed":
        command = ["/bin/sh", "-c", 'exec "$@" 2>&-', "sh", *command]
    if stderr == "reader-exited":
        reads, writes = os.pipe()
        os.close(reads)
        try:
            run = subprocess.run(
                command, stdout=subprocess.PIPE, stderr=writes, cwd=ROOT,
                env=env, timeout=_STUCK_S, check=False)
        finally:
            os.close(writes)
        return run.returncode, run.stdout, b""
    run = subprocess.run(
        command, stdout=subprocess.PIPE, cwd=ROOT, env=env, check=False,
        stderr=subprocess.DEVNULL if stderr == "null" else subprocess.PIPE,
        timeout=_STUCK_S)
    return run.returncode, run.stdout, run.stderr or b""


@pytest.mark.parametrize("stderr", ["reader-exited", "closed", "null"])
@pytest.mark.parametrize("mode", MODES)
def test_a_line_that_cannot_be_written_leaves_nothing_behind(
    mode: str, stderr: str, tmp_path: Path,
) -> None:
    """The exit status and stdout are those of a run that writes no line."""
    if stderr == "closed" and sys.platform == "win32":
        pytest.skip("no shell to start a process with a closed descriptor")
    path = tmp_path / "main.vera"
    path.write_text(_PROVED, encoding="utf-8")
    argv = (*MODES[mode], str(path))
    assert _process(stderr, "listens", *argv) == _process(
        stderr, "silent", *argv)
    if stderr == "closed":
        # Nor is the line written to the file that has stderr's descriptor.
        assert _process(stderr, "listens", *argv) and (
            tmp_path / "main.vera.taken").read_bytes() == b"2"


def test_repro_a_reader_that_has_exited_moves_no_exit_status(
    tmp_path: Path,
) -> None:
    """`vera verify --json` on a slow contract exited 120: the line stayed in
    stderr's buffer, and failed again at the interpreter's last flush."""
    path = tmp_path / "main.vera"
    path.write_text(_PROVED, encoding="utf-8")
    argv = ("verify", "--json", str(path))
    read, stdout, said = _process("read", "listens", *argv)
    assert read == 0 and said.count(b"still working: ") > 1
    assert _process("reader-exited", "listens", *argv) == (0, stdout, b"")
