"""The configurable Z3 budget (#1350).

Before this knob the per-query budget was hardcoded at 10 s, which made the
TIER of a borderline obligation a property of the host rather than of the
program: `examples/ephemeris.vera`'s `julian_century` refine_bind proves in
roughly 9-11 s, so it discharged at Tier 1 on a cold fast run and fell to
Tier 3 on a slower or warmer one.  The corpus-wide pin in
`test_verifier_adt_decreases.py` measured 413 T1 cold and 412 T1 after a
single prior verification in the same process.

Two things are pinned here.  The resolution ORDER — explicit argument, then
`VERA_Z3_TIMEOUT_MS`, then the default — with malformed values raising rather
than silently reverting, because a budget that quietly falls back is
indistinguishable from the host-sensitivity the knob exists to remove.  And
the REGRESSION itself: at a generous budget the boundary obligation proves
whether the process is cold or warm.
"""

from __future__ import annotations

import json
from collections.abc import Callable
from dataclasses import dataclass
from itertools import accumulate
from pathlib import Path
from types import SimpleNamespace

import pytest

from vera.verifier import _PREMISE_CHECK_TIMEOUT_MS
import z3

from vera import smt as smt_module
from vera.obligations.session import VerificationSession
from vera.smt import (
    DEFAULT_Z3_TIMEOUT_MS,
    STAGE_SHARES,
    Z3_TIMEOUT_ENV,
    CallSolver,
    Z3BudgetError,
    resolve_timeout_ms,
)
from vera.verifier import ContractVerifier
from tests import pipeline

#: The bound each call below that this file makes to the pipeline had as a
#: `vera` process; in process it is the call's budget (tests/pipeline.py).
_BUDGET_S = 180

ROOT = Path(__file__).parent.parent
EXAMPLES = ROOT / "examples"


class TestBudgetResolution:
    """Explicit argument > environment > default."""

    def test_default_when_nothing_set(self, monkeypatch: pytest.MonkeyPatch) -> None:
        monkeypatch.delenv(Z3_TIMEOUT_ENV, raising=False)
        assert resolve_timeout_ms() == DEFAULT_Z3_TIMEOUT_MS

    def test_environment_is_honoured(self, monkeypatch: pytest.MonkeyPatch) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, "45000")
        assert resolve_timeout_ms() == 45_000

    def test_explicit_argument_beats_environment(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, "45000")
        assert resolve_timeout_ms(7_000) == 7_000

    def test_unset_environment_falls_back(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """Only an ABSENT variable is "nobody chose"."""
        monkeypatch.delenv(Z3_TIMEOUT_ENV, raising=False)
        assert resolve_timeout_ms() == DEFAULT_Z3_TIMEOUT_MS

    @pytest.mark.parametrize("bad", ["abc", "0", "-5", "1.5", "", "   "])
    def test_malformed_environment_raises(
        self, monkeypatch: pytest.MonkeyPatch, bad: str
    ) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, bad)
        with pytest.raises(Z3BudgetError, match=Z3_TIMEOUT_ENV):
            resolve_timeout_ms()

    @pytest.mark.parametrize("bad", [0, -1])
    def test_non_positive_explicit_raises(self, bad: int) -> None:
        with pytest.raises(Z3BudgetError):
            resolve_timeout_ms(bad)


class TestBudgetReachesTheVerifier:
    """The seams that construct a solver consult the same resolution."""

    def test_verifier_reads_the_environment(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, "31000")
        assert ContractVerifier(pipeline.typed()).timeout_ms == 31_000

    def test_explicit_argument_beats_environment_at_the_seam(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, "31000")
        assert ContractVerifier(pipeline.typed(), timeout_ms=9_000).timeout_ms == 9_000


class TestCliFlag:
    """`vera verify --timeout-ms` — the measurement surface."""

    def _run(
        self, args: list[str], env_extra: dict[str, str] | None = None,
    ) -> pipeline.CliResult:
        """``vera <args>``, in process, with the budget variable unset
        unless *env_extra* sets it, so the ambient environment decides
        nothing."""
        changes: dict[str, str | None] = {Z3_TIMEOUT_ENV: None, **(env_extra or {})}
        return pipeline.cli(*args, env=changes, budget_s=_BUDGET_S)

    def test_json_reports_the_effective_budget(self) -> None:
        r = self._run(["verify", "--json", "--timeout-ms", "60000",
                       str(EXAMPLES / "factorial.vera")])
        assert r.returncode == 0, r.stderr
        assert json.loads(r.stdout)["verification"]["timeout_ms"] == 60_000

    def test_json_reports_the_default_when_unset(self) -> None:
        r = self._run(["verify", "--json", str(EXAMPLES / "factorial.vera")])
        assert r.returncode == 0, r.stderr
        got = json.loads(r.stdout)["verification"]["timeout_ms"]
        assert got == DEFAULT_Z3_TIMEOUT_MS

    def test_flag_beats_environment(self) -> None:
        r = self._run(["verify", "--json", "--timeout-ms", "12345",
                       str(EXAMPLES / "factorial.vera")],
                      {Z3_TIMEOUT_ENV: "60000"})
        assert r.returncode == 0, r.stderr
        assert json.loads(r.stdout)["verification"]["timeout_ms"] == 12_345

    def test_environment_reaches_verify_without_a_flag(self) -> None:
        r = self._run(["verify", "--json", str(EXAMPLES / "factorial.vera")],
                      {Z3_TIMEOUT_ENV: "60000"})
        assert r.returncode == 0, r.stderr
        assert json.loads(r.stdout)["verification"]["timeout_ms"] == 60_000

    @pytest.mark.parametrize("bad", ["abc", "0", "-5"])
    def test_malformed_flag_is_a_loud_error(self, bad: str) -> None:
        r = self._run(["verify", "--timeout-ms", bad,
                       str(EXAMPLES / "factorial.vera")])
        assert r.returncode == 1
        assert "--timeout-ms" in (r.stderr + r.stdout)

    def test_malformed_environment_is_a_loud_error(self) -> None:
        """Not a traceback out of the solver's construction seam."""
        r = self._run(["verify", str(EXAMPLES / "factorial.vera")],
                      {Z3_TIMEOUT_ENV: "abc"})
        assert r.returncode == 1
        out = r.stderr + r.stdout
        assert Z3_TIMEOUT_ENV in out
        assert "Traceback" not in out

    @pytest.mark.parametrize(
        "command", ["lsp", "version", "builtins", "effects", "errors"]
    )
    def test_no_file_commands_reject_the_flag(self, command: str) -> None:
        """The refusal must precede the commands that take no file argument.

        These dispatch early in `main()`, before the file-argument handling,
        so a refusal placed with the other flag parsing never runs for them:
        `vera lsp --timeout-ms 5000` would start the language server and
        ignore the flag, which is the silent no-op the refusal exists to
        prevent.  `lsp` is the one that matters most — it blocks until the
        client disconnects, so the ignored flag is invisible.
        """
        r = self._run([command, "--timeout-ms", "5000"])
        assert r.returncode == 1, (r.returncode, r.stdout, r.stderr)
        assert "--timeout-ms" in (r.stderr + r.stdout)

    @pytest.mark.parametrize("command", ["version", "builtins"])
    def test_no_file_commands_are_unaffected_without_the_flag(
        self, command: str
    ) -> None:
        """The guard must not disturb their ordinary path."""
        r = self._run([command])
        assert r.returncode == 0, (r.returncode, r.stderr)

    def test_a_stray_environment_value_does_not_break_compile(self) -> None:
        """`compile` never builds a solver, so it must be unaffected."""
        r = self._run(["compile", "--wat", str(EXAMPLES / "factorial.vera")],
                      {Z3_TIMEOUT_ENV: "abc"})
        assert r.returncode == 0, r.stderr


@dataclass(frozen=True)
class Question:
    """One question put to a `CallSolver`: the budget in force when it was
    asked, and the numbers its stages gave the solver, in order."""

    budget: int
    given: list[int]


class Timeouts:
    """Every timeout the solvers are given while `during` runs a function, on
    a clock of the test's own.  It stands still; or, where *spends*, every
    check takes all the time it was given and every reading of the clock a
    millisecond."""

    def __init__(self, *, spends: bool = False) -> None:
        self.seen: list[int] = []
        self.questions: list[Question] = []
        self._spends = spends
        self._now = 0
        #: What each solver was last given, by its id, and the solvers, held
        #: so that no id is another's.
        self._limit: dict[int, int] = {}
        self._solvers: list[z3.Solver] = []
        self._asking: Question | None = None

    def during(self, fn: Callable[[], object]) -> Timeouts:
        put, check, ask = z3.Solver.set, z3.Solver.check, CallSolver.check

        def given(solver: z3.Solver, *args: object, **keys: object) -> None:
            named = {**dict(zip(args[::2], args[1::2], strict=True)), **keys}
            if "timeout" in named:
                limit = named["timeout"]
                assert isinstance(limit, int)
                self.seen.append(limit)
                self._limit[id(solver)] = limit
                self._solvers.append(solver)
                if self._asking is not None:
                    self._asking.given.append(limit)
            put(solver, *args, **keys)

        def checked(
            solver: z3.Solver, *extra: z3.ExprRef,
        ) -> z3.CheckSatResult:
            if self._spends:
                self._now += self._limit[id(solver)]
            return check(solver, *extra)

        def asked(
            solver: CallSolver, *extra: z3.ExprRef,
        ) -> z3.CheckSatResult:
            question = Question(self._limit[id(solver)], [])
            self._asking = question
            try:
                return ask(solver, *extra)
            finally:
                self._asking = None
                assert question.given.pop() == question.budget, (
                    "a question left its solver a budget that is not the one "
                    "it was asked under")
                self.questions.append(question)

        def monotonic() -> float:
            self._now += self._spends
            return self._now / 1000

        with pytest.MonkeyPatch.context() as patch:
            patch.setattr(z3.Solver, "set", given)
            patch.setattr(z3.Solver, "check", checked)
            patch.setattr(CallSolver, "check", asked)
            patch.setattr(
                smt_module, "time", SimpleNamespace(monotonic=monotonic))
            fn()
        return self


def _limits(budget: int) -> list[int]:
    """What the stages of a question are given where no time passes: each its
    own share of *budget* and all that the stages before it left."""
    return [int(budget * share) for share in accumulate(STAGE_SHARES.values())]


class TestBudgetReachesTheSolver:
    """PLUMBING: the resolved budget arrives at the Z3 solver's parameters.

    Deliberately introspective rather than timed.  A test that asserted a
    contract proves within N seconds measures the machine, which is the
    defect this knob exists to remove — it would fail on a loaded CI worker
    for the same reason the hardcoded budget did.  Spying on
    ``z3.Solver.set`` instead answers the only question the knob owns: does
    the number a caller chose reach the solver?  What a stage of a question
    is given is what its share of that number has left (`STAGE_SHARES`), so
    the clock it is read from is the test's own (:class:`Timeouts`).
    """

    def _assert_budget(self, timeouts: Timeouts, budget: int) -> None:
        """*budget* is where every number the solver is given comes from.

        #1451 added a two-stage premise-consistency screen.  Stage 1 runs
        under its own short budget, so a second budget is expected here.
        With the clock still, the numbers are those two and, exactly, each
        stage's share of the one in force: any other is a leak.  The LAST
        value set is the caller's, so every obligation still to be discharged
        runs under the budget the caller chose.
        """
        seen = timeouts.seen
        assert seen, "the solver was never given a timeout"
        screening = min(_PREMISE_CHECK_TIMEOUT_MS, budget)
        assert set(seen) == {
            budget, screening, *_limits(budget), *_limits(screening)[:2]}, (
                budget, screening, seen)
        assert seen[-1] == budget, (
            f"the run's budget was not restored after the #1451 screening "
            f"query: {seen}"
        )
        assert {q.budget for q in timeouts.questions} == {budget, screening}
        for question in timeouts.questions:
            limits = _limits(question.budget)
            assert question.given in (
                [question.budget], *(limits[:n + 1] for n in range(5))), (
                    question)
        assert _limits(budget) in [q.given for q in timeouts.questions], (
            "no question went through every stage")

    # A tiny program: this asks where the budget went, not what was proved.
    # Its claim reads two results of one function, so it goes through every
    # stage a question has, and the premises screened after it hold both.
    SOURCE = (
        "private fn g(@Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  @Int.0\n"
        "}\n\n"
        "public fn f(@Int, @Int -> @Bool)\n"
        "  requires(true)\n"
        "  ensures(@Bool.result)\n"
        "  effects(pure)\n"
        "{\n"
        "  g(@Int.0 + @Int.1) == g(@Int.1 + @Int.0)\n"
        "}\n"
    )

    def _cold(self, timeout_ms: int | None = None) -> None:
        verified = pipeline.verify(self.SOURCE, timeout_ms=timeout_ms)
        assert verified.ran, verified.checked.errors

    def _warm(self, timeout_ms: int | None = None) -> None:
        VerificationSession(timeout_ms=timeout_ms).verify_source(
            self.SOURCE, file="budget_warm.vera")

    def test_explicit_argument_reaches_the_solver_cold(self) -> None:
        seen = Timeouts().during(lambda: self._cold(timeout_ms=33_000))
        self._assert_budget(seen, 33_000)

    def test_environment_reaches_the_solver_cold(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, "27000")
        self._assert_budget(Timeouts().during(self._cold), 27_000)

    def test_default_reaches_the_solver_cold(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.delenv(Z3_TIMEOUT_ENV, raising=False)
        self._assert_budget(
            Timeouts().during(self._cold), DEFAULT_Z3_TIMEOUT_MS)

    def test_explicit_argument_reaches_the_solver_warm(self) -> None:
        """The warm session builds its own context — same budget, same place."""
        seen = Timeouts().during(lambda: self._warm(timeout_ms=41_000))
        self._assert_budget(seen, 41_000)

    def test_environment_reaches_the_solver_warm(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv(Z3_TIMEOUT_ENV, "23000")
        self._assert_budget(Timeouts().during(self._warm), 23_000)

    def test_warm_and_cold_agree_on_the_budget_they_apply(self) -> None:
        """The oracle's property, at the plumbing level.

        A warm session and a cold verify given the same budget must hand the
        solver the same number — if they diverged here, warm/cold tier
        equality would be luck rather than a property.
        """
        cold = Timeouts().during(lambda: self._cold(timeout_ms=17_000))
        warm = Timeouts().during(lambda: self._warm(timeout_ms=17_000))
        self._assert_budget(cold, 17_000)
        self._assert_budget(warm, 17_000)
        assert set(cold.seen) == set(warm.seen), (cold.seen, warm.seen)

    @pytest.mark.parametrize("road", ["cold", "warm"])
    @pytest.mark.parametrize("budget", [17_000, 200])
    def test_no_question_is_given_more_than_its_budget(
        self, budget: int, road: str,
    ) -> None:
        """Where every check takes all it is given: the stages of a question
        are given no more than the budget in force between them, and the run
        ends on the caller's."""
        run = getattr(self, f"_{road}")
        timeouts = Timeouts(spends=True).during(
            lambda: run(timeout_ms=budget))
        screening = min(_PREMISE_CHECK_TIMEOUT_MS, budget)
        assert {q.budget for q in timeouts.questions} == {budget, screening}
        for question in timeouts.questions:
            assert all(0 < n <= question.budget for n in question.given)
            assert sum(question.given) <= question.budget, question
        assert max(len(q.given) for q in timeouts.questions) == len(
            STAGE_SHARES), "no question went through every stage"
        assert timeouts.seen[-1] == budget

    @pytest.mark.parametrize("road", ["cold", "warm"])
    def test_a_stage_with_no_whole_millisecond_left_is_not_asked(
        self, road: str,
    ) -> None:
        """The solver takes whole milliseconds, and 0 is no limit at all.  So
        what is left is rounded down, and a stage with less than one left has
        no attempt: one of a millisecond would pass the budget."""
        timeouts = Timeouts(spends=True).during(
            lambda: getattr(self, f"_{road}")(timeout_ms=1))
        assert timeouts.questions
        assert all(q.given == [] for q in timeouts.questions)
        assert set(timeouts.seen) == {1}
