"""The solver that asks a question in stages (#2107) is watched (#2145).

`CallSolver` hands each stage to `super().check`.  With `z3.Solver` as its
base that is Z3's own, past the watch, and a long wait is silent."""

from collections.abc import Callable

import pytest
import z3

from vera import smt, waiting

ASKED = waiting.Asked("f", "ensures", None, 1, 1, 1000)


@pytest.mark.parametrize("make", [
    lambda: smt.CallSolver(), lambda: smt.FreshSolver(),
    lambda: smt.SmtContext().solver])
def test_a_question_of_the_call_solver_is_told(
    make: Callable[[], z3.Solver], monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(waiting, "_ended_within", lambda over, seconds: False)
    told: list[waiting.Wait] = []
    solver = make()
    solver.add(z3.Int("x") > 0)
    with waiting.watching(told.append), waiting.asking(ASKED):
        assert solver.check() == z3.sat
    assert [wait.asked for wait in told] == [ASKED]


def test_the_stages_of_a_question_are_one_wait(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Two stages of 1.5 s each: neither is over the threshold, and the
    question is, so it is told in its second stage, once."""
    clock, waits = [0.0], []

    def ended_within(over: object, seconds: float) -> bool:
        waits.append(seconds)
        return seconds > 1.5

    def check(solver: z3.Solver, *assumptions: object) -> z3.CheckSatResult:
        clock[0] += 1.5
        return z3.unknown

    f = z3.Function("f", z3.IntSort(), z3.IntSort())
    x, y, first, second = z3.Ints("x y first second")
    solver = smt.CallSolver()
    solver.note_call(first, f(x))
    solver.note_call(second, f(y))
    solver.add(first != second)
    monkeypatch.setattr(waiting, "_now", lambda: clock[0])
    monkeypatch.setattr(waiting, "_ended_within", ended_within)
    monkeypatch.setattr(z3.Solver, "check", check)
    told: list[waiting.Wait] = []
    with waiting.watching(told.append), waiting.asking(ASKED):
        solver.check()
    assert waits == [2.0, 0.5]
    assert [wait.asked for wait in told] == [ASKED]
