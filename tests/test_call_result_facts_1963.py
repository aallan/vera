"""A call's result has its return type at the rows after the call (#1963).

The rule (spec §6.4.3): a value a call returns is a value of the callee's
declared return type, so an obligation evaluated after the call has returned
may rest on what that type states of the result (an `Int`'s range, a `Nat`'s,
a refinement at any depth the type writes one).  A run in which the callee
could not produce such a value did not reach the later row: it stopped inside
the callee or at the callee's own return check.

Since 0.2.9 a call's argument that is itself a call's result had no range in
the solver, and a call's facts are held under its arguments' ranges for an
obligation that asks what a type states of a value (#1928): `nat_sub`,
`nat_bind` and `int_overflow`.  So `k2(3) - k2(i0(3))` lost `k2`'s
postcondition and was refused, while `k2(3) - k2(3)` was proved.  Each test
below is a row 0.2.8 proved, `verified` again, beside its literal-argument
control, and the program runs to completion.  The rows the rule forbids (at
or before the call) are pinned in `tests/test_per_point_facts_1925.py` and
in the class instrument, `tests/test_call_result_facts_matrix_1963.py`.
"""

from __future__ import annotations

from tests import pipeline

FILE = "cell.vera"

#: `i0` states nothing of its result; `k2` and `ki` fix theirs at 20.
_PRELUDE = """\
private fn i0(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn k2(@Int -> @Nat)
  requires(true)
  ensures(@Nat.result == 20)
  effects(pure)
{
  20
}

private fn ki(@Int -> @Int)
  requires(true)
  ensures(@Int.result == 20)
  effects(pure)
{
  20
}

"""


def _top(ret: str, ensures: str, body: str) -> str:
    return (_PRELUDE + f"public fn top(@Unit -> @{ret})\n  requires(true)\n"
            f"  ensures({ensures})\n  effects(pure)\n{{\n  {body}\n}}\n")


def _status(source: str, fn: str, kind: str, expr: str) -> str:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    found = [o.status for o in verified.obligations
             if (o.fn_name, o.kind, o.expr_text) == (fn, kind, expr)]
    assert len(found) == 1, (fn, kind, expr, [
        (o.fn_name, o.kind, o.expr_text, o.status)
        for o in verified.obligations])
    return found[0]


def _assert_beside_control(
        ret: str, ensures: str, body: str, kind: str, expr: str) -> None:
    """The row over `i0(3)` and the same row over the literal `3` are both
    `verified`, and the program returns from `top` without a trap."""
    for arg in ("i0(3)", "3"):
        source = _top(ret, ensures, body.replace("ARG", arg))
        row = expr.replace("ARG", arg)
        assert _status(source, "top", kind, row) == "verified", (arg, row)
        ran = pipeline.run(source, "top", [], file=FILE)
        assert ran.ok, (arg, ran.trap)


def test_repro_1963_the_issue_program_nat_sub() -> None:
    _assert_beside_control(
        "Nat", "true", "k2(3) - k2(ARG)", "nat_sub", "k2(3) - k2(ARG)")


def test_repro_1963_nat_sub_with_the_inner_result_bound_by_a_let() -> None:
    for arg in ("i0(3)", "3"):
        source = _top("Nat", "true",
                      f"let @Int = {arg};\n  k2(3) - k2(@Int.0)")
        assert _status(source, "top", "nat_sub", "k2(3) - k2(@Int.0)") == (
            "verified"), arg
        assert pipeline.run(source, "top", [], file=FILE).ok, arg


def test_repro_1963_nat_bind_of_a_difference_on_the_left() -> None:
    _assert_beside_control(
        "Nat", "true", "k2(ARG) - 20", "nat_bind", "{ k2(ARG) - 20 }")


def test_repro_1963_nat_bind_of_a_difference_on_the_right() -> None:
    _assert_beside_control(
        "Nat", "true", "20 - k2(ARG)", "nat_bind", "{ 20 - k2(ARG) }")


def test_repro_1963_nat_bind_with_the_outer_result_bound_by_a_let() -> None:
    _assert_beside_control(
        "Nat", "true", "let @Nat = k2(ARG);\n  @Nat.0 - 20", "nat_bind",
        "@Nat.0 - 20")


def test_repro_1963_int_overflow_of_a_sum_with_a_literal() -> None:
    _assert_beside_control(
        "Int", "true", "ki(ARG) + 9223372036854775787", "int_overflow",
        "ki(ARG) + 9223372036854775787")


def test_repro_1963_int_overflow_of_a_sum_of_two_calls() -> None:
    _assert_beside_control(
        "Int", "@Int.result == 40", "ki(ARG) + ki(ARG)", "int_overflow",
        "ki(ARG) + ki(ARG)")


def test_repro_1963_int_overflow_of_a_divisor() -> None:
    _assert_beside_control(
        "Int", "true", "100 / (ki(ARG) - 19)", "int_overflow", "ki(ARG) - 19")


def test_repro_1963_int_overflow_of_an_index() -> None:
    _assert_beside_control(
        "Int", "true", "[1, 2, 3][ki(ARG) - 19]", "int_overflow",
        "ki(ARG) - 19")


#: The nightly generator's seed 6500796 (run 47573933240), as it wrote it:
#: the inner call takes and returns a data type and the outer call has three
#: parameters.  `m1`'s result is 20 on both sides of the subtraction.
_SEED_6500796 = """\
public data Tally {
  Amber(Int),
  Basalt
}

private fn m0(@Tally -> @Tally)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Tally.0
}

private fn m1(@Int, @Tally, @Nat -> @Nat)
  requires(@Int.0 >= -29 && @Int.0 <= -17)
  requires(@Nat.0 >= 20 && @Nat.0 <= 22)
  ensures(@Nat.result == 20)
  effects(pure)
{
  20
}

public fn m2(@Bool, @Int -> @Nat)
  requires(@Int.0 >= -2 && @Int.0 <= 22)
  ensures(@Nat.result <= 0)
  effects(pure)
{
  m1(-18, Basalt, 20) - m1(-23, ARG, 22)
}
"""


def test_repro_1963_the_generator_seed_6500796() -> None:
    for arg in ("m0(Basalt)", "Basalt"):
        source = _SEED_6500796.replace("ARG", arg)
        row = f"m1(-18, Basalt, 20) - m1(-23, {arg}, 22)"
        assert _status(source, "m2", "nat_sub", row) == "verified", arg
        assert _status(source, "m2", "ensures", "@Nat.result <= 0") == (
            "verified"), arg
        ran = pipeline.run(source, "m2", [1, 0], file=FILE)
        assert ran.ok, (arg, ran.trap)
