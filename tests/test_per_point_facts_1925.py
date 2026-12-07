"""Each row's query holds the facts learned before its own point (#1925).

A fact the verifier learns while it translates a function body (a callee's
`ensures`, a call result's refinement, a `match` arm's facts) holds from the
point in evaluation order at which the compiled code learns it.  Before
#1925 every such fact went into one base context that every query of the
body read whole, so a fact learned at a call proved a row that runs BEFORE
the call: on the runs that stop at the row, the call is never made.

Each test below names one such row.  It asserts that the row is not
`verified`, and it runs the program at an input that violates the row and
asserts that the run stops at that row's check, which is why `verified`
was false.  The class instrument is `tests/test_per_point_facts_matrix_1925.py`.
"""

from __future__ import annotations

import pytest

from tests import pipeline

FILE = "cell.vera"

#: `g`'s `Nat` result with its postcondition gives `@Int.0 * 2^60 <= 2^63 - 1`,
#: that is `@Int.0 <= 7`, on every run that RETURNS from `g`.
_G = """\
private fn g(@Int -> @Nat)
  requires(@Int.0 >= 0)
  ensures(nat_to_int(@Nat.result) == @Int.0 * 1152921504606846976)
  effects(pure)
{
  let @Nat = @Int.0 * 1152921504606846976;
  @Nat.0
}

type Small = { @Int | @Int.0 <= 7 };

"""


def _fn(name: str, body: str) -> str:
    return (f"public fn {name}(@Int -> @Int)\n  requires(@Int.0 >= 0)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n{body}\n}}\n\n")


def _verify(source: str) -> pipeline.Verified:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    return verified


def _row(verified: pipeline.Verified, fn: str, kind: str,
         line: int, column: int) -> tuple[str, str]:
    found = [(o.status, o.error_code) for o in verified.obligations
             if (o.fn_name, o.kind, o.line, o.column)
             == (fn, kind, line, column)]
    assert len(found) == 1, (fn, kind, line, column, [
        (o.fn_name, o.kind, o.line, o.column, o.status)
        for o in verified.obligations])
    return found[0]


def _trap(source: str, fn: str, arg: int) -> str:
    ran = pipeline.run(source, fn, [arg], file=FILE)
    assert ran.trap is not None, f"{fn}({arg}) returned without a trap"
    return str(ran.trap).lower()


# =====================================================================
# A callee's `ensures` at a later statement proves an earlier row: one
# test a row kind.  At x = 8 the row's check stops the run before `g`.
# =====================================================================

_LATER_CALL = {
    # fn: (row kind, line, column, the row's statement, trap text)
    "t_div": ("div_zero", 17, 14, "let @Int = 100 / (@Int.0 - 8);",
              "division by zero"),
    "t_ovf": ("int_overflow", 17, 14,
              "let @Int = @Int.0 * 1152921504606846976;", "overflow"),
    "t_idx": ("index_bounds", 17, 14,
              "let @Int = [1, 2, 3, 4, 5, 6, 7, 8][@Int.0];", "out of bounds"),
    "t_natbind": ("nat_bind", 17, 14, "let @Nat = 7 - @Int.0;", "nat"),
    "t_refine": ("refine_bind", 17, 16, "let @Small = @Int.0;", "refinement"),
}


def _later_call(fn: str) -> str:
    stmt = _LATER_CALL[fn][3]
    tail = ("  nat_to_int(g(@Int.0)) + 1" if "@Nat =" in stmt
            or "@Small =" in stmt else "  nat_to_int(g(@Int.1)) + @Int.0")
    return _G + _fn(fn, f"  {stmt}\n{tail}")


def test_repro_div_zero_before_a_call_is_not_proved_by_its_ensures() -> None:
    _assert_later_call_row("t_div")


def test_repro_overflow_before_a_call_is_not_proved_by_its_ensures() -> None:
    _assert_later_call_row("t_ovf")


def test_repro_index_before_a_call_is_not_proved_by_its_ensures() -> None:
    _assert_later_call_row("t_idx")


def test_repro_nat_bind_before_a_call_is_not_proved_by_its_ensures() -> None:
    _assert_later_call_row("t_natbind")


def test_repro_refine_bind_before_a_call_is_not_proved_by_its_ensures() -> None:
    _assert_later_call_row("t_refine")


def _assert_later_call_row(fn: str) -> None:
    kind, line, column, _stmt, trap = _LATER_CALL[fn]
    source = _later_call(fn)
    status, _code = _row(_verify(source), fn, kind, line, column)
    assert status != "verified", (fn, kind)
    assert trap in _trap(source, fn, 8)


def test_after_the_call_the_ensures_proves_the_row() -> None:
    """The control: the same division AFTER the call is proved by `g`'s
    postcondition, and every run that reaches it has returned from `g`."""
    source = _G + _fn(
        "t_after", "  let @Nat = g(@Int.0);\n"
        "  100 / (@Int.0 - 8) + nat_to_int(@Nat.0)")
    status, _ = _row(_verify(source), "t_after", "div_zero", 18, 3)
    assert status == "verified"


# =====================================================================
# Within one expression: a binary operator's left operand runs before its
# right one, and a call's first argument before its second (spec §4.1,
# §11.3.3); an `if` condition before either branch.
# =====================================================================

_ADD2 = """\
private fn add2(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}

"""

_OPERANDS = {
    "t_binop_left": ("  100 / (@Int.0 - 8) + nat_to_int(g(@Int.0))", 3),
    "t_args_first": ("  add2(100 / (@Int.0 - 8), nat_to_int(g(@Int.0)))", 8),
    "t_if_cond": ("  if 100 / (@Int.0 - 8) > 0 then { nat_to_int(g(@Int.0)) }"
                  " else { nat_to_int(g(@Int.0)) }", 6),
}


@pytest.mark.parametrize("fn", sorted(_OPERANDS))
def test_repro_a_later_operand_does_not_prove_an_earlier_one(fn: str) -> None:
    body, column = _OPERANDS[fn]
    source = _G + _ADD2 + _fn(fn, body)
    status, _ = _row(_verify(source), fn, "div_zero", 25, column)
    assert status != "verified", fn
    assert "division by zero" in _trap(source, fn, 8)


@pytest.mark.parametrize("fn,body,column", [
    ("t_binop_right", "  nat_to_int(g(@Int.0)) + 100 / (@Int.0 - 8)", 27),
    ("t_args_second", "  add2(nat_to_int(g(@Int.0)), 100 / (@Int.0 - 8))", 31),
])
def test_an_earlier_operand_proves_a_later_one(
        fn: str, body: str, column: int) -> None:
    """The control: with the call first, the division runs after `g` has
    returned, and the postcondition proves it."""
    source = _G + _ADD2 + _fn(fn, body)
    status, _ = _row(_verify(source), fn, "div_zero", 25, column)
    assert status == "verified"


# =====================================================================
# A stand-in argument: the callee's `ensures` restates its parameter's
# refinement, which proved the call's own argument row (#1925, comment 1).
# =====================================================================

_NEED_POS = """\
type Pos = {{ @Int | @Int.0 > 0 }};

private fn need_pos(@Pos -> @Int)
  requires(true)
  ensures({ensures})
  effects(pure)
{{
  @Pos.0
}}

public fn k(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Random>)
{{
  let @Int = Random.random_int(@Int.0, @Int.0);
  need_pos(@Int.0)
}}
"""


def test_repro_a_callee_ensures_does_not_prove_its_own_argument() -> None:
    source = _NEED_POS.format(ensures="@Pos.0 > 0")
    status, code = _row(_verify(source), "k", "refine_bind", 17, 12)
    assert status != "verified"
    assert "refinement" in _trap(source, "k", -3)


def test_the_argument_row_without_the_ensures_is_the_same() -> None:
    """The control: without the postcondition the row is what the fixed
    verifier gives with it, a runtime check (E506)."""
    with_ensures = _row(_verify(_NEED_POS.format(ensures="@Pos.0 > 0")),
                        "k", "refine_bind", 17, 12)
    without = _row(_verify(_NEED_POS.format(ensures="true")),
                   "k", "refine_bind", 17, 12)
    assert without == ("tier3", "E506")
    assert with_ensures == without


# =====================================================================
# A `match` is translated last arm first, so a call's precondition in an
# earlier arm was checked with the later arms' facts in the context: the
# answer depended on the order the arms are written in.
# =====================================================================

_MATCH_ORDER = """\
type Small = {{ @Int | @Int.0 < 10 }};

private fn need_small(@Int -> @Int)
  requires(@Int.0 < 10)
  ensures(true)
  effects(pure)
{{
  @Int.0
}}

public fn go(@Tuple<Int, Int>, @Option<Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  let Tuple<@Int, @Int> = @Tuple<Int, Int>.0;
  match @Option<Int>.0 {{
{arms}
  }}
}}

public fn main_go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  go(Tuple(@Int.0, 0), Some(1))
}}
"""

_SOME = "    Some(@Int) -> need_small(@Int.2)"
_NONE = """\
    None -> {
      let @Tuple<Small, Int> = @Tuple<Int, Int>.0;
      match @Tuple<Small, Int>.0 { Tuple(@Small, @Int) -> @Small.0 }
    }"""


def _call_pre(source: str) -> tuple[str, str]:
    rows = [(o.status, o.error_code) for o in _verify(source).obligations
            if o.fn_name == "go" and o.kind == "call_pre"]
    assert len(rows) == 1, rows
    return rows[0]


def test_repro_a_match_arm_answers_the_same_in_either_order() -> None:
    some_first = _MATCH_ORDER.format(arms=f"{_SOME},\n{_NONE}")
    none_first = _MATCH_ORDER.format(arms=f"{_NONE},\n{_SOME}")
    assert _call_pre(some_first) == _call_pre(none_first) == ("violated", "E501")
    for source in (some_first, none_first):
        assert "precondition" in _trap(source, "main_go", 50)


# =====================================================================
# A fact the callee states of its argument's range (`k`), with `g`'s
# postcondition, bounds the parameter: learned at the call AFTER the
# division, it proved the division.
# =====================================================================

_LEAK_DIV = """\
private fn g(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 * 1152921504606846976)
  effects(pure)
{
  @Int.0 * 1152921504606846976
}

private fn k(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 9223372036854775807)
  effects(pure)
{
  0
}

public fn top(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = 100 / (@Int.0 - 8);
  @Int.0 + k(g(@Int.1))
}
"""


def test_repro_a_division_before_a_call_chain_is_not_proved() -> None:
    status, _ = _row(_verify(_LEAK_DIV), "top", "div_zero", 22, 14)
    assert status != "verified"
    assert "division by zero" in _trap(_LEAK_DIV, "top", 8)
