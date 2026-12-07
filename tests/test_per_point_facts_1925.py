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

import gc

import pytest
import z3

from tests import pipeline
from vera import ast
from vera.smt import SmtContext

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


# =====================================================================
# A call's precondition is checked where the call runs: after its
# arguments, before its body.  A call written inside the precondition
# is part of that check, so what it states proves the precondition.
# =====================================================================

_JOINED = """\
private fn need_pos(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(@Int.result == @Int.0)
  effects(pure)
{
  @Int.0
}

private fn joined(@Int -> @Int)
  requires(@Int.0 >= 1 && need_pos(@Int.0) > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

public fn direct(@Int -> @Int)
  requires(@Int.0 >= 1)
  ensures(true)
  effects(pure)
{
  joined(@Int.0)
}

public fn walked(@Int -> @String)
  requires(@Int.0 >= 1)
  ensures(true)
  effects(pure)
{
  "\\(joined(@Int.0))"
}
"""


@pytest.mark.parametrize(("fn", "line", "column"), [
    # Translation reaches the call: its precondition is checked as the
    # call is translated.
    ("direct", 22, 3),
    # Translation does not reach an interpolated part: the walk checks it.
    ("walked", 30, 6),
])
def test_a_call_in_a_precondition_proves_that_precondition(
        fn: str, line: int, column: int) -> None:
    """`need_pos(@Int.0) > 0` holds by `need_pos`'s `ensures` where
    `@Int.0 >= 1`: the fact is learned at the call's own point, between
    its last argument and its body, which its own row reads."""
    verified = _verify(_JOINED)
    assert _row(verified, fn, "call_pre", line, column)[0] == "verified"


# =====================================================================
# The mechanism's own state
# =====================================================================


def _stamped_context() -> SmtContext:
    """A context with a two-node order whose second node is under
    translation, so a fact learned now is stamped with that node's exit."""
    smt = SmtContext()
    first, second = ast.IntLit(1), ast.IntLit(2)
    smt.set_point_order({id(first): (1, 2), id(second): (3, 4)})
    smt._node_stack.append(id(second))
    smt._keep_alive = (first, second)  # type: ignore[attr-defined]
    return smt


def test_a_held_stamp_is_not_read_by_a_fact_that_reuses_its_id() -> None:
    """Z3 hands a freed term's id to the next term it makes, so a stamp
    keyed by the id alone would be read by an unrelated fact made after the
    stamped one is freed: here, a fact stamped at point 4 and then dropped
    (`_hold_published` drops a held fact when it rewrites it) would read as
    learned at point 4.  The record holds the fact, so its id is not
    freed while the record stands."""
    smt = _stamped_context()
    stamped = z3.Int("held_x") + 41 > 0
    smt.stamp_held(stamped)
    freed = stamped.get_id()
    del stamped
    gc.collect()
    made = [z3.Int(f"later_{i}") * 3 < 7 for i in range(200)]
    reused = [f for f in made if f.get_id() == freed]
    assert all(smt._stamp_of_held(f) is None for f in reused + made)


def test_a_fact_held_at_two_points_keeps_the_later_stamp() -> None:
    smt = _stamped_context()
    fact = z3.Int("y") > 0
    smt.stamp_held(fact)
    smt._node_stack[-1] = list(smt._point_order or {})[0]
    smt.stamp_held(fact)
    assert smt._stamp_of_held(fact) == 4


def test_a_fact_held_at_an_earlier_point_then_a_later_keeps_the_later() -> None:
    smt = _stamped_context()
    smt._node_stack[-1] = list(smt._point_order or {})[0]
    fact = z3.Int("y2") > 0
    smt.stamp_held(fact)
    assert smt._stamp_of_held(fact) == 2
    smt._node_stack[-1] = list(smt._point_order or {})[1]
    smt.stamp_held(fact)
    assert smt._stamp_of_held(fact) == 4


def test_a_fact_held_at_a_point_and_then_at_none_keeps_its_point() -> None:
    """A fact held at a point and again outside any point is not read as
    holding everywhere: the record keeps the point it is known from."""
    smt = _stamped_context()
    fact = z3.Int("y3") > 0
    smt.stamp_held(fact)
    smt._node_stack.clear()
    smt.stamp_held(fact)
    assert smt._stamp_of_held(fact) == 4


def test_a_narrowed_fact_is_held_at_its_point_and_keeps_it_when_scoped(
) -> None:
    """`assume_narrowed` stamps what it holds, and `_hold_published`'s
    scoped rewrite of it carries the stamp: an unstamped rewrite would be
    read by every query, the rows before the narrowing among them."""
    smt = _stamped_context()
    fact = z3.Int("n") >= 0
    smt.assume_narrowed([fact], {1})
    assert smt._stamp_of_held(fact) == 4
    smt._hold_published(0, len(smt._tainted_facts),
                        lambda f: z3.Implies(z3.Bool("arm"), f))
    scoped = smt._narrowed_facts[0][0]
    assert not scoped.eq(fact)
    assert smt._stamp_of_held(scoped) == 4


def test_reset_clears_every_piece_of_per_point_state() -> None:
    smt = _stamped_context()
    smt.assume(z3.Int("z") > 0)
    smt.stamp_held(z3.Int("w") > 0)
    smt._row_limit = (4, True)
    smt._stamp_override = 3
    assert smt._trackers and smt._fact_stamps
    smt.reset()
    assert smt._point_order is None
    assert smt._node_stack == []
    assert smt._trackers == {}
    assert smt._fact_stamps == {}
    assert smt._row_limit is None
    assert smt._stamp_override is None


def test_a_query_outside_any_point_reads_every_fact() -> None:
    """The premise screen and a contract's rows read the body whole: with
    no row point set, every tracker is enabled."""
    smt = _stamped_context()
    smt.assume(z3.Int("v") == 5)
    smt._node_stack.clear()
    assert smt._enabled_trackers() == smt.all_trackers() != []
    assert smt.check_valid(z3.Int("v") == 5, []).status == "verified"
    smt._row_limit = (4, False)
    assert smt.check_valid(z3.Int("v") == 5, []).status != "verified"
    assert [str(a) for a in smt.base_assertions()] == ["v == 5"]


# =====================================================================
# A recursive call's measure is compared before the call is made, so a
# fact learned after the call does not prove it decreases.
# =====================================================================

_DECREASES = """\
private fn h(@Int -> @Nat)
  requires(true)
  ensures(nat_to_int(@Nat.result) == @Int.0 - 1)
  effects(pure)
{
  let @Nat = @Int.0 - 1;
  @Nat.0
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  decreases(@Int.0)
  effects(pure)
{
  f(@Int.0 - 1) + nat_to_int(h(@Int.0))
}
"""


def test_repro_a_measure_is_not_proved_by_a_fact_after_the_call() -> None:
    """`h`'s `Nat` result states `@Int.0 >= 1` of every run that returns
    from `h`, which is called after the recursive call: the measure
    `@Int.0 - 1` is negative at the call `f(0)` makes, before `h` runs."""
    verified = _verify(_DECREASES)
    rows = [o.status for o in verified.obligations
            if o.fn_name == "f" and o.kind == "decreases"]
    assert rows and rows != ["verified"]
    overflow = _row(verified, "f", "int_overflow", 16, 5)
    assert overflow[0] != "verified"
    assert "failed to decrease" in _trap(_DECREASES, "f", 3)


# =====================================================================
# The order the facts are stamped in is the order the compiled code
# evaluates in (spec §4.1, §11.3.3): each construct whose parts are
# evaluated in written order, one test each, by the output the parts
# print as they run.
# =====================================================================

_SAY = """\
private fn say(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0)
  effects(<IO>)
{
  IO.print("\\(@Int.0)");
  @Int.0
}

private fn two(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.1 - @Int.0
}

private data Pair {
  P(Int, Int)
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @{kind} = {expr};
  IO.print("\\n")
}
"""


@pytest.mark.parametrize(("kind", "expr"), [
    # Section 11.3.3: a binary operator's left operand, then its right.
    ("Int", "say(1) - say(2) - say(3)"),
    # Section 4.11: a call's arguments, left to right.
    ("Int", "two(say(1), two(say(2), say(3)))"),
    # Section 4.11.1: a constructor's arguments, left to right.
    ("Pair", "P(say(1), say(2) + say(3))"),
    # Section 4.12.1: an array literal's elements, first to last.
    ("Array<Int>", "[say(1), say(2), say(3)]"),
    # Section 4.13.1: an interpolated string's parts, first to last.
    ("String", '"\\(say(1)) \\(say(2)) \\(say(3))"'),
], ids=["binary_operands", "call_arguments", "constructor_arguments",
        "array_elements", "interpolation_parts"])
def test_the_parts_of_an_expression_run_in_written_order(
        kind: str, expr: str) -> None:
    source = _SAY.replace("{kind}", kind).replace("{expr}", expr)
    ran = pipeline.run(source, "main", [], file=FILE)
    assert ran.trap is None, ran.trap
    assert ran.stdout == "123\n"


# =====================================================================
# A row below a binder's head is a binding's row: it reads the facts up
# to the value it binds, not a call the arm makes after it.
# =====================================================================

_LT10 = """\
private fn lt10(@Int -> @Nat)
  requires(true)
  ensures(nat_to_int(@Nat.result) == 9 - @Int.0)
  effects(pure)
{
  let @Nat = 9 - @Int.0;
  @Nat.0
}

type Small = { @Int | @Int.0 < 10 };

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Tuple<Int, Int> = Tuple(@Int.0, 0);
  match @Tuple<Int, Int>.0 {
    @Tuple<Small, Int> -> nat_to_int(lt10(@Int.0))
  }
}
"""


def test_repro_a_binder_below_its_head_is_not_proved_by_a_later_call(
) -> None:
    """The arm binds `@Tuple<Small, Int>` off a `Tuple<Int, Int>`, so its
    first component must be below 10; `lt10`'s `Nat` result says so of
    `@Int.0`, but `lt10` runs after the binder.  At 50 no check reads the
    component, the binder holds `Tuple(50, 0)` as a `Tuple<Small, Int>`,
    and the run stops in `lt10`, after it."""
    verified = _verify(_LT10)
    status, code = _row(verified, "go", "refine_bind", 19, 5)
    assert status != "verified"
    assert code == "E505"
    ran = pipeline.run(_LT10, "go", [50], file=FILE)
    assert ran.trap is not None
    assert ran.trap.frames[0].func == "lt10"


# =====================================================================
# A projected binder, a destructured component or a constructor
# sub-pattern binder, is a binding's row too: a call made after it does
# not prove it.  `nn`'s `Nat` result says its argument is non-negative and
# `lt10`'s says it is below 10, but both run after the binder, whose own
# check stops the run first.  Each row is `verified` at 75b5864a.
# =====================================================================

_PROJECTED_HEAD = _LT10.split("public fn go")[0].replace(
    "private fn lt10", """\
private fn nn(@Int -> @Nat)
  requires(true)
  ensures(nat_to_int(@Nat.result) == @Int.0)
  effects(pure)
{
  let @Nat = @Int.0;
  @Nat.0
}

private fn lt10""")

_GO = ("public fn go(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
       "  effects(pure)\n{\n")

_DESTRUCTURE = "  let @Tuple<Int, Int> = Tuple(@Int.0, 0);\n"
_OPTION_MATCH = "  let @Option<Int> = Some(@Int.0);\n  match @Option<Int>.0 {\n"

_PROJECTED = {
    # name: (body, row kind, line, column, site, violating input)
    "destructure_nat": (
        _DESTRUCTURE + "  let Tuple<@Nat, @Int> = @Tuple<Int, Int>.0;\n"
        "  nat_to_int(nn(@Int.1)) + nat_to_int(@Nat.0)\n}\n",
        "nat_bind", 27, 14, "tuple destructure", -5),
    "destructure_refined": (
        _DESTRUCTURE + "  let Tuple<@Small, @Int> = @Tuple<Int, Int>.0;\n"
        "  nat_to_int(lt10(@Int.1)) + @Small.0\n}\n",
        "refine_bind", 27, 14, "tuple destructure", 50),
    "subpattern_nat": (
        _OPTION_MATCH + "    Some(@Nat) -> nat_to_int(nn(@Int.0)) + nat_to_int(@Nat.0),\n"
        "    None -> 0\n  }\n}\n",
        "nat_bind", 28, 10, "ADT sub-pattern bind", -5),
    "subpattern_refined": (
        _OPTION_MATCH + "    Some(@Small) -> nat_to_int(lt10(@Int.0)) + @Small.0,\n"
        "    None -> 0\n  }\n}\n",
        "refine_bind", 28, 10, "ADT sub-pattern bind", 50),
}


def _assert_projected_row(name: str) -> None:
    body, kind, line, column, site, arg = _PROJECTED[name]
    source = _PROJECTED_HEAD + _GO + body
    verified = _verify(source)
    status, _code = _row(verified, "go", kind, line, column)
    assert status != "verified", name
    assert any(site in d.description
               and (d.location.line, d.location.column) == (line, column)
               for d in verified.errors), [
        d.format() for d in verified.errors]
    ran = pipeline.run(source, "go", [arg], file=FILE)
    assert ran.trap is not None, name
    assert ran.trap.frames[0].func == "go", ran.trap.frames


def test_repro_a_destructured_nat_is_not_proved_by_a_later_call() -> None:
    _assert_projected_row("destructure_nat")


def test_repro_a_destructured_refinement_is_not_proved_by_a_later_call(
) -> None:
    _assert_projected_row("destructure_refined")


def test_repro_a_subpattern_nat_is_not_proved_by_a_later_call() -> None:
    _assert_projected_row("subpattern_nat")


def test_repro_a_subpattern_refinement_is_not_proved_by_a_later_call(
) -> None:
    _assert_projected_row("subpattern_refined")


# =====================================================================
# Two queries made inside a contract read the facts its own expansion
# learned: a call in a callee's postcondition, after the call, and a later
# operand of a recursive call's measure.
# =====================================================================

_NESTED_ENSURES = """\
private fn k(@Int -> @Int)
  requires(true)
  ensures(@Int.result == 1)
  effects(pure)
{
  1
}

private fn h(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(@Int.result == @Int.0)
  effects(pure)
{
  @Int.0
}

private fn f(@Int -> @Int)
  requires(true)
  ensures(@Int.result == h(k(@Int.0)))
  effects(pure)
{
  h(k(@Int.0))
}

public fn caller(@Int -> @Int)
  requires(true)
  ensures(@Int.result == 1)
  effects(pure)
{
  f(0)
}
"""


def test_a_call_in_a_callees_ensures_reads_what_its_argument_learned(
) -> None:
    """At `f(0)`, `f`'s postcondition is assumed after the call, and
    `h`'s precondition in it is checked over `k(0)`, whose `ensures` the
    same expansion learned: `caller`'s postcondition is proved from it."""
    verified = _verify(_NESTED_ENSURES)
    assert _row(verified, "caller", "ensures", 27, 3)[0] == "verified"
    assert verified.ok


_MEASURE = """\
private fn gp(@Int -> @Nat)
  requires(true)
  ensures(nat_to_int(@Nat.result) == @Int.0 - 1)
  effects(pure)
{
  let @Nat = @Int.0 - 1;
  @Nat.0
}

public fn tail2(@Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0 + 0 * nat_to_int(gp(@Nat.0)) + 0 * (100 / @Nat.0))
  effects(pure)
{
  if @Nat.0 == 0 then { 0 } else { tail2(@Nat.0 - 1) }
}
"""


def test_a_measure_operand_reads_what_an_earlier_operand_learned() -> None:
    """At the tail call the measure's `gp(@Nat.0)` runs before its
    division, and `gp`'s `Nat` result says its argument is at least 1, so
    the divisor is not zero where the division runs."""
    verified = _verify(_MEASURE)
    assert _row(verified, "tail2", "div_zero", 13, 56)[0] == "verified"
