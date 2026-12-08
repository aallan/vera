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
or before the call) are pinned in `tests/test_type_invariant_1814.py`
(`test_repro_1963_*`) and in the class instrument, `tests/test_call_result_facts_matrix_1963.py`.
"""

from __future__ import annotations

from typing import Any

import pytest
import z3

from tests import pipeline
from tests.test_callee_contract_scope_1220_1225_1226 import _resolved
from vera import ast
from vera.smt import SmtContext
from vera.types import INT
from vera.verifier import ContractVerifier

INT_MAX = 2**63 - 1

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


# =====================================================================
# How the facts are taken.  What a return type states of a result through
# the verifier's own walk is a range or a refinement no query can find
# false, so each guard on the way it is taken is pinned with the walk
# patched to state one fact more of the result of `never`, a callee named
# for the purpose: a bound on the caller's `@Int` parameter (satisfiable,
# so the premise screen of §6.8.2 does not set it aside), or an equality
# with a stand-in.
# =====================================================================


def _bounds_the_int_parameter(smt: SmtContext, _term: z3.ExprRef) -> Any:
    (param,) = [v for v, t in smt.standing_parameters if t == INT]
    return param <= 5

def _state_of_never(monkeypatch: pytest.MonkeyPatch, extra: Any) -> None:
    """Make the walk state `extra(smt)` of every result of `never` too."""
    original = ContractVerifier._type_invariant

    def patched(self: ContractVerifier, smt: SmtContext, ty: Any,
                term: z3.ExprRef, **kw: Any) -> list[z3.ExprRef]:
        facts = original(self, smt, ty, term, **kw)
        if str(term).startswith(("_call_never", "_call_mod$rlib$never")):
            facts = [*facts, extra(smt, term)]
        return facts

    monkeypatch.setattr(ContractVerifier, "_type_invariant", patched)


_NEVER_INT = """\
private fn never(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}

public fn top(@Bool, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { never(1) } else { @Int.0 + 1 }
}
"""


def test_a_result_fact_holds_only_on_the_path_of_its_call(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Requirement 2: the facts are held under the call's path (and its
    binding, `_guard_fact`).  Stated bare, the bound would prove the `+ 1`
    of the branch that does not call `never`, and the run with that branch
    taken traps there."""
    _state_of_never(monkeypatch, _bounds_the_int_parameter)
    assert _status(_NEVER_INT, "top", "int_overflow", "@Int.0 + 1") != (
        "verified")
    ran = pipeline.run(_NEVER_INT, "top", [False, INT_MAX], file=FILE)
    assert ran.trap is not None and "overflow" in str(ran.trap).lower()
    assert ran.trap.frames[0].func == "top"


_NEVER_UNSORTED = """\
type IntToInt = fn(Int -> Int) effects(pure);

private data H { MkH(IntToInt) }

private fn never(@Int -> @H)
  requires(true)
  ensures(true)
  effects(pure)
{
  MkH(fn(@Int -> @Int) effects(pure) { @Int.0 })
}

public fn top(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @H = never(1);
  @Int.0 + 1
}
"""


def test_a_result_declared_at_another_sort_states_nothing(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Requirement 3: a result whose return type has no sort is declared an
    integer (the `declare_int` fallback), which is no value of that type,
    so nothing the type states is stated of it: the bound stated with it
    would prove the `+ 1` after the call, which traps at `INT_MAX`."""
    _state_of_never(monkeypatch, _bounds_the_int_parameter)
    assert _status(_NEVER_UNSORTED, "top", "int_overflow", "@Int.0 + 1") != (
        "verified")
    ran = pipeline.run(_NEVER_UNSORTED, "top", [INT_MAX], file=FILE)
    assert ran.trap is not None and "overflow" in str(ran.trap).lower()
    assert ran.trap.frames[0].func == "top"


_NEVER_FIVE = """\
private fn never(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  5
}

public fn top(@Int -> @Int)
  requires(true)
  ensures(@Int.result == 5)
  effects(pure)
{
  never(1)
}
"""


def test_a_result_whose_stated_fact_rests_on_a_stand_in_is_tainted(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Requirement 1, the taint: a fact that mentions a stand-in leaves the
    result a value no refutation may rest on (#1696, R4), so `top`'s
    postcondition, refuted only through the stand-in, is checked at run
    time rather than reported violated; the run returns 5."""
    def over_a_stand_in(smt: SmtContext, term: z3.ExprRef) -> z3.ExprRef:
        stand_in = smt.fresh_stand_in(INT, "pin")
        assert stand_in is not None
        return term == stand_in

    _state_of_never(monkeypatch, over_a_stand_in)
    assert _status(_NEVER_FIVE, "top", "ensures", "@Int.result == 5") == (
        "tier3")
    assert pipeline.run(_NEVER_FIVE, "top", [1], file=FILE).value == 5


_SCOPE_LIB = """\
module rlib;

type Num = Int;

private fn lim(@Int -> @Int)
  requires(true)
  ensures(@Int.result == 0)
  effects(pure)
{
  0
}

public fn never(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}
"""

_SCOPE_MAIN = """\
import rlib(never);

type Num = Bool;

private fn lim(@Int -> @Int)
  requires(true)
  ensures(@Int.result == 1)
  effects(pure)
{
  1
}

public fn top(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  never(1) + lim(2)
}
"""


def _ensured_value(info: Any) -> int:
    (ensures,) = [c for c in info.contracts if isinstance(c, ast.Ensures)]
    return int(ensures.expr.right.value)


def test_a_result_fact_is_read_in_the_callees_module(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Requirement 1, the scope: what the return type states is read in the
    module that declared the callee (#1208), as its `ensures` is, so a
    predicate in it names that module's aliases and calls its functions:
    `Num` is `rlib`'s, an `Int`, not the importer's, a `Bool`."""
    seen: list[int] = []

    def records_the_scope(smt: SmtContext, _term: z3.ExprRef) -> Any:
        # An alias is keyed by its module's spelling of it (`mod$rlib$Num`).
        seen.extend(getattr(te, "name", None)
                    for key, te in smt._alias_env.aliases.items()
                    if key.rsplit("$", 1)[-1] == "Num")
        return z3.BoolVal(True)

    _state_of_never(monkeypatch, records_the_scope)
    lib = _resolved(("rlib",), _SCOPE_LIB)
    verified = pipeline.verify(_SCOPE_MAIN, file=FILE, modules=[lib])
    assert verified.ran, [d.format() for d in verified.checked.errors]
    assert seen and set(seen) == {"Int"}, seen


# --- The differential: a false postcondition over a call result ----------
#
# The facts a call result carries are what its return type states, and no
# more: a postcondition that claims more is not proved, and the run at the
# input that refutes it stops at the postcondition's own check.  Each type
# has its true bound (proved, and no boundary input stops the run) and
# three false ones, off by one, of the wrong sign and past the wrong
# bound, each with the input the run refutes it at.

INT_MIN = -(2**63)

#: Return type -> (`r`'s and `top`'s `requires`, the value expression over
#: a binding of the result, the true `ensures`, the false ones with the
#: input that refutes each, the inputs a true bound is run at).
_DIFF_TYPES: dict[str, tuple[str, str, str, dict[str, tuple[str, int]],
                             tuple[int, ...]]] = {
    "Int": ("true", "@Int.0",
            f"@Int.result <= {INT_MAX} && @Int.result >= -{-INT_MIN}",
            {"off_by_one": (f"@Int.result <= {INT_MAX - 1}", INT_MAX),
             "wrong_sign": ("@Int.result >= 0", -1),
             "wrong_bound": (f"@Int.result >= -{-INT_MIN - 1}", INT_MIN)},
            (INT_MIN, -1, 0, INT_MAX)),
    "Nat": ("@Int.0 >= 0", "nat_to_int(@Nat.0)", "@Int.result >= 0",
            {"off_by_one": ("@Int.result >= 1", 0),
             "wrong_sign": ("@Int.result <= 0", 1),
             "wrong_bound": (f"@Int.result <= {INT_MAX - 1}", INT_MAX)},
            (0, 1, INT_MAX)),
    "Le7": ("@Int.0 <= 7", "@Le7.0", "@Int.result <= 7",
            {"off_by_one": ("@Int.result <= 6", 7),
             "wrong_sign": ("@Int.result >= 0", -1),
             "wrong_bound": (f"@Int.result >= -{-INT_MIN - 1}", INT_MIN)},
            (INT_MIN, -1, 0, 7)),
}

_DIFF_SHAPES = ("in_place", "let")


def _diff_program(ret: str, shape: str, ensures: str) -> str:
    pre, value, _true, _false, _inputs = _DIFF_TYPES[ret]
    call = "r(@Int.0)"
    if shape == "in_place":
        body = value.replace(f"@{ret}.0", call)
    else:
        body = f"let @{ret} = {call};\n  {value}"
    return (
        "type Le7 = { @Int | @Int.0 <= 7 };\n\n"
        f"private fn r(@Int -> @{ret})\n  requires({pre})\n"
        "  ensures(true)\n  effects(pure)\n{\n  @Int.0\n}\n\n"
        f"public fn top(@Int -> @Int)\n  requires({pre})\n"
        f"  ensures({ensures})\n  effects(pure)\n{{\n  {body}\n}}\n")


def _ensures_status(source: str) -> str:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    found = [o.status for o in verified.obligations
             if (o.fn_name, o.kind) == ("top", "ensures")]
    assert len(found) == 1, found
    return found[0]


@pytest.mark.parametrize("shape", _DIFF_SHAPES)
@pytest.mark.parametrize("ret", sorted(_DIFF_TYPES))
def test_a_call_results_true_bound_is_proved_and_holds(
        ret: str, shape: str) -> None:
    """The bound the return type states is proved, and every boundary input
    runs to completion."""
    source = _diff_program(ret, shape, _DIFF_TYPES[ret][2])
    assert _ensures_status(source) == "verified"
    for value in _DIFF_TYPES[ret][4]:
        ran = pipeline.run(source, "top", [value], file=FILE)
        assert ran.ok, (value, ran.trap)


@pytest.mark.parametrize("falsity", ("off_by_one", "wrong_sign",
                                     "wrong_bound"))
@pytest.mark.parametrize("shape", _DIFF_SHAPES)
@pytest.mark.parametrize("ret", sorted(_DIFF_TYPES))
def test_a_false_postcondition_over_a_call_result_is_not_proved(
        ret: str, shape: str, falsity: str) -> None:
    """A postcondition past what the return type states is refuted, and the
    run at the refuting input stops at the postcondition's check."""
    ensures, witness = _DIFF_TYPES[ret][3][falsity]
    source = _diff_program(ret, shape, ensures)
    assert _ensures_status(source) == "violated"
    ran = pipeline.run(source, "top", [witness], file=FILE)
    assert ran.trap is not None, (witness, ran.value)
    assert "Postcondition violation in top" in str(ran.trap), ran.trap
