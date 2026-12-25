"""Regression tests for #928 — ``==`` / ``!=`` / ``eq`` on a non-``Eq``-derivable
type is a *silent wrong result*, the severest failure class (the equality
sibling of #921).

Before the fix, the checker accepted ``a == b`` (and the ``eq`` ability op)
whenever the two operands shared a type — it never asked whether that type was
actually ``Eq``.  A non-``Eq`` ``==`` then reached codegen where, unlike the
direct-ADT path (which routes through ``_translate_adt_eq`` and raises a clean
E613), it fell to a raw ``i32`` / pointer comparison that never consulted the
structural-``Eq`` derivability dispatch:

* **Function-typed ``==``** — two structurally-identical closures compared
  ``false`` by pointer identity.  check-green, compile-green, wrong at runtime.
* **``State<Rec>`` / composite ``==``** where ``Rec`` has a ``Map`` field —
  ``old(State<Rec>) == new(State<Rec>)`` in a postcondition lowered the
  composite at raw ``i32``: silent pointer identity, zero diagnostics.

Root fix (spec-faithful): ``==`` / ``!=`` / ``eq`` is the surface spelling of
the ``Eq`` ability (§9.8.1), which derives **structurally** (§9.8.2, #773) for
the ``Eq`` primitives, simple enums, and ADTs whose fields are (recursively)
all ``Eq`` — but NOT for function types, ``Array`` / ``Map`` / ``Set`` /
``Tuple``, or a composite carrying such a field.  The checker now rejects a
non-derivable operand at *check* time with **E243**, mirroring #921's E242 for
``Ord``.  The verdict is ``vera.abilities.satisfies``, the one statement of
which types have the ability; code generation decides nothing about it, and
``test_code_generation_compares_exactly_the_types_with_eq`` holds the two to
the same set of types (#732): with the checker's gate off, it compiles ``==``
on a type the judgement accepts and stops at an internal error on any other.

Written test-first: each RED case is green (compiles, wrong run value) on the
pre-fix compiler and now rejects with E243; each POSITIVE control still
type-checks, compiles, and RUNS to the correct structural-equality result.
"""

from __future__ import annotations

import pytest

from vera.abilities import satisfies
from vera.checker.core import TypeChecker
from vera.checker.expressions import ExpressionsMixin
from tests.checker_helpers import _error_codes as _errors
from tests.codegen_helpers import _run
from tests import pipeline


# ---------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------


# =====================================================================
# 1. The checker rejects `==` / `!=` / `eq` on a non-Eq type (E243)
# =====================================================================

class TestEqNonDerivableRejected928:
    def test_function_typed_eq_binop_rejected(self) -> None:
        # RED on base: this check-passes and compiles; two structurally-equal
        # closures then compare `false` by POINTER identity — a silent wrong
        # result.  Now rejected at check with E243.
        src = """
type IntToInt = fn(Int -> Int) effects(pure);

public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 + 1 };
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 + 1 };
  @IntToInt.0 == @IntToInt.1
}
"""
        assert "E243" in _errors(src)

    def test_function_typed_neq_binop_rejected(self) -> None:
        # `!=` shares the Eq gate — the same silent pointer compare, negated.
        src = """
type IntToInt = fn(Int -> Int) effects(pure);

public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 + 1 };
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 + 1 };
  @IntToInt.0 != @IntToInt.1
}
"""
        assert "E243" in _errors(src)

    def test_function_typed_eq_ability_op_rejected(self) -> None:
        # The `eq(...)` ability-op surface reaches the same silent lowering; it
        # must reject identically to the `==` binop (single shared predicate).
        src = """
type IntToInt = fn(Int -> Int) effects(pure);

public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 + 1 };
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 + 1 };
  eq(@IntToInt.0, @IntToInt.1)
}
"""
        assert "E243" in _errors(src)

    def test_state_over_map_composite_eq_rejected(self) -> None:
        # RED on base: `Rec` has a Map field (non-Eq).  The State postcondition
        # `new(State<Rec>) == old(State<Rec>)` lowered the composite `==` at
        # raw i32 — silent pointer identity, zero diagnostics.  Now E243.
        src = """
private data Rec { MkRec(Map<String, Int>) }

public fn keep(@Unit -> @Unit)
  requires(true)
  ensures(new(State<Rec>) == old(State<Rec>))
  effects(<State<Rec>>)
{
  let @Rec = get(());
  put(@Rec.0);
  ()
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}
"""
        assert "E243" in _errors(src)

    def test_direct_map_composite_eq_rejected_at_check(self) -> None:
        # The direct-ADT form was already caught LATE (an E613 at codegen via
        # `_translate_adt_eq`).  The check-time gate upgrades it to the earliest
        # stage — E243 before codegen runs at all.
        src = """
private data Rec { MkRec(Map<String, Int>) }

public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Rec = MkRec(map_new());
  let @Rec = MkRec(map_new());
  @Rec.0 == @Rec.1
}
"""
        assert "E243" in _errors(src)

    def test_array_field_composite_eq_rejected(self) -> None:
        # An Array-field composite is non-Eq by the same rule as Map.
        src = """
private data Buf { MkBuf(Array<Int>) }

public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Buf = MkBuf(array_new());
  let @Buf = MkBuf(array_new());
  @Buf.0 == @Buf.1
}
"""
        assert "E243" in _errors(src)


# =====================================================================
# 2. POSITIVE controls — Eq-derivable `==` still checks, compiles, RUNS
#    to the correct structural-equality result (no over-rejection).
# =====================================================================

# Every helper returns 1 for its EXPECTED structural-equality verdict, so a
# regression that pointer-compares (or over-rejects) shifts the total off 10.
# String operands are built with `string_concat` so the "equal" case exercises
# CONTENT comparison on fresh, distinct-pointer heap strings — a pointer-identity
# lowering would return the WRONG answer here (mutation-validated).
_POSITIVE_CONTROLS = """
private data Box { MkBox(Int) }
private data List<T> { Nil, Cons(T, List<T>) }

public fn c_int(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if 3 == 3 then { 1 } else { 0 } }

public fn c_str(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if string_concat("a", "b") == string_concat("a", "b") then { 1 } else { 0 } }

public fn c_bool(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if (true == true) then { 1 } else { 0 } }

public fn c_box(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if MkBox(5) == MkBox(5) then { 1 } else { 0 } }

public fn c_box_ne(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if MkBox(5) == MkBox(6) then { 0 } else { 1 } }

public fn c_list(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if Cons(1, Nil) == Cons(1, Nil) then { 1 } else { 0 } }

public fn c_opt(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if Some(7) == Some(7) then { 1 } else { 0 } }

public fn c_res(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{
  let @Result<Int, String> = Ok(7);
  let @Result<Int, String> = Ok(7);
  if @Result<Int, String>.0 == @Result<Int, String>.1 then { 1 } else { 0 }
}

public fn c_nested(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if Cons(Cons(1, Nil), Nil) == Cons(Cons(1, Nil), Nil) then { 1 } else { 0 } }

public fn c_nested_ne(@Unit -> @Int)
  requires(true) ensures(@Int.result == 1) effects(pure)
{ if Cons(Cons(1, Nil), Nil) == Cons(Cons(2, Nil), Nil) then { 0 } else { 1 } }

public fn main(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == 10)
  effects(pure)
{
  c_int(()) + c_str(()) + c_bool(()) + c_box(()) + c_box_ne(()) + c_list(())
    + c_opt(()) + c_res(()) + c_nested(()) + c_nested_ne(())
}
"""


class TestEqDerivablePositiveControls928:
    def test_positive_controls_type_check(self) -> None:
        # No over-rejection: none of the Eq-derivable `==` sites emits E243.
        assert "E243" not in _errors(_POSITIVE_CONTROLS)

    def test_positive_controls_run_correctly(self) -> None:
        # And they compile + RUN to the correct structural-equality total —
        # 10 (each of ten checks returns its expected verdict = 1).  A
        # pointer-identity regression on the fresh-heap String or the two
        # distinct-allocation ADT cases would shift this off 10.
        assert _run(_POSITIVE_CONTROLS) == 10


# =====================================================================
# 3. CROSS-COMPONENT DIFFERENTIAL (#732 soundness core)
#
# Code generation must have a comparison for EXACTLY the types the checker's
# judgement accepts.  A type it accepts that code generation cannot compare is
# a dropped function; one it refuses that code generation would lower is the
# silent pointer compare #928 closes, waiting for a gap in the check.
# =====================================================================

_DIFF_DECLS = """
private data Box { MkBox(Int) }
private data Color { Red, Green, Blue }
private data List<T> { Nil, Cons(T, List<T>) }
private data WithMap { MkWM(Map<String, Int>) }
private data WithArr { MkWA(Array<Int>) }
private data Rec { MkR(Box, List<Int>) }
"""

#: Every type of the corpus, and whether it satisfies `Eq` (spec §9.8.1).
_DIFF_CORPUS: dict[str, bool] = {
    "Int": True, "Nat": True, "Bool": True, "Float64": True,
    "String": True, "Byte": True, "Unit": True,
    "Box": True, "Color": True, "List<Int>": True, "List<List<Int>>": True,
    "Option<Int>": True, "Result<Int, String>": True, "Rec": True,
    "Array<Int>": False, "Map<String, Int>": False, "Set<Int>": False,
    "Tuple<Int, Int>": False, "Decimal": False, "WithMap": False,
    "WithArr": False, "Json": False, "Option<Decimal>": False,
}


def _comparing(type_str: str) -> str:
    # A `Unit` parameter has no slot to read (E182).
    left, right = (("()", "()") if type_str == "Unit"
                   else (f"@{type_str}.0", f"@{type_str}.1"))
    return _DIFF_DECLS + f"""
public fn same(@{type_str}, @{type_str} -> @Bool)
  requires(true) ensures(true) effects(pure)
{{ {left} == {right} }}
"""


@pytest.mark.parametrize("type_str", _DIFF_CORPUS)
def test_code_generation_compares_exactly_the_types_with_eq(
    type_str: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    source, expected = _comparing(type_str), _DIFF_CORPUS[type_str]
    checker = TypeChecker(source=source)
    checker.check_program(pipeline.parse(source).program)
    operand, _ = checker.env.functions["same"].param_types
    assert satisfies("Eq", operand, checker.env) is expected
    assert _errors(source) == ([] if expected else ["E243"])

    monkeypatch.setattr(
        ExpressionsMixin, "_check_eq_ability", lambda *_args: None)
    codes = [d.error_code for d in pipeline.compile(source).result.diagnostics]
    assert codes == ([] if expected else ["E699"])
