"""Regression tests for #922 — a construct code generation does not lower, in a
CONTRACT-PREDICATE position, is a clean E602 and never an uncaught Python
traceback at compile.

The body, lifted-closure and postcondition sites turned ``CodegenSkip`` into a
diagnostic and dropped the function; ``requires``, a refinement's parameter
guard and (for ``CodegenSkip``) ``ensures`` did not, so a `check`-green program
crashed `vera compile` / `run` / `test`.  Every contract-predicate
``translate_expr`` call site is guarded the same way.

A ``==`` on a type with no ``Eq`` was the other such construct.  Which types
have an ability is the check's question (E243, E244), so a program with one in
a contract does not reach code generation, and the tests here pin that.

The regression tests pin that VALID contracts (primitive ``==``, derivable-ADT
``==``, refinements over primitives) still compile and run unchanged.
"""

from __future__ import annotations


from tests import pipeline
from tests.codegen_helpers import _compile, _run


# ---------------------------------------------------------------------
# Helpers (mirror tests/test_composite_postcondition_eq_912.py)
# ---------------------------------------------------------------------


def _diag_codes(source: str) -> list[str]:
    """ALL diagnostic codes (error + warning) from a compile.

    The ``hash`` / ``show`` ``CodegenSkip`` path degrades to an E602 *warning*
    (matching the function-body convention), so a warning-inclusive accessor is
    needed to assert it — ``_error_codes`` would miss it.
    """
    result = _compile(source)
    return [d.error_code for d in result.diagnostics]


def _refused_e243(source: str) -> None:
    """A `Tuple` `==` in a contract is refused at check (E243, `Tuple` is not
    Eq-derivable, #1654), so code generation never translates it."""
    compiled = pipeline.compile(source)
    codes = {d.error_code for d in compiled.checked.errors}
    assert codes == {"E243"}, [
        (d.error_code, d.description[:70]) for d in compiled.checked.errors]
    assert compiled.generator is None


# Program bodies -------------------------------------------------------

# The type of ``None`` is fixed by nothing, so ``hash(None)`` names no
# generated operation: a question about the operand and not about the ability,
# which the check accepts and code generation skips (``CodegenSkip``).
_HASH_SKIP = """
private fn h(@Int -> @Int)
  requires({requires})
  ensures({ensures})
  effects(pure)
{{
  0
}}
public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  h(1)
}}
"""


# =====================================================================
# RED: each `_compile` here crashed with an uncaught traceback on the pre-fix
# compiler; after the fix it returns a CompileResult with a clean E602.
# =====================================================================

class TestContractPredicateDegradation922:
    def test_precondition_tuple_eq_is_refused_at_check(self) -> None:
        # Site 1 — `requires`: a `Tuple<Int, Int> == Tuple<Int, Int>` in a
        # precondition.  `Tuple` has no `Eq` (spec §9.8.1).
        src = (
            "private fn f(@Int -> @Int) "
            "requires(Tuple(@Int.0, @Int.0) == Tuple(@Int.0, @Int.0)) "
            "ensures(true) effects(pure) { @Int.0 }\n"
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { 0 }\n"
        )
        _refused_e243(src)

    def test_refinement_guard_tuple_eq_is_refused_at_check(self) -> None:
        # Site 2 — refinement-type param guard: a `Tuple == Tuple` inside a
        # `{ @Int | P }` refinement predicate.
        src = (
            "type Weird = { @Int | Tuple(@Int.0, @Int.0) == Tuple(@Int.0, @Int.0) };\n"
            "private fn g(@Weird -> @Int) "
            "requires(true) ensures(true) effects(pure) { @Weird.0 }\n"
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { 0 }\n"
        )
        _refused_e243(src)

    def test_postcondition_hash_unsupported_is_clean_e602(self) -> None:
        # Site 3 — `ensures`.
        src = _HASH_SKIP.format(requires="true", ensures="hash(None) == 0")
        codes = _diag_codes(src)
        assert "E602" in codes, f"expected E602 (no traceback), got {codes}"

    def test_precondition_hash_unsupported_is_clean_e602(self) -> None:
        # Site 1 — `requires`.
        src = _HASH_SKIP.format(requires="hash(None) == 0", ensures="true")
        codes = _diag_codes(src)
        assert "E602" in codes, f"expected E602 (no traceback), got {codes}"


# =====================================================================
# REGRESSION: VALID contracts must compile and run unchanged.  A too-broad
# catch that swallowed a real translate_expr result would break these.
# =====================================================================

class TestValidContractsUnaffected922:
    def test_primitive_precondition_runs(self) -> None:
        # A primitive `requires(@Int.0 > 0)` still compiles and runs — the new
        # guard must not perturb the common valid case.
        src = (
            "private fn f(@Int -> @Int) "
            "requires(@Int.0 > 0) ensures(true) effects(pure) { @Int.0 }\n"
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { f(7) }\n"
        )
        assert _run(src, fn="main") == 7

    def test_derivable_adt_precondition_runs(self) -> None:
        # An Eq-DERIVABLE ADT `==` (`Box<Int>`, all-Eq fields) in a precondition
        # must still lower structurally and run — the degradation must fire ONLY
        # for non-derivable operands, never for a valid derivable `==`.
        src = (
            "private data Box { MkBox(Int) }\n"
            "private fn f(@Box -> @Int) "
            "requires(@Box.0 == MkBox(7)) ensures(true) effects(pure) { 0 }\n"
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { f(MkBox(7)) }\n"
        )
        assert _run(src, fn="main") == 0

    def test_primitive_refinement_param_runs(self) -> None:
        # A refinement over a PRIMITIVE (`{ @Int | @Int.0 > 0 }`) still emits a
        # valid runtime guard and runs — the broadened refinement catch must not
        # disturb the valid path.
        src = (
            "type PosInt = { @Int | @Int.0 > 0 };\n"
            "private fn f(@PosInt -> @Int) "
            "requires(true) ensures(true) effects(pure) { @PosInt.0 }\n"
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { f(7) }\n"
        )
        assert _run(src, fn="main") == 7

    def test_primitive_postcondition_runs(self) -> None:
        # A primitive `ensures(@Int.result == @Int.0)` still compiles and runs —
        # the broadened postcondition catch (now `CodegenSkip` too) must not
        # swallow a valid postcondition.
        src = (
            "private fn f(@Int -> @Int) "
            "requires(true) ensures(@Int.result == @Int.0) effects(pure) { @Int.0 }\n"
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { f(7) }\n"
        )
        assert _run(src, fn="main") == 7


# =====================================================================
# CROSS-CHECK: the #912 postcondition backstop still degrades a concrete
# composite `==` in `ensures` to a clean E613 (the broadened catch must not
# regress the exact case #912 fixed).
# =====================================================================

class TestPostcondition912StillDegrades922:
    def test_tuple_postcondition_is_refused_at_check(self) -> None:
        src = (
            "private fn mk(@Int -> @Tuple<Int, Int>) "
            "requires(true) "
            "ensures(@Tuple<Int, Int>.result == Tuple(@Int.0, @Int.0)) "
            "effects(pure) { Tuple(@Int.0, @Int.0) }\n"
        )
        _refused_e243(src)
