"""Unit tests for vera.types — type operations."""

from __future__ import annotations

import pytest

from vera.types import (
    INT, NAT, BOOL, STRING, NEVER, AdtType, FunctionType, RefinedType, TypeVar, UnknownType,
    PureEffectRow, ConcreteEffectRow, EffectInstance, Type,
    is_effect_subtype, types_equal, substitute, substitute_effect,
    pretty_type, pretty_inferred_type, pretty_effect, canonical_type_name,
    base_type,
)
from vera import ast
from vera import types as vt
from vera.environment import TypeEnv


# -- Dummy AST node for RefinedType predicates --
_DUMMY_PRED = ast.BoolLit(value=True, span=ast.Span(0, 0, 0, 0))


def is_subtype(sub: Type, sup: Type) -> bool:
    """The judgement, over the built-in data types' fields."""
    return vt.is_subtype(sub, sup, TypeEnv().fields_at)


# =====================================================================
# is_subtype
# =====================================================================

class TestIsSubtype:
    def test_reflexivity_primitive(self) -> None:
        assert is_subtype(INT, INT)

    def test_reflexivity_adt(self) -> None:
        opt_int = AdtType("Option", (INT,))
        assert is_subtype(opt_int, opt_int)

    def test_unknown_left(self) -> None:
        assert is_subtype(UnknownType(), INT)

    def test_unknown_right(self) -> None:
        assert is_subtype(INT, UnknownType())

    def test_unknown_both(self) -> None:
        assert is_subtype(UnknownType(), UnknownType())

    def test_never_bottom(self) -> None:
        assert is_subtype(NEVER, INT)
        assert is_subtype(NEVER, BOOL)
        assert is_subtype(NEVER, AdtType("Option", (INT,)))

    def test_nat_widens_to_int(self) -> None:
        assert is_subtype(NAT, INT)

    def test_int_permitted_as_nat(self) -> None:
        assert is_subtype(INT, NAT)

    def test_typevar_not_subtype_of_concrete(self) -> None:
        assert not is_subtype(TypeVar("T"), INT)

    def test_concrete_not_subtype_of_typevar(self) -> None:
        assert not is_subtype(INT, TypeVar("T"))

    def test_typevar_reflexive(self) -> None:
        assert is_subtype(TypeVar("T"), TypeVar("T"))

    def test_typevar_different_names(self) -> None:
        assert not is_subtype(TypeVar("T"), TypeVar("U"))

    def test_adt_with_same_typevar(self) -> None:
        a = AdtType("Option", (TypeVar("T"),))
        assert is_subtype(a, a)

    def test_adt_typevar_not_subtype_concrete(self) -> None:
        assert not is_subtype(
            AdtType("Option", (TypeVar("T"),)),
            AdtType("Option", (INT,)),
        )

    def test_adt_concrete_not_subtype_typevar(self) -> None:
        assert not is_subtype(
            AdtType("Option", (INT,)),
            AdtType("Option", (TypeVar("T"),)),
        )

    def test_adt_matching_args(self) -> None:
        assert is_subtype(AdtType("Option", (INT,)), AdtType("Option", (INT,)))

    def test_adt_mismatched_args(self) -> None:
        assert not is_subtype(AdtType("Option", (INT,)), AdtType("Option", (BOOL,)))

    def test_adt_different_names(self) -> None:
        assert not is_subtype(AdtType("List", (INT,)), AdtType("Option", (INT,)))

    def test_refined_strips_to_base(self) -> None:
        refined = RefinedType(INT, _DUMMY_PRED)
        assert is_subtype(refined, INT)

    def test_base_to_refined(self) -> None:
        refined = RefinedType(INT, _DUMMY_PRED)
        assert is_subtype(INT, refined)

    def test_incompatible_types(self) -> None:
        assert not is_subtype(INT, BOOL)
        assert not is_subtype(STRING, INT)


# =====================================================================
# types_equal
# =====================================================================

class TestTypesEqual:
    def test_same_primitive(self) -> None:
        assert types_equal(INT, INT)

    def test_different_primitive(self) -> None:
        assert not types_equal(INT, BOOL)

    def test_unknown_wildcard_left(self) -> None:
        assert types_equal(UnknownType(), INT)

    def test_unknown_wildcard_right(self) -> None:
        assert types_equal(BOOL, UnknownType())

    def test_adt_deep_equality(self) -> None:
        a = AdtType("Result", (INT, STRING))
        b = AdtType("Result", (INT, STRING))
        assert types_equal(a, b)

    def test_adt_deep_inequality(self) -> None:
        a = AdtType("Result", (INT, STRING))
        b = AdtType("Result", (INT, BOOL))
        assert not types_equal(a, b)

    def test_different_type_classes(self) -> None:
        assert not types_equal(INT, AdtType("Int", ()))

    def test_function_type_equal(self) -> None:
        a = FunctionType((INT,), BOOL, PureEffectRow())
        b = FunctionType((INT,), BOOL, PureEffectRow())
        assert types_equal(a, b)

    def test_function_type_diff_return(self) -> None:
        a = FunctionType((INT,), BOOL, PureEffectRow())
        b = FunctionType((INT,), INT, PureEffectRow())
        assert not types_equal(a, b)

    def test_refined_equal_by_base(self) -> None:
        a = RefinedType(INT, _DUMMY_PRED)
        b = RefinedType(INT, _DUMMY_PRED)
        assert types_equal(a, b)

    def test_typevar_equal(self) -> None:
        assert types_equal(TypeVar("T"), TypeVar("T"))

    def test_typevar_unequal(self) -> None:
        assert not types_equal(TypeVar("T"), TypeVar("U"))


# =====================================================================
# substitute
# =====================================================================

class TestSubstitute:
    def test_typevar_replaced(self) -> None:
        result = substitute(TypeVar("T"), {"T": INT})
        assert result == INT

    def test_typevar_not_in_mapping(self) -> None:
        result = substitute(TypeVar("T"), {"U": INT})
        assert result == TypeVar("T")

    def test_empty_mapping(self) -> None:
        assert substitute(INT, {}) == INT

    def test_primitive_unchanged(self) -> None:
        assert substitute(BOOL, {"T": INT}) == BOOL

    def test_nested_adt(self) -> None:
        ty = AdtType("List", (TypeVar("T"),))
        result = substitute(ty, {"T": INT})
        assert result == AdtType("List", (INT,))

    def test_function_type(self) -> None:
        ty = FunctionType((TypeVar("A"),), TypeVar("B"), PureEffectRow())
        result = substitute(ty, {"A": INT, "B": BOOL})
        assert result == FunctionType((INT,), BOOL, PureEffectRow())

    def test_refined_type(self) -> None:
        ty = RefinedType(TypeVar("T"), _DUMMY_PRED)
        result = substitute(ty, {"T": INT})
        assert isinstance(result, RefinedType)
        assert result.base == INT
        assert result.predicate is _DUMMY_PRED

    def test_deeply_nested(self) -> None:
        # Option<List<T>> with T=Int -> Option<List<Int>>
        ty = AdtType("Option", (AdtType("List", (TypeVar("T"),)),))
        result = substitute(ty, {"T": INT})
        assert result == AdtType("Option", (AdtType("List", (INT,)),))


# =====================================================================
# substitute_effect
# =====================================================================

class TestSubstituteEffect:
    def test_pure_unchanged(self) -> None:
        result = substitute_effect(PureEffectRow(), {"T": INT})
        assert isinstance(result, PureEffectRow)

    def test_concrete_substituted(self) -> None:
        eff = ConcreteEffectRow(
            frozenset({EffectInstance("State", (TypeVar("T"),))}),
        )
        result = substitute_effect(eff, {"T": INT})
        assert isinstance(result, ConcreteEffectRow)
        (inst,) = result.effects
        assert inst.name == "State"
        assert inst.type_args == (INT,)

    def test_row_var_preserved(self) -> None:
        eff = ConcreteEffectRow(
            frozenset({EffectInstance("IO", ())}),
            row_var="E",
        )
        result = substitute_effect(eff, {})
        assert result.row_var == "E"


# =====================================================================
# is_effect_subtype
# =====================================================================

class TestIsEffectSubtype:
    """Tests for effect row subtyping (Spec §7.8)."""

    def test_pure_reflexive(self) -> None:
        assert is_effect_subtype(PureEffectRow(), PureEffectRow())

    def test_pure_subtype_of_concrete(self) -> None:
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        assert is_effect_subtype(PureEffectRow(), io)

    def test_concrete_not_subtype_of_pure(self) -> None:
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        assert not is_effect_subtype(io, PureEffectRow())

    def test_concrete_subset(self) -> None:
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        io_state = ConcreteEffectRow(frozenset({
            EffectInstance("IO", ()),
            EffectInstance("State", (INT,)),
        }))
        assert is_effect_subtype(io, io_state)

    def test_concrete_not_superset(self) -> None:
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        io_state = ConcreteEffectRow(frozenset({
            EffectInstance("IO", ()),
            EffectInstance("State", (INT,)),
        }))
        assert not is_effect_subtype(io_state, io)

    def test_concrete_reflexive(self) -> None:
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        assert is_effect_subtype(io, io)

    def test_concrete_disjoint(self) -> None:
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        state = ConcreteEffectRow(frozenset({
            EffectInstance("State", (INT,)),
        }))
        assert not is_effect_subtype(io, state)

    def test_row_var_permissive(self) -> None:
        """Open row variable on the sub side is permissive (current behavior)."""
        open_row = ConcreteEffectRow(
            frozenset({EffectInstance("IO", ())}), row_var="E")
        io = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        assert is_effect_subtype(open_row, io)

    def test_empty_concrete_subtype_of_pure(self) -> None:
        empty = ConcreteEffectRow(frozenset())
        assert is_effect_subtype(empty, PureEffectRow())


class TestFunctionTypeSubtyping:
    """Tests for FunctionType subtyping including effects."""

    def test_pure_fn_subtype_of_effectful(self) -> None:
        pure_fn = FunctionType((INT,), BOOL, PureEffectRow())
        io_fn = FunctionType((INT,), BOOL,
                             ConcreteEffectRow(frozenset({
                                 EffectInstance("IO", ())})))
        assert is_subtype(pure_fn, io_fn)

    def test_effectful_fn_not_subtype_of_pure(self) -> None:
        pure_fn = FunctionType((INT,), BOOL, PureEffectRow())
        io_fn = FunctionType((INT,), BOOL,
                             ConcreteEffectRow(frozenset({
                                 EffectInstance("IO", ())})))
        assert not is_subtype(io_fn, pure_fn)

    def test_fn_same_effects_subtype(self) -> None:
        io_fn1 = FunctionType((INT,), BOOL,
                              ConcreteEffectRow(frozenset({
                                  EffectInstance("IO", ())})))
        io_fn2 = FunctionType((INT,), BOOL,
                              ConcreteEffectRow(frozenset({
                                  EffectInstance("IO", ())})))
        assert is_subtype(io_fn1, io_fn2)

    def test_fn_different_params_not_subtype(self) -> None:
        fn1 = FunctionType((INT,), BOOL, PureEffectRow())
        fn2 = FunctionType((BOOL,), BOOL, PureEffectRow())
        assert not is_subtype(fn1, fn2)


# =====================================================================
# pretty_type / pretty_effect
# =====================================================================

class TestPrettyType:
    def test_primitive(self) -> None:
        assert pretty_type(INT) == "Int"

    def test_adt_no_args(self) -> None:
        assert pretty_type(AdtType("Color", ())) == "Color"

    def test_adt_with_args(self) -> None:
        assert pretty_type(AdtType("Option", (INT,))) == "Option<Int>"

    def test_function_type(self) -> None:
        ft = FunctionType((INT,), BOOL, PureEffectRow())
        result = pretty_type(ft)
        assert "fn(" in result
        assert "Int" in result
        assert "Bool" in result

    def test_refined_type(self) -> None:
        result = pretty_type(RefinedType(INT, _DUMMY_PRED))
        assert "{@Int | ...}" == result

    def test_typevar(self) -> None:
        assert pretty_type(TypeVar("T")) == "T"

    def test_unknown(self) -> None:
        assert pretty_type(UnknownType()) == "?"

    def test_typevar_builtin_marker_stripped_but_still_leaks(self) -> None:
        """``pretty_type`` strips the #970 ``#b`` marker (so it never leaks),
        but the result is a BARE letter that reads as a real type — the #1069
        defect that ``pretty_inferred_type`` fixes at actual-type slots."""
        assert pretty_type(TypeVar("V#b")) == "V"


class TestPrettyInferredType:
    """``pretty_inferred_type`` renders a leaked INTERNAL placeholder var —
    a namespaced built-in var (``V#b``) or a fresh inference hole (``A$1``) —
    as ``?``, at any nesting depth, while leaving concretes and genuine user
    ``forall`` vars untouched (#1069)."""

    def test_bare_builtin_var_becomes_unknown(self) -> None:
        assert pretty_inferred_type(TypeVar("V#b")) == "?"

    def test_fresh_inference_hole_becomes_unknown(self) -> None:
        assert pretty_inferred_type(TypeVar("A$1")) == "?"

    def test_nested_builtin_var_in_adt_arg(self) -> None:
        assert pretty_inferred_type(AdtType("Array", (TypeVar("V#b"),))) \
            == "Array<?>"

    def test_builtin_var_in_function_effect_row(self) -> None:
        """A leaked var inside a function type's EFFECT ROW scrubs too —
        ``pretty_effect`` renders ``EffectInstance.type_args``, so an
        unscrubbed row would surface the bare letter (PR #1088 review)."""
        fn_ty = FunctionType(
            (INT,), BOOL,
            ConcreteEffectRow(frozenset({
                EffectInstance("State", (TypeVar("V#b"),))})),
        )
        out = pretty_inferred_type(fn_ty)
        assert "State<?>" in out, out
        assert "V" not in out, out

    def test_multiple_nested_builtin_vars(self) -> None:
        assert pretty_inferred_type(
            AdtType("Map", (TypeVar("K#b"), TypeVar("V#b")))
        ) == "Map<?, ?>"

    def test_builtin_var_in_function_type(self) -> None:
        ft = FunctionType((TypeVar("A$1"),), TypeVar("V#b"), PureEffectRow())
        assert pretty_inferred_type(ft) == "fn(? -> ?) effects(pure)"

    def test_genuine_user_forall_var_untouched(self) -> None:
        """A plain user ``forall`` var (no marker) is the programmer's own
        spelling — it must survive verbatim, not become ``?``."""
        assert pretty_inferred_type(TypeVar("T")) == "T"

    def test_concrete_types_unchanged(self) -> None:
        assert pretty_inferred_type(INT) == "Int"
        assert pretty_inferred_type(AdtType("Option", (INT,))) == "Option<Int>"


class TestPrettyEffect:
    def test_pure(self) -> None:
        assert pretty_effect(PureEffectRow()) == "effects(pure)"

    def test_concrete_single(self) -> None:
        eff = ConcreteEffectRow(frozenset({EffectInstance("IO", ())}))
        assert pretty_effect(eff) == "effects(<IO>)"

    def test_concrete_with_row_var(self) -> None:
        eff = ConcreteEffectRow(
            frozenset({EffectInstance("IO", ())}),
            row_var="E",
        )
        result = pretty_effect(eff)
        assert "IO" in result
        assert "E" in result


# =====================================================================
# canonical_type_name / base_type
# =====================================================================

class TestCanonicalTypeName:
    def test_bare_name(self) -> None:
        assert canonical_type_name("Int") == "Int"

    def test_with_args(self) -> None:
        assert canonical_type_name("Option", (INT,)) == "Option<Int>"

    def test_empty_args(self) -> None:
        assert canonical_type_name("Color", ()) == "Color"


class TestBaseType:
    def test_primitive_passthrough(self) -> None:
        assert base_type(INT) is INT

    def test_strips_refinement(self) -> None:
        assert base_type(RefinedType(INT, _DUMMY_PRED)) is INT

    def test_strips_nested_refinement(self) -> None:
        inner = RefinedType(INT, _DUMMY_PRED)
        outer = RefinedType(inner, _DUMMY_PRED)
        assert base_type(outer) is INT


class TestYieldsNoValue:
    """The one answer to whether an expression yields a value, asked of its
    type (#2072)."""

    @pytest.mark.parametrize("ty,expected", [
        (vt.NEVER, True),
        (vt.PrimitiveType("Never"), True),
        # A refinement of it is met by no value either.
        (vt.RefinedType(vt.NEVER, ast.BoolLit(value=True)), True),
        (vt.UNIT, False),
        (vt.INT, False),
        (vt.RefinedType(vt.INT, ast.BoolLit(value=True)), False),
        # A type of which `Never` is a part has values: `None`, `[]`.
        (vt.AdtType("Option", (vt.NEVER,)), False),
        # `types_equal` answers yes of a type the check does not know.
        (vt.UnknownType(), False),
        (vt.TypeVar("T"), False),
    ], ids=["never", "by_name", "refined_never", "unit", "int", "refined_int",
            "option_of_never", "unknown", "variable"])
    def test_only_never_yields_none(
            self, ty: vt.Type, expected: bool) -> None:
        assert vt.yields_no_value(ty) is expected


class TestWasmRepresentation:
    """What `wasm_representation` answers, the facts its docstring states
    (#1612): a primitive's width, a refinement's as its base's, a closure
    pointer for a function type, `NEVER_REPRESENTATION` for `Never` (#1909),
    and "unsupported" for `Byte`, every data type (`Array` included) and a type variable.  The fresh
    `PrimitiveType("Int")` is no singleton, and the singletons are compared
    by identity, so it reads as unsupported."""

    _FN = FunctionType((INT,), INT, PureEffectRow())

    CASES = (
        (INT, "i64"), (NAT, "i64"), (vt.FLOAT64, "f64"), (BOOL, "i32"),
        (STRING, "i32_pair"), (vt.UNIT, None), (vt.BYTE, "unsupported"),
        (NEVER, vt.NEVER_REPRESENTATION),
        (RefinedType(NEVER, _DUMMY_PRED), vt.NEVER_REPRESENTATION),
        (vt.PrimitiveType("Int"), "unsupported"),
        (AdtType("Array", (INT,)), "unsupported"),
        (AdtType("Option", (INT,)), "unsupported"),
        (AdtType("Future", (INT,)), "unsupported"),
        (_FN, "i32"), (RefinedType(_FN, _DUMMY_PRED), "i32"),
        (TypeVar("T"), "unsupported"),
    )

    def test_every_case(self) -> None:
        for ty, want in self.CASES:
            assert vt.wasm_representation(ty) == want, ty
            once = RefinedType(ty, _DUMMY_PRED)
            assert vt.wasm_representation(once) == want, once
            assert vt.wasm_representation(RefinedType(once, _DUMMY_PRED)) == want, once
