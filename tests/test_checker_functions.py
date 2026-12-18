"""Tests for the Vera type checker — functions (function signatures, slot references, calls, control flow, where-blocks, IO, interpolation).

Split from tests/test_checker.py (#420). Shared helpers live in tests/checker_helpers.py.
"""
from __future__ import annotations

import pytest

from vera.checker import typecheck
from vera.parser import parse_to_ast
from vera.resolver import ModuleResolver

from tests.checker_helpers import (
    CLEAN_EXAMPLES,
    EXAMPLES_DIR,
    _check,
    _check_clean,
    _check_err,
    _check_ok,
)


# =====================================================================
# Round-trip example tests
# =====================================================================

class TestExampleRoundTrips:
    """All self-contained examples must type-check cleanly."""

    @pytest.mark.parametrize("filename", CLEAN_EXAMPLES)
    def test_clean_example(self, filename: str) -> None:
        path = EXAMPLES_DIR / filename
        source = path.read_text(encoding="utf-8")
        prog = parse_to_ast(source, file=filename)
        # Resolve the example's imports as `vera check` does: an import
        # nothing resolves leaves its calls unresolved, which is an error
        # since #1513 (`modules.vera` imports `vera.math`).
        resolved = ModuleResolver(_root=EXAMPLES_DIR).resolve_imports(
            prog, path)
        errors = typecheck(prog, source=source, file=filename,
                           resolved_modules=resolved)
        real_errors = [e for e in errors if e.severity == "error"]
        assert real_errors == [], \
            f"{filename}: {[e.description for e in real_errors]}"


# =====================================================================
# Slot references
# =====================================================================

class TestSlotRefs:

    def test_simple_ref(self) -> None:
        _check_ok("""
private fn id(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""")

    def test_multiple_same_type(self) -> None:
        _check_ok("""
private fn add(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.1 }
""")

    def test_different_types(self) -> None:
        _check_ok("""
private fn pick(@Int, @String -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""")

    def test_out_of_bounds(self) -> None:
        _check_err("""
private fn bad(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.1 }
""", "Cannot resolve @Int.1")

    def test_no_bindings(self) -> None:
        _check_err("""
private fn bad(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""", "Cannot resolve @Int.0")

    def test_let_introduces_binding(self) -> None:
        _check_ok("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Int = 42;
  @Int.0
}
""")

    def test_let_shadowing(self) -> None:
        _check_ok("""
private fn foo(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Int = 99;
  @Int.0 + @Int.1
}
""")

    def test_alias_opacity(self) -> None:
        """Type aliases are opaque for slot reference resolution."""
        _check_ok("""
type PosInt = { @Int | @Int.0 > 0 };

private fn foo(@PosInt, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @PosInt.0 + @Int.0 }
""")

    def test_parameterised_slot(self) -> None:
        _check_ok("""
private fn foo(@Option<Int> -> @Bool)
  requires(true) ensures(true) effects(pure)
{ true }
""")


# =====================================================================
# Result references
# =====================================================================

class TestResultRefs:

    def test_result_in_ensures(self) -> None:
        _check_ok("""
private fn foo(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0)
  effects(pure)
{ @Int.0 }
""")

    def test_result_outside_ensures(self) -> None:
        _check_err("""
private fn foo(@Int -> @Int)
  requires(@Int.result > 0)
  ensures(true)
  effects(pure)
{ @Int.0 }
""", "@Int.result is only valid inside ensures")

    def test_result_in_body(self) -> None:
        _check_err("""
private fn foo(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.result }
""", "only valid inside ensures")


# =====================================================================
# Function calls
# =====================================================================

class TestFnCalls:

    def test_simple_call(self) -> None:
        _check_ok("""
private fn double(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.0 }

private fn main(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ double(@Int.0) }
""")

    def test_arity_mismatch(self) -> None:
        _check_err("""
private fn double(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.0 }

private fn main(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ double(@Int.0, @Int.0) }
""", "expects 1 argument")

    def test_type_mismatch_arg(self) -> None:
        _check_err("""
private fn double(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.0 }

private fn main(@String -> @Int)
  requires(true) ensures(true) effects(pure)
{ double(@String.0) }
""", "has type String, expected Int")

    def test_recursive_call(self) -> None:
        _check_ok("""
private fn factorial(@Nat -> @Nat)
  requires(true)
  ensures(@Nat.result >= 1)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then { 1 }
  else { @Nat.0 * factorial(@Nat.0 - 1) }
}
""")

    def test_unresolved_function_is_an_error(self) -> None:
        """An unresolved function is an error (#1513): there is no body to
        call, so code generation could never build the program."""
        diags = _check("""
private fn foo(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ unknown_fn(@Int.0) }
""")
        warnings = [d for d in diags if d.severity == "warning"]
        errors = [d for d in diags if d.severity == "error"]
        assert warnings == []
        assert [e.error_code for e in errors] == ["E200"]
        assert "Unresolved" in errors[0].description


# =====================================================================
# Control flow
# =====================================================================

class TestControlFlow:

    def test_if_then_else(self) -> None:
        _check_ok("""
private fn magnitude(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  if @Int.0 >= 0 then { @Int.0 }
  else { 0 - @Int.0 }
}
""")

    def test_if_condition_not_bool(self) -> None:
        _check_err("""
private fn bad(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  if @Int.0 then { 1 } else { 2 }
}
""", "condition must be Bool")

    def test_if_branch_mismatch(self) -> None:
        _check_err("""
private fn bad(@Bool -> @Int)
  requires(true) ensures(true) effects(pure)
{
  if @Bool.0 then { 42 } else { "hello" }
}
""", "incompatible types")

    def test_block_with_let(self) -> None:
        _check_ok("""
private fn foo(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Int = @Int.0 + 1;
  let @Int = @Int.0 * 2;
  @Int.0
}
""")


# =====================================================================
# Higher-order functions
# =====================================================================

class TestHigherOrder:

    def test_anon_fn(self) -> None:
        _check_ok("""
private fn foo(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Int = 5;
  @Int.0
}
""")

    def test_fn_type_alias(self) -> None:
        _check_ok("""
type IntToInt = fn(Int -> Int) effects(pure);

private fn apply(@IntToInt, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""")


# =====================================================================
# Where blocks (mutual recursion)
# =====================================================================

class TestWhereBlocks:

    def test_mutual_recursion(self) -> None:
        _check_ok("""
private fn is_even(@Nat -> @Bool)
  requires(true) ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then { true }
  else { is_odd(@Nat.0 - 1) }
}
where {
  fn is_odd(@Nat -> @Bool)
    requires(true) ensures(true)
    decreases(@Nat.0)
    effects(pure)
  {
    if @Nat.0 == 0 then { false }
    else { is_even(@Nat.0 - 1) }
  }
}
""")


class TestWhereHelperScope:
    """#969: a where-helper body is a closed, param-rooted scope — it cannot
    read the OUTER function's parameter slots.  The checker used to check
    helper bodies while the parent's value scope was still live, so an outer
    slot resolved at check + verify then crashed compile with a dangling-slot
    E699 (the backends compile each helper param-rooted).  The value scope is
    now popped before helper bodies are checked; the outer slot becomes an
    ordinary E130, carrying a hint to pass the value as an explicit argument.
    Parent TYPE params stay in scope (a generic parent still parameterizes its
    helpers)."""

    def test_outer_value_slot_rejected(self) -> None:
        """The reported bug: a helper body reads the outer @Int param slot.
        The helper's own param is @Bool, so @Int.0 has no in-scope binding —
        E130, with the where-helper hint (pass it as an argument), not the
        generic lower-index hint."""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(true)
}
where {
  fn helper(@Bool -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    @Int.0
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" in e130[0].fix and "argument" in e130[0].fix, \
            f"Expected the where-helper hint, got: {e130[0].fix!r}"
        assert "lower index" not in e130[0].fix

    def test_own_param_still_ok(self) -> None:
        """Guard (over-pop): a helper reading its OWN same-typed param still
        checks green.  The outer ALSO has an @Int param, but @Int.0 in the
        helper body must resolve to the helper's own binding, not desync."""
        _check_ok("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(@Int.0)
}
where {
  fn helper(@Int -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    @Int.0
  }
}
""")

    def test_generic_type_param_still_ok(self) -> None:
        """Guard (value-scope pop is harmless for a generic helper): a helper
        inside a forall<T> parent uses @T both as a type (its own param's
        declared type) and as a value slot (@T.0, its own param).  Popping the
        parent's VALUE scope before the where-block check must not break the
        helper's use of its own @T param — that is what this test pins.  (The
        parent's TYPE-param retention is spec-intent, documented in core.py;
        it is not load-bearing for resolution today — an absent type name
        falls through to the opaque type-var branch and monomorphization is
        call-site-driven — so it is not itself test-guarded.)"""
        _check_ok("""
private forall<T> fn wrap(@T -> @T)
  requires(true) ensures(true) effects(pure)
{
  id(@T.0)
}
where {
  fn id(@T -> @T)
    requires(true) ensures(true) effects(pure)
  {
    @T.0
  }
}
""")

    def test_unrelated_slot_keeps_generic_hint(self) -> None:
        """Guard (hint gated on an outer binding of that type): a helper body
        reading a type NEITHER the helper NOR the outer binds (@String, while
        outer has @Int and helper has @Bool) is a plain E130 with the generic
        hint — the where-helper hint must not fire for an unrelated type."""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(true)
}
where {
  fn helper(@Bool -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    @String.0
  }
}
""", "Cannot resolve @String.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" not in e130[0].fix, \
            f"@String is not an outer param; expected generic hint, " \
            f"got: {e130[0].fix!r}"
        assert "lower index" in e130[0].fix

    def test_hint_not_leaked_to_sibling_fn(self) -> None:
        """Guard (stack pops after the where-block): a LATER top-level function
        that fails to resolve a slot of the same type the earlier parent bound
        gets the generic hint, never a stale where-helper suggestion.  `plain`
        is not a helper, so no where-helper hint applies."""
        errs = _check_err("""
private fn has_helper(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(@Int.0)
}
where {
  fn helper(@Int -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    @Int.0
  }
}

private fn plain(@Bool -> @Int)
  requires(true) ensures(true) effects(pure)
{
  @Int.0
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" not in e130[0].fix, \
            f"plain is not a helper; expected generic hint, got: {e130[0].fix!r}"
        assert "lower index" in e130[0].fix

    def test_contract_requires_outer_slot_rejected(self) -> None:
        """GAP A: the closed-scope rule covers the helper's CONTRACT clauses,
        not just its body.  A helper whose requires() reads the outer @Int
        param slot is E130 with the where-helper hint — the parent's value
        scope is popped before the helper's contract is checked too, so the
        outer slot has no binding there either."""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(true)
}
where {
  fn helper(@Bool -> @Int)
    requires(@Int.0 == 0) ensures(true) effects(pure)
  {
    1
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" in e130[0].fix and "argument" in e130[0].fix, \
            f"Expected the where-helper hint, got: {e130[0].fix!r}"
        assert "lower index" not in e130[0].fix

    def test_contract_ensures_outer_slot_rejected(self) -> None:
        """GAP A: same as requires, but the outer slot is read from the
        helper's ensures() clause.  @Int.result is the helper's own return and
        resolves; @Int.0 is the outer param slot and does not — E130 with the
        where-helper hint."""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(true)
}
where {
  fn helper(@Bool -> @Int)
    requires(true) ensures(@Int.result == @Int.0) effects(pure)
  {
    1
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" in e130[0].fix and "argument" in e130[0].fix, \
            f"Expected the where-helper hint, got: {e130[0].fix!r}"
        assert "lower index" not in e130[0].fix

    def test_nested_where_immediate_parent_hint(self) -> None:
        """GAP C (nesting): a grandchild helper reading its IMMEDIATE parent
        (mid)'s @Bool param slot earns the where-helper hint naming @Bool —
        the outer-tname stack top is the immediate parent's frame.  (Nested
        where-blocks parse, check, and — since #978 — compile; this test pins
        the check-level hint specifically.)"""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  mid(true)
}
where {
  fn mid(@Bool -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    grandchild(())
  }
  where {
    fn grandchild(@Unit -> @Int)
      requires(true) ensures(true) effects(pure)
    {
      @Bool.0
    }
  }
}
""", "Cannot resolve @Bool.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" in e130[0].fix and "@Bool" in e130[0].fix, \
            f"Expected the where-helper hint naming @Bool, got: {e130[0].fix!r}"
        assert "lower index" not in e130[0].fix

    def test_nested_where_grandparent_slot_generic_hint(self) -> None:
        """GAP C (only the immediate parent's frame is consulted): a grandchild
        reading the GRANDPARENT (outer)'s @Int slot — where its immediate
        parent mid binds only @Bool — gets the GENERIC hint, not the
        where-helper one, because @Int is absent from mid's param frame (the
        stack top).  Pins that the hint reads only `[-1]`, not the whole
        ancestor chain."""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  mid(true)
}
where {
  fn mid(@Bool -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    grandchild(())
  }
  where {
    fn grandchild(@Unit -> @Int)
      requires(true) ensures(true) effects(pure)
    {
      @Int.0
    }
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "param-rooted" not in e130[0].fix, \
            f"@Int is the grandparent's slot, not mid's; expected the generic " \
            f"hint, got: {e130[0].fix!r}"
        assert "lower index" in e130[0].fix

    def test_handler_hint_wins_inside_helper(self) -> None:
        """Hint ordering: when a slot miss inside a helper body is BOTH an
        outer-param type AND the innermost handler's state type, the
        handler-state hint wins — it is the innermost context.  The outer fn
        binds @Int, and the helper body opens handle[State<Int>]; the
        handled-body @Int.0 earns the get(()) hint, not the where-helper one.
        Pins the if/elif order in expressions.py (handler branch precedes the
        where-helper branch)."""
        errs = _check_err("""
private fn outer(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(true)
}
where {
  fn helper(@Bool -> @Int)
    requires(true) ensures(true) effects(pure)
  {
    handle[State<Int>](@Int = 0) {
      get(@Unit) -> { resume(@Int.0) },
      put(@Int) -> { resume(()) } with @Int = @Int.0
    } in {
      @Int.0
    }
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "get(())" in e130[0].fix, \
            f"Expected the handler-state hint to win, got: {e130[0].fix!r}"
        assert "param-rooted" not in e130[0].fix


# =====================================================================
# Expression diagnostics (#387 fix-core)
# =====================================================================

class TestExpressionDiagnostics:
    """Error-code assertions for expression-level checks."""

    def test_array_index_non_int_is_e160(self) -> None:
        """A non-integer array index reports E160."""
        errs = _check_err("""
private fn f(@Array<Int> -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Array<Int>.0[true] }
""", "index must be Int")
        assert any(e.error_code == "E160" for e in errs)

    def test_index_non_array_is_e161(self) -> None:
        """Indexing a non-Array value reports E161."""
        errs = _check_err("""
private fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0[0] }
""", "indexing requires Array")
        assert any(e.error_code == "E161" for e in errs)

    def test_assume_non_bool_is_e173(self) -> None:
        """assume() with a non-Bool argument reports E173."""
        errs = _check_err("""
private fn f(@Int -> @Unit)
  requires(true) ensures(true) effects(pure)
{ assume(42); () }
""", "assume() requires Bool")
        assert any(e.error_code == "E173" for e in errs)

    def test_old_outside_ensures_is_e174(self) -> None:
        """old() used outside an ensures clause reports E174."""
        errs = _check_err("""
private fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ let @Int = old(State<Int>); @Int.0 }
""", "old() is only valid")
        assert any(e.error_code == "E174" for e in errs)

    def test_new_outside_ensures_is_e175(self) -> None:
        """new() used outside an ensures clause reports E175."""
        errs = _check_err("""
private fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ let @Int = new(State<Int>); @Int.0 }
""", "new() is only valid")
        assert any(e.error_code == "E175" for e in errs)


# =====================================================================
# Contract state forms in the wrong clause (#1173)
# =====================================================================

class TestContractStateFormPlacement:
    """`old()` / `new()` / `@T.result` in a clause that cannot host them.

    All three are ensures-only.  The pre-existing diagnostics already
    name the construct and the rule; these tests pin the caret and the
    wording so the shape the issue asked for cannot silently regress
    while the neighbouring parse diagnostic (E030/E031) is in place.
    """

    def test_old_in_requires_carets_the_construct(self) -> None:
        errs = _check_err("""
private fn tick(@Unit -> @Int)
  requires(old(State<Int>) > 0)
  ensures(true)
  effects(<State<Int>>)
{ get(()) }
""", "old() is only valid")
        old_errs = [e for e in errs if e.error_code == "E174"]
        assert old_errs, [e.error_code for e in errs]
        diag = old_errs[0]
        assert diag.location.line == 3
        assert diag.location.column == 12  # the `o` of `old`
        assert "ensures()" in diag.description
        # requires() observes the pre-state already — say so.
        assert "requires()" in diag.rationale
        assert "decreases()" in diag.rationale

    def test_old_in_decreases_carets_the_construct(self) -> None:
        errs = _check_err("""
private fn down(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(old(State<Int>))
  effects(<State<Int>>)
{ if @Nat.0 == 0 then { 0 } else { down(@Nat.0 - 1) } }
""", "old() is only valid")
        old_errs = [e for e in errs if e.error_code == "E174"]
        assert old_errs, [e.error_code for e in errs]
        assert old_errs[0].location.line == 5
        assert old_errs[0].location.column == 13

    def test_new_in_decreases_is_e175(self) -> None:
        """new() in decreases() reports E175 with the caret on `new` — a
        regression permitting new() only in decreases would pass the
        requires-clause tests alone (PR review)."""
        errs = _check_err("""
private fn tick(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(new(State<Nat>))
  effects(<State<Nat>>)
{ @Nat.0 }
""", "new() is only valid")
        new_errs = [e for e in errs if e.error_code == "E175"]
        assert new_errs, [e.error_code for e in errs]
        assert new_errs[0].location.column == 13

    def test_new_in_requires_carets_the_construct(self) -> None:
        errs = _check_err("""
private fn tick(@Unit -> @Int)
  requires(new(State<Int>) > 0)
  ensures(true)
  effects(<State<Int>>)
{ get(()) }
""", "new() is only valid")
        new_errs = [e for e in errs if e.error_code == "E175"]
        assert new_errs, [e.error_code for e in errs]
        assert new_errs[0].location.line == 3
        assert new_errs[0].location.column == 12

    def test_result_ref_in_requires_carets_the_construct(self) -> None:
        # The sibling construct.  Unlike old()/new() with an expression
        # argument, `@T.result` is grammatical everywhere an expression
        # is, so it always reached the checker and always had a dedicated
        # diagnostic (E131) — no parse-level work was needed for it.
        errs = _check_err("""
private fn foo(@Int -> @Int)
  requires(@Int.result > 0)
  ensures(true)
  effects(pure)
{ @Int.0 }
""", "@Int.result is only valid inside ensures")
        res_errs = [e for e in errs if e.error_code == "E131"]
        assert res_errs, [e.error_code for e in errs]
        assert res_errs[0].location.line == 3
        assert res_errs[0].location.column == 12

    def test_result_ref_in_decreases_carets_the_construct(self) -> None:
        errs = _check_err("""
private fn down(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.result)
  effects(pure)
{ if @Nat.0 == 0 then { 0 } else { down(@Nat.0 - 1) } }
""", "@Nat.result is only valid inside ensures")
        res_errs = [e for e in errs if e.error_code == "E131"]
        assert res_errs, [e.error_code for e in errs]
        assert res_errs[0].location.line == 5
        assert res_errs[0].location.column == 13

    def test_old_in_ensures_still_accepted(self) -> None:
        _check_ok("""
private fn tick(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == old(State<Int>)
    && new(State<Int>) == old(State<Int>) + 1)
  effects(<State<Int>>)
{ let @Int = get(()); put(@Int.0 + 1); @Int.0 }
""")


# =====================================================================
# Coverage: control.py — if-expression branches
# =====================================================================

class TestControlFlowCoverage:
    """Cover missed lines in vera/checker/control.py."""

    # --- Line 50: then_ty is None or else_ty is None → return other ---

    def test_if_one_branch_none(self) -> None:
        """When one if-branch cannot be synthesised, return the other."""
        # Trigger by having one branch contain an unresolvable call so
        # _synth_expr returns UnknownType.
        diags = _check("""
private fn foo(@Bool -> @Int)
  requires(true) ensures(true) effects(pure)
{
  if @Bool.0 then { unknown_fn(1) }
  else { 42 }
}
""")
        # Should still produce some result type (no crash): the unresolved
        # call (E200, an error since #1513) is the only diagnostic, with no
        # branch-join error behind it.
        assert [(d.severity, d.error_code) for d in diags] == [
            ("error", "E200")]

    # --- Lines 57-60: Never propagation in if-branches ---

    def test_if_then_never_propagates(self) -> None:
        """If then-branch is Never, result is else-branch type (line 58)."""
        _check_ok("""
private fn checked(@Int -> @Int)
  requires(true) ensures(true) effects(<Exn<String>>)
{
  if @Int.0 < 0 then { throw("negative") }
  else { @Int.0 }
}
""")

    def test_if_else_never_propagates(self) -> None:
        """If else-branch is Never, result is then-branch type (line 60)."""
        _check_ok("""
private fn checked(@Int -> @Int)
  requires(true) ensures(true) effects(<Exn<String>>)
{
  if @Int.0 >= 0 then { @Int.0 }
  else { throw("negative") }
}
""")

    # --- Lines 63-66: subtype checks between branches ---

    def test_if_else_subtype_of_then(self) -> None:
        """When else-branch is subtype of then, return then type (line 66)."""
        # Never is subtype of everything; IO.exit returns Never.
        _check_ok("""
public fn foo(@Bool -> @Int)
  requires(true) ensures(true) effects(<IO>)
{
  if @Bool.0 then { 42 }
  else { IO.exit(1) }
}
""")

    # --- Lines 70-82: TypeVar re-synthesis in if-expressions ---
    # Marked as pragma: no cover — requires unresolved TypeVars in
    # if-branch return types, which type inference normally resolves.

    # --- Lines 51-54: UnknownType propagation ---

    def test_if_then_unknown_returns_else(self) -> None:
        """When then-branch has UnknownType, return else type (line 52)."""
        # An unresolved function call produces UnknownType.
        diags = _check("""
private fn foo(@Bool -> @Int)
  requires(true) ensures(true) effects(pure)
{
  if @Bool.0 then { completely_unknown() }
  else { 42 }
}
""")
        # The unresolved call (E200, an error since #1513) is the only
        # diagnostic: the if takes the else type without a join error.
        assert [(d.severity, d.error_code) for d in diags] == [
            ("error", "E200")]

    def test_if_else_unknown_returns_then(self) -> None:
        """When else-branch has UnknownType, return then type (line 54)."""
        diags = _check("""
private fn foo(@Bool -> @Int)
  requires(true) ensures(true) effects(pure)
{
  if @Bool.0 then { 42 }
  else { completely_unknown() }
}
""")
        # The unresolved call (E200, an error since #1513) is the only
        # diagnostic: the if takes the then type without a join error.
        assert [(d.severity, d.error_code) for d in diags] == [
            ("error", "E200")]


# =====================================================================
# IO built-in operations (C8.5 — #135)
# =====================================================================

class TestIOOperations:
    """Type checking for built-in IO operations."""

    def test_io_print_type_checks_clean(self) -> None:
        """IO.print should type-check cleanly (no E220 warning)."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print("hello") }
""")

    def test_io_print_wrong_arg_type(self) -> None:
        """IO.print(42) should fail: expected String, got Int."""
        _check_err("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print(42) }
""", "expected String")

    def test_io_print_wrong_arity(self) -> None:
        """IO.print("a", "b") should fail: wrong arity."""
        _check_err("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print("a", "b") }
""", "expects 1 argument")

    def test_io_read_line_type_checks(self) -> None:
        """IO.read_line(()) is a Result<String, String> and type-checks
        cleanly."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  let @Result<String, String> = IO.read_line(());
  match @Result<String, String>.0 {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.stderr(@String.0)
  }
}
""")

    def test_io_byte_operations_type_check(self) -> None:
        """IO.read_stdin_byte(()) and IO.read_key_byte(()) are each a
        Result<Byte, String>."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  let @Result<Byte, String> = IO.read_stdin_byte(());
  let @Result<Byte, String> = IO.read_key_byte(());
  ()
}
""")

    def test_io_read_line_is_not_a_string(self) -> None:
        """IO.read_line(()) bound at String is refused with the code the
        upgrade note names (E170): end of input is an Err a program
        handles, not an empty line."""
        errs = _check_err("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  let @String = IO.read_line(());
  IO.print(@String.0)
}
""", "String")
        assert [e.error_code for e in errs] == ["E170"], errs

    def test_io_read_file_returns_result(self) -> None:
        """IO.read_file returns Result<String, String>."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  match IO.read_file("test.txt") {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.print(@String.0)
  };
  ()
}
""")

    def test_io_write_file_returns_result(self) -> None:
        """IO.write_file returns Result<Unit, String>."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  match IO.write_file("out.txt", "data") {
    Ok(@Unit) -> IO.print("ok"),
    Err(@String) -> IO.print(@String.0)
  };
  ()
}
""")

    def test_io_args_returns_array(self) -> None:
        """IO.args(()) returns Array<String>."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  let @Array<String> = IO.args(());
  ()
}
""")

    def test_io_exit_returns_never(self) -> None:
        """IO.exit(0) has type Never — match arms propagate."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.exit(0)
}
""")

    def test_io_get_env_returns_option(self) -> None:
        """IO.get_env("HOME") returns Option<String>."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  match IO.get_env("HOME") {
    Some(@String) -> IO.print(@String.0),
    None -> IO.print("not set")
  };
  ()
}
""")

    def test_io_in_pure_function_error(self) -> None:
        """IO operations in effects(pure) should fail."""
        _check_err("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(pure)
{ IO.print("hello") }
""", "Pure function")

    def test_io_user_declaration_rejected(self) -> None:
        """A user `effect IO` block is rejected outright (E152, #1149).

        It used to override the built-in, masking the operations it did not
        list — this program warned that `read_line` was unresolved.  The
        block is now an error and the built-in stays canonical, so
        `IO.read_line` resolves and the only diagnostic is E152.
        """
        diags = _check("""
effect IO {
  op print(String -> Unit);
}

public fn main(-> @Result<String, String>)
  requires(true) ensures(true) effects(<IO>)
{ IO.read_line(()) }
""")
        assert [d.error_code for d in diags] == ["E152"], \
            [(d.error_code, d.description) for d in diags]

    def test_io_needs_no_declaration(self) -> None:
        """Every built-in IO operation is in scope with no `effect IO` block."""
        _check_clean("""
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print(result_unwrap_or(IO.read_line(()), "")) }
""")


# =====================================================================
# String interpolation
# =====================================================================


class TestStringInterpolation:
    """String interpolation type checking."""

    def test_interp_string_ok(self) -> None:
        """Interpolating a String expression is allowed."""
        _check_ok("""
private fn f(@String -> @String)
  requires(true) ensures(true) effects(pure)
{ "hello \\(@String.0)" }
""")

    def test_interp_int_auto_convert(self) -> None:
        """Int expressions are auto-converted to String."""
        _check_ok("""
private fn f(@Int -> @String)
  requires(true) ensures(true) effects(pure)
{ "x = \\(@Int.0)" }
""")

    def test_interp_bool_auto_convert(self) -> None:
        """Bool expressions are auto-converted to String."""
        _check_ok("""
private fn f(@Bool -> @String)
  requires(true) ensures(true) effects(pure)
{ "flag: \\(@Bool.0)" }
""")

    def test_interp_nat_auto_convert(self) -> None:
        """Nat expressions are auto-converted to String."""
        _check_ok("""
private fn f(@Nat -> @String)
  requires(true) ensures(true) effects(pure)
{ "n = \\(@Nat.0)" }
""")

    def test_interp_float_auto_convert(self) -> None:
        """Float64 expressions are auto-converted to String."""
        _check_ok("""
private fn f(@Float64 -> @String)
  requires(true) ensures(true) effects(pure)
{ "f = \\(@Float64.0)" }
""")

    def test_interp_byte_auto_convert(self) -> None:
        """Byte expressions are auto-converted to String."""
        _check_ok("""
private fn f(@Byte -> @String)
  requires(true) ensures(true) effects(pure)
{ "b = \\(@Byte.0)" }
""")

    def test_interp_multiple_exprs(self) -> None:
        """Multiple interpolated expressions in one string."""
        _check_ok("""
private fn f(@Int, @Bool -> @String)
  requires(true) ensures(true) effects(pure)
{ "a=\\(@Int.0) b=\\(@Bool.0)" }
""")

    def test_interp_no_interp_still_works(self) -> None:
        """A plain string without interpolation still works as StringLit."""
        _check_ok("""
private fn f(-> @String)
  requires(true) ensures(true) effects(pure)
{ "plain string" }
""")

    def test_interp_unsupported_type(self) -> None:
        """ADT types with no `*_to_string` conversion produce E148."""
        _check_err("""
private data Color { Red, Green, Blue }

private fn f(-> @String)
  requires(true) ensures(true) effects(pure)
{ "color: \\(Red)" }
""", "cannot be automatically converted to String")
