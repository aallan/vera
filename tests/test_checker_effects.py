"""Tests for the Vera type checker — effects (effect declarations, abilities, effect subtyping, async, handler typing).

Split from tests/test_checker.py (#420). Shared helpers live in tests/checker_helpers.py.
"""
from __future__ import annotations

from tests.checker_helpers import (
    _check,
    _check_clean,
    _check_err,
    _check_ok,
    _errors,
    _warnings,
)
from vera.errors import Diagnostic


# =====================================================================
# Effects
# =====================================================================

class TestEffects:

    def test_pure_function(self) -> None:
        _check_ok("""
private fn pure_fn(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""")

    def test_effect_declaration(self) -> None:
        """A user-declared effect checks as a declaration, and a row naming
        it is refused at the entry (E340, #1681): code generation implements
        its operations nowhere."""
        _check_ok("""
effect Logger {
  op log(String -> Unit);
}

private fn greet(@String -> @Unit)
  requires(true) ensures(true) effects(pure)
{
  ()
}
""")
        errs = _errors("""
effect Logger {
  op log(String -> Unit);
}

private fn greet(@String -> @Unit)
  requires(true) ensures(true) effects(<Logger>)
{
  Logger.log(@String.0)
}
""")
        assert [(e.error_code, e.location.line) for e in errs] == [
            ("E340", 7)], [e.description for e in errs]

    def test_pure_calling_effectful_error(self) -> None:
        """A pure function performing an operation is E122.  Over a built-in
        effect: a user-declared effect's operation is refused at the call
        (E340), which the purity check then does not count (#1681)."""
        _check_err("""
private fn bad(@String -> @Unit)
  requires(true) ensures(true) effects(pure)
{
  IO.print(@String.0)
}
""", "Pure function")

    def test_handler_basic(self) -> None:
        """Handler with resume produces no errors or warnings."""
        _check_clean("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    get(())
  }
}
""")

    def test_resume_wrong_arg_type(self) -> None:
        """resume() type-checks its argument against operation return type."""
        # get(Unit) -> Int, so resume expects Int; passing Unit is a mismatch
        _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(()) },
    put(@Int) -> { resume(()) }
  } in {
    get(())
  }
}
""", "has type Unit, expected Int")

    def test_resume_wrong_arity(self) -> None:
        """resume() takes exactly one argument."""
        _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0, @Int.1) },
    put(@Int) -> { resume(()) }
  } in {
    get(())
  }
}
""", "expects 1 argument")

    def test_resume_outside_handler(self) -> None:
        """resume() outside a handler scope is unresolved."""
        diags = _check("""
private fn foo(@Unit -> @Unit)
  requires(true) ensures(true) effects(pure)
{
  resume(42)
}
""")
        errs = [d for d in diags if d.severity == "error"]
        assert any("Unresolved function 'resume'" in e.description
                    for e in errs), \
            f"Expected an unresolved resume error (E200, since #1513), " \
            f"got: {[e.description for e in errs]}"

    def test_with_clause_valid(self) -> None:
        """Handler with-clause with correct type produces no errors."""
        _check_ok("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    put(42);
    get(())
  }
}
""")

    def test_handled_body_state_slot_rejected(self) -> None:
        """#973: reading handler state as a @T.n slot in the handled body is an
        unresolved-slot error (E130).  State reaches the body only through the
        typed get(())/put(...) operations; codegen and the verifier give the
        body no state slot, so binding one in the checker desynced the front
        end (previously check+verify passed, then compile crashed with E699).
        The @Unit param means @Int.0 has no other binding to shadow the miss."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    @Int.0
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        # The fix text must steer the user to the typed operation.
        assert "get(())" in e130[0].fix, \
            f"Expected a get(()) hint in the fix, got: {e130[0].fix!r}"

    def test_hint_only_when_no_same_typed_binding(self) -> None:
        """PR #975 panel: with a REAL same-typed binding in scope (the fn
        param), an out-of-range index keeps the generic lower-index hint —
        a get(()) hint would contradict the description's valid-indices
        line, since `@Int.0` here is the param and resolves fine."""
        errs = _check_err("""
private fn foo(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    @Int.5
  }
}
""", "Cannot resolve @Int.5")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "get(())" not in e130[0].fix, \
            f"param is in scope; expected the generic hint, got: {e130[0].fix!r}"
        assert "lower index" in e130[0].fix

    def test_hint_not_leaked_into_nested_clause(self) -> None:
        """PR #975 panel: a nested handler's CLAUSES are checked while the
        outer body's hint is live — it must be masked there.  The inner
        Exn<String> clause has no Int binding, so without masking this
        would wrongly claim `get(())` (which is the OUTER handler's op)."""
        errs = _check_err("""
effect Exn<E> {
  op throw(E -> Never);
}

private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    handle[Exn<String>] {
      throw(@String) -> { @Int.0 }
    } in {
      get(())
    }
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "get(())" not in e130[0].fix, \
            f"clause scope; expected the generic hint, got: {e130[0].fix!r}"

    def test_hint_innermost_state_type_only(self) -> None:
        """PR #975 review: under nested different-typed state handlers,
        get(()) reaches the INNERMOST handler — an unresolved outer-typed
        slot in the inner body must keep the generic hint, not claim that
        get(()) returns the outer type."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    handle[State<Bool>](@Bool = true) {
      get(@Unit) -> { resume(@Bool.0) },
      put(@Bool) -> { resume(()) } with @Bool = @Bool.0
    } in {
      @Int.0
    };
    get(())
  }
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "get(())" not in e130[0].fix, \
            f"outer state type; expected the generic hint, got: {e130[0].fix!r}"

    def test_nested_same_type_inner_body_gets_hint(self) -> None:
        """Nested same-typed state handlers: an unresolved state-typed slot
        in the INNER body still earns the get(()) hint (the stack top is
        the innermost handler's type)."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 1) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    handle[State<Int>](@Int = 2) {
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
            f"Expected the get(()) hint, got: {e130[0].fix!r}"

    def test_hint_not_leaked_after_handler(self) -> None:
        """PR #975 review: the hint stack pops when the handler's body check
        completes — a LATER function's unresolved same-typed slot gets the
        generic hint, never a stale get(()) suggestion."""
        errs = _check_err("""
private fn uses_state(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    get(())
  }
}

private fn plain(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  @Int.0
}
""", "Cannot resolve @Int.0")
        e130 = [e for e in errs if e.error_code == "E130"]
        assert e130, f"Expected E130, got {[e.error_code for e in errs]}"
        assert "get(())" not in e130[0].fix, \
            f"no enclosing handler; expected the generic hint, got: {e130[0].fix!r}"

    def test_handler_clause_state_slot_still_ok(self) -> None:
        """#973 guard: handler CLAUSE bodies keep their state slot — the fix
        removes ONLY the handled body's binding, not the clause-scope one that
        codegen, the captures walk, and Exn compilation all agree on.  Here
        `resume(@Int.0)` and `with @Int = @Int.0` both read state as a slot
        inside clauses, which must remain valid."""
        _check_ok("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    put(get(()) + 1);
    get(())
  }
}
""")

    def test_with_clause_type_mismatch(self) -> None:
        """Handler with-clause value must match state type (E335)."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = true
  } in {
    get(())
  }
}
""", "State update expression")
        assert any(e.error_code == "E335" for e in errs)

    def test_with_clause_no_state(self) -> None:
        """Handler with-clause without handler state is an error (E333)."""
        errs = _check_err("""
effect Exn<E> {
  op throw(E -> Never);
}
private fn bar(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[Exn<String>] {
    throw(@String) -> { 0 } with @String = @String.0
  } in {
    42
  }
}
""", "no state declaration")
        assert any(e.error_code == "E333" for e in errs)

    def test_with_clause_wrong_slot_type(self) -> None:
        """Handler with-clause type must match handler state type (E334)."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Bool = true
  } in {
    get(())
  }
}
""", "does not match handler state type")
        assert any(e.error_code == "E334" for e in errs)

    def test_handle_unknown_effect_is_e330(self) -> None:
        """Handling an undeclared effect reports E330, not just a message."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[Bogus](@Int = 0) {
    get(@Unit) -> { resume(0) }
  } in {
    0
  }
}
""", "Unknown effect")
        assert any(e.error_code == "E330" for e in errs)

    def test_handler_unknown_operation_is_e332(self) -> None:
        """A handler clause for an operation the effect lacks reports E332."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) },
    bogus(@Unit) -> { resume(()) }
  } in {
    get(())
  }
}
""", "has no operation")
        assert any(e.error_code == "E332" for e in errs)

    def test_handle_expression_has_body_type(self) -> None:
        """The handle expression's type is its body's type, so a mismatch with
        the function return type surfaces (kills `return body_type`)."""
        # Handler body yields Int (get's return type); foo declares @String.
        errs = _check_err("""
private fn foo(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    get(())
  }
}
""", "body has type Int")
        assert any(e.error_code == "E121" for e in errs)

    def test_state_effect_builtin(self) -> None:
        """The built-in State<T> effect is available."""
        _check_ok("""
private fn incr(@Unit -> @Unit)
  requires(true) ensures(true) effects(<State<Int>>)
{
  let @Int = get(());
  put(@Int.0 + 1);
  ()
}
""")

    def test_qualified_effect_call(self) -> None:
        _check_ok("""
private fn use_io(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("tick")
}
""")

    # ----- Diverge (built-in marker effect, Chapter 7 §7.7.3) --------

    def test_diverge_type_checks(self) -> None:
        """effects(<Diverge>) is a recognised built-in effect."""
        _check_ok("""
private fn loop(@Unit -> @Int)
  requires(true) ensures(true) effects(<Diverge>)
{ 0 }
""")

    def test_diverge_combined_with_io(self) -> None:
        """Diverge composes with other effects in the same row."""
        _check_ok("""
private fn serve(@Unit -> @Unit)
  requires(true) ensures(true) effects(<Diverge, IO>)
{
  IO.print("running");
  ()
}
""")

    def test_diverge_no_operations(self) -> None:
        """Diverge has no operations — a qualified call is an E220 error
        (#1513: there is no operation to compile)."""
        errs = _errors("""
private fn bad(@Unit -> @Unit)
  requires(true) ensures(true) effects(<Diverge>)
{
  Diverge.stop(())
}
""")
        assert any("Unresolved qualified call" in e.description
                   and e.error_code == "E220" for e in errs), \
            f"Expected an unresolved call error, got: {[e.description for e in errs]}"

    def test_diverge_registered_in_env(self) -> None:
        """Diverge is present in the environment's effect registry."""
        from vera.environment import TypeEnv
        env = TypeEnv()
        info = env.lookup_effect("Diverge")
        assert info is not None
        assert info.name == "Diverge"
        assert info.type_params is None
        assert info.operations == {}


# =====================================================================
# Abilities (Spec §9.8) — PR 2: registration + constraint validation
# =====================================================================

class TestAbilities:
    """Ability declarations, constraint validation, and operation resolution."""

    def test_ability_decl_accepted(self) -> None:
        """Ability declaration is accepted without errors.

        Named apart from the built-ins: a user ability named after a
        built-in ability is E185 (#1433).
        """
        _check_ok("""
        ability Same<T> {
          op same(T, T -> Bool);
        }

        private fn main(@Unit -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        { 0 }
        """)

    def test_forall_with_constraint_accepted(self) -> None:
        """Function with forall constraint is accepted."""
        _check_ok("""
        private forall<T where Eq<T>> fn contains(@Array<T>, @T -> @Bool)
          requires(true)
          ensures(true)
          effects(pure)
        { true }
        """)

    def test_ability_with_builtin_eq(self) -> None:
        """Built-in Eq ability: eq() call in constrained function resolves."""
        _check_ok("""
        private forall<T where Eq<T>> fn are_equal(@T, @T -> @Bool)
          requires(true)
          ensures(true)
          effects(pure)
        { eq(@T.1, @T.0) }
        """)

    def test_ability_op_resolves_return_type(self) -> None:
        """eq() returns Bool, usable in if condition."""
        _check_ok("""
        private forall<T where Eq<T>> fn check(@T, @T -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          if eq(@T.1, @T.0) then { 1 } else { 0 }
        }
        """)

    def test_user_defined_ability_op_call(self) -> None:
        """User-defined ability operation resolves in constrained function.

        Named apart from the built-ins: `Show` and `show` are the built-in
        ability and its operation, and redeclaring either is E185 (#1433).
        The constraint and the call resolve, and are refused only because
        nothing implements a user-declared ability (E340, #1499).
        """
        errs = _check_err("""
        ability Render<T> {
          op render(T -> String);
        }

        private forall<T where Render<T>> fn display(@T -> @String)
          requires(true)
          ensures(true)
          effects(pure)
        { render(@T.0) }
        """, "user-declared ability")
        assert [e.error_code for e in errs] == ["E340", "E340"], errs

    def test_unknown_ability_in_constraint(self) -> None:
        """Unknown ability in constraint → E180."""
        _check_err("""
        private forall<T where Unknown<T>> fn f(@T -> @T)
          requires(true)
          ensures(true)
          effects(pure)
        { @T.0 }
        """, "Unknown ability 'Unknown'")

    def test_undeclared_typevar_in_constraint(self) -> None:
        """Constraint references undeclared type variable → E181."""
        _check_err("""
        private forall<T where Eq<X>> fn f(@T -> @T)
          requires(true)
          ensures(true)
          effects(pure)
        { @T.0 }
        """, "undeclared type variable 'X'")

    def test_ability_op_wrong_arity(self) -> None:
        """Ability operation with wrong argument count → E240."""
        errs = _check_err("""
        private forall<T where Eq<T>> fn bad(@T -> @Bool)
          requires(true)
          ensures(true)
          effects(pure)
        { eq(@T.0) }
        """, "expects 2 argument(s), got 1")
        assert any(e.error_code == "E240" for e in errs)

    def test_ability_op_type_mismatch(self) -> None:
        """Ability operation with mismatched argument types → E241."""
        errs = _check_err("""
        private fn bad(@Int, @String -> @Bool)
          requires(true)
          ensures(true)
          effects(pure)
        { eq(@Int.0, @String.0) }
        """, "Argument 1 of 'eq'")
        assert any(e.error_code == "E241" for e in errs)

    def test_effect_op_wrong_arity_is_e203(self) -> None:
        """An effect operation called with the wrong argument count reports E203."""
        errs = _check_err("""
effect Counter { op tick(Int -> Int); }

private fn f(@Int -> @Int)
  requires(true) ensures(true) effects(<Counter>)
{ Counter.tick(1, 2) }
""", "expects 1 argument")
        assert any(e.error_code == "E203" for e in errs)

    def test_effect_op_arg_type_mismatch_is_e204(self) -> None:
        """An effect operation argument of the wrong type reports E204."""
        errs = _check_err("""
effect Counter { op tick(Int -> Int); }

private fn f(@Int -> @Int)
  requires(true) ensures(true) effects(<Counter>)
{ Counter.tick(true) }
""", "Argument 0 of 'tick'")
        assert any(e.error_code == "E204" for e in errs)


# =====================================================================
# Effect Subtyping (Spec §7.8)
# =====================================================================

class TestEffectSubtyping:
    """Call-site effect checking — functions can only call functions
    whose effects are a subset of the caller's effect row."""

    def test_pure_calling_effectful_fn_error(self) -> None:
        """Pure function calling an effectful *function* (not an op) → E125."""
        _check_err("""
effect Logger {
  op log(String -> Unit);
}

private fn effectful(@Unit -> @Unit)
  requires(true) ensures(true) effects(<Logger>)
{
  Logger.log("hi")
}

private fn bad(@Unit -> @Unit)
  requires(true) ensures(true) effects(pure)
{
  effectful(())
}
""", "requires effects(<Logger>) but call site only allows effects(pure)")

    def test_effectful_calling_same_effect_ok(self) -> None:
        """Calling a function with the same effect row is fine."""
        _check_ok("""
private fn effectful(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("hi")
}

private fn caller(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  effectful(())
}
""")

    def test_effectful_calling_subset_ok(self) -> None:
        """Calling a function whose effects are a subset of the caller's."""
        _check_ok("""
private fn log_only(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("hi")
}

private fn caller(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO, Random>)
{
  log_only(())
}
""")

    def test_effectful_calling_superset_error(self) -> None:
        """Calling a function that needs more effects than the caller has."""
        _check_err("""
effect Logger {
  op log(String -> Unit);
}

effect Tracer {
  op trace(String -> Unit);
}

private fn needs_both(@Unit -> @Unit)
  requires(true) ensures(true) effects(<Logger, Tracer>)
{
  Logger.log("hi");
  Tracer.trace("t")
}

private fn caller(@Unit -> @Unit)
  requires(true) ensures(true) effects(<Logger>)
{
  needs_both(())
}
""", "requires effects(<Logger, Tracer>) but call site only allows effects(<Logger>)")

    def test_handler_discharges_effect_ok(self) -> None:
        """Handler body can use effects — handler discharges them."""
        _check_ok("""
private fn run(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    put(42);
    get(())
  }
}
""")

    def test_pure_calling_pure_fn_ok(self) -> None:
        """Pure calling pure is always fine."""
        _check_ok("""
private fn helper(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + 1 }

private fn caller(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  helper(@Int.0)
}
""")

    def test_io_calling_pure_fn_ok(self) -> None:
        """An IO context can call a pure function (pure <: IO)."""
        _check_ok("""
private fn helper(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + 1 }

private fn caller(@Int -> @Int)
  requires(true) ensures(true) effects(<IO>)
{
  helper(@Int.0)
}
""")


# =====================================================================
# Async effect
# =====================================================================


class TestAsyncEffect:
    """Async effect and Future<T> type checking."""

    def test_async_ok(self) -> None:
        """async(expr) in a function with effects(<Async>) type-checks."""
        _check_ok("""
private fn f(-> @Future<Int>)
  requires(true) ensures(true) effects(<Async>)
{ async(42) }
""")

    def test_await_ok(self) -> None:
        """await(future) in a function with effects(<Async>) type-checks."""
        _check_ok("""
private fn f(-> @Int)
  requires(true) ensures(true) effects(<Async>)
{
  let @Future<Int> = async(42);
  await(@Future<Int>.0)
}
""")

    def test_async_requires_effect(self) -> None:
        """async(expr) in effects(pure) function produces an error."""
        _check_err("""
private fn f(-> @Future<Int>)
  requires(true) ensures(true) effects(pure)
{ async(42) }
""", "effect")

    def test_await_requires_effect(self) -> None:
        """await(future) in effects(pure) function produces an error."""
        _check_err("""
private fn f(@Future<Int> -> @Int)
  requires(true) ensures(true) effects(pure)
{ await(@Future<Int>.0) }
""", "effect")

    def test_async_wrong_arity(self) -> None:
        """async() with no arguments is an error."""
        _check_err("""
private fn f(-> @Future<Int>)
  requires(true) ensures(true) effects(<Async>)
{ async() }
""", "expects 1 argument")

    def test_await_wrong_type(self) -> None:
        """await(42) where 42 is Int not Future<T> is an error."""
        _check_err("""
private fn f(-> @Int)
  requires(true) ensures(true) effects(<Async>)
{ await(42) }
""", "expected Future")

    def test_async_with_io(self) -> None:
        """Async composes with IO in the same effect set."""
        _check_ok("""
private fn f(-> @Unit)
  requires(true) ensures(true) effects(<IO, Async>)
{
  let @Future<Int> = async(42);
  IO.print(int_to_string(await(@Future<Int>.0)));
  ()
}
""")


class TestAsyncConcurrencyWhitelist841:
    """#841: async(e) is concurrency-eligible only when e's effect row is
    within the commutative whitelist ({Http} in v1).  Anything else evaluates
    eagerly and the checker says so with a W002 warning — never silently."""

    def test_async_over_http_no_warning(self) -> None:
        """async(Http.get(...)) is whitelisted — no eager-evaluation warning."""
        warnings = _warnings("""
private fn f(@String -> @Future<Result<String, String>>)
  requires(true) ensures(true) effects(<Http, Async>)
{ async(Http.get(@String.0)) }
""")
        assert not any(w.error_code == "W002" for w in warnings), warnings

    def test_async_pure_no_warning(self) -> None:
        """async(pure expr) is trivially commutative — no warning."""
        warnings = _warnings("""
private fn f(-> @Future<Int>)
  requires(true) ensures(true) effects(<Async>)
{ async(42) }
""")
        assert not any(w.error_code == "W002" for w in warnings), warnings

    def test_async_over_io_warns_eager(self) -> None:
        """async over an IO-effect argument evaluates eagerly — W002."""
        warnings = _warnings("""
private fn f(-> @Future<Unit>)
  requires(true) ensures(true) effects(<IO, Async>)
{ async(IO.print("hi")) }
""")
        w002 = [w for w in warnings if w.error_code == "W002"]
        assert w002, f"expected W002, got: {[ (w.error_code, w.description) for w in warnings ]}"
        assert "eagerly" in w002[0].description.lower()

    def test_async_over_effectful_fn_call_warns_eager(self) -> None:
        """async over a call to a user function whose row is outside the
        whitelist ({IO} here) warns — the rule sees through fn calls."""
        warnings = _warnings("""
private fn log_and_get(-> @Int)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("side effect");
  7
}

private fn f(-> @Future<Int>)
  requires(true) ensures(true) effects(<IO, Async>)
{ async(log_and_get()) }
""")
        w002 = [w for w in warnings if w.error_code == "W002"]
        assert w002, f"expected W002, got: {[ (w.error_code, w.description) for w in warnings ]}"

    def test_async_over_http_via_fn_call_no_warning(self) -> None:
        """A user function whose row is exactly {Http} stays whitelisted."""
        warnings = _warnings("""
private fn fetch(@String -> @Result<String, String>)
  requires(true) ensures(true) effects(<Http>)
{ Http.get(@String.0) }

private fn f(@String -> @Future<Result<String, String>>)
  requires(true) ensures(true) effects(<Http, Async>)
{ async(fetch(@String.0)) }
""")
        assert not any(w.error_code == "W002" for w in warnings), warnings

    # --- #1284: the commutativity walk resolves declarations first ----
    #
    # `_collect_expr_effects` asked `lookup_effect_op` BEFORE
    # `_lookup_function_scoped`, the one op-first consumer left in the file.
    # A user function named after a built-in operation therefore contributed
    # the OPERATION's parent effect to the commutativity analysis instead of
    # its own declared row — wrong in both directions, and each pair below
    # carries the rename control that isolates the name as the cause.

    def test_async_over_pure_user_get_does_not_warn(self) -> None:
        """A PURE user `fn get`, in a program with no State anywhere.

        pre_fix: `[W002] async argument performs State effects` — the walk
        found the built-in `State.get` and reported a cell the program does
        not have.  The rename control below is byte-identical but for the
        name, so the warning was a property of the spelling alone.
        """
        warnings = _warnings("""
private fn get(@Int -> @Int)
  requires(true) ensures(@Int.result == @Int.0 + 1) effects(pure)
{ @Int.0 + 1 }

public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<Async>)
{
  let @Future<Int> = async(get(3));
  await(@Future<Int>.0)
}
""")
        assert not any(w.error_code == "W002" for w in warnings), [
            w.description for w in warnings
        ]

    def test_async_over_pure_helper_under_another_name_does_not_warn(
        self,
    ) -> None:
        """The rename control: `gett` was clean before the fix and after."""
        warnings = _warnings("""
private fn gett(@Int -> @Int)
  requires(true) ensures(@Int.result == @Int.0 + 1) effects(pure)
{ @Int.0 + 1 }

public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<Async>)
{
  let @Future<Int> = async(gett(3));
  await(@Future<Int>.0)
}
""")
        assert not any(w.error_code == "W002" for w in warnings), warnings

    def test_async_over_effectful_user_get_still_warns(self) -> None:
        """The other direction: a user `fn get` performing IO, under a row
        naming `Http` first.

        pre_fix: NO warning at all.  Op-first resolution bound the name to
        `Http.get`, which IS in the commutative whitelist, so the walk
        concluded the argument commutes and withheld the warning the
        program is owed — the silent direction, and the reason this pair
        needs the rename control below rather than the value alone.
        """
        warnings = _warnings("""
private fn get(@Int -> @Int)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("side effect");
  @Int.0 + 1
}

public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<Http, IO, Async>)
{
  let @Future<Int> = async(get(3));
  await(@Future<Int>.0)
}
""")
        w002 = [w for w in warnings if w.error_code == "W002"]
        assert w002, f"expected W002, got: {[w.error_code for w in warnings]}"
        # EXACTNESS, not membership: the row attributed to the argument is
        # the user declaration's own `<IO>` and nothing unioned into it.  A
        # partial fix that added the shadowed operation's parent effect to
        # the walk's answer reports the union here.  (`Http` in particular
        # is invisible in this clause — it is IN the commutative set, so it
        # is subtracted before the message is built; the whole-description
        # negative `"Http" not in description` is therefore both untrue,
        # since every W002 names the set as `(Http)`, and blind to the
        # union it would be asserting against.)
        performs = w002[0].description.split(" effects,")[0]
        assert performs.endswith("performs IO"), w002[0].description

    def test_async_over_effectful_helper_under_another_name_warns(
        self,
    ) -> None:
        """The rename control for the withheld direction: `fetch` warned
        before the fix, so the difference is the name and nothing else."""
        warnings = _warnings("""
private fn fetch(@Int -> @Int)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("side effect");
  @Int.0 + 1
}

public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<Http, IO, Async>)
{
  let @Future<Int> = async(fetch(3));
  await(@Future<Int>.0)
}
""")
        w002 = [w for w in warnings if w.error_code == "W002"]
        assert w002, f"expected W002, got: {[w.error_code for w in warnings]}"
        assert "IO" in w002[0].description, w002[0].description

    def test_async_over_a_real_state_op_still_warns(self) -> None:
        """The control that keeps the fix from degenerating into "never
        report State": an UNSHADOWED bare `get(())` under a `State<Int>` row
        is the operation, and still warns.  Without this, deleting the
        op lookup entirely would pass every case above.
        """
        warnings = _warnings("""
public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<State<Int>, Async>)
{
  let @Future<Int> = async(get(()));
  await(@Future<Int>.0)
}
""")
        w002 = [w for w in warnings if w.error_code == "W002"]
        assert w002, f"expected W002, got: {[w.error_code for w in warnings]}"
        assert "State" in w002[0].description, w002[0].description


# =====================================================================
# Coverage: control.py — handler type-checking
# =====================================================================

class TestHandlerCoverage:
    """Cover missed lines in handler type-checking."""

    # --- Lines 359, 363-368: unknown effect in handler ---

    def test_handle_unknown_effect(self) -> None:
        """Handler with unknown effect returns UnknownType (lines 363-368)."""
        diags = _check("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[NoSuchEffect] {
    some_op(@Int) -> { resume(()) }
  } in {
    42
  }
}
""")
        # Should produce a diagnostic mentioning the unknown effect
        assert any(
            "NoSuchEffect" in d.description for d in diags
        ), f"Expected diagnostic mentioning 'NoSuchEffect', got: {[d.description for d in diags]}"

    # --- Lines 400-406: unknown operation in handler clause ---

    def test_handle_unknown_operation(self) -> None:
        """Handler clause for non-existent operation produces E332 (lines 400-406)."""
        _check_err("""
effect Logger {
  op log(String -> Unit);
}

private fn foo(@Unit -> @Unit)
  requires(true) ensures(true) effects(pure)
{
  handle[Logger] {
    nonexistent(@String) -> { resume(()) }
  } in {
    Logger.log("hi")
  }
}
""", "has no operation")

    # --- Line 470: restore saved_resume (when resume was previously bound) ---

    def test_nested_handlers_resume_restore(self) -> None:
        """Nested handlers restore outer resume binding (line 470): the
        outer clause's `resume(inner_op(()))` resolves after the inner
        clauses were checked.  Both handlers are for user-declared effects,
        which no handler lowers (E340), and that is the only refusal: a
        resume left unrestored would add its own."""
        errs = _check_err("""
effect Inner {
  op inner_op(Unit -> Int);
}

effect Outer {
  op outer_op(Unit -> Int);
}

private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[Outer] {
    outer_op(@Unit) -> {
      handle[Inner] {
        inner_op(@Unit) -> { resume(0) }
      } in {
        resume(inner_op(()))
      }
    }
  } in {
    outer_op(())
  }
}
""", "cannot lower a handler")
        assert [e.error_code for e in errs] == ["E340", "E340"], errs

    # --- Lines 484-485: ConcreteEffectRow merging ---

    def test_handler_merges_effect_rows(self) -> None:
        """Handler body adds effect to existing ConcreteEffectRow (lines 484-485)."""
        _check_ok("""
private fn foo(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    State.put(1);
    IO.print("also IO");
    ()
  }
}
""")

    def test_handler_state_init_type_mismatch(self) -> None:
        """Handler state initial value type doesn't match declared type (E331)."""
        errs = _check_err("""
private fn foo(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[State<Int>](@Int = "wrong") {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    get(())
  }
}
""", "Handler state initial value")
        assert any(e.error_code == "E331" for e in errs)


class TestHttpServerEffect305:
    """#305: <HttpServer> is a built-in marker effect (no operations —
    the accept loop lives in the host `vera serve` driver), and
    Request / Response are built-in prelude ADTs so a handler is an
    ordinary total, contract-checked function:

        public fn handle(@Request -> @Response) effects(<HttpServer>)
    """

    def test_httpserver_effect_row_accepted(self) -> None:
        _check_clean("""
public fn tick(@Int -> @Int)
  requires(true) ensures(true) effects(<HttpServer>)
{ @Int.0 + 1 }
""")

    def test_request_response_prelude_types(self) -> None:
        """Request/Response are prelude ADTs: fields destructure by
        match, Response constructs directly."""
        _check_clean("""
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) ->
      Response(200, map_new(), @String.0)
  }
}
""")

    def test_httpserver_composes_with_state(self) -> None:
        _check_clean("""
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer, State<Int>>)
{
  put(get(()) + 1);
  Response(200, map_new(), "ok")
}
""")

    def test_response_status_contract_verifies(self) -> None:
        """The headline #305 property: a status-range postcondition on a
        handler is an ordinary contract."""
        _check_clean("""
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{ Response(204, map_new(), "") }
""")

    def test_httpserver_in_effect_registry(self) -> None:
        """HttpServer is a REGISTERED built-in marker effect (not merely
        a tolerated unknown row entry) — `vera effects` must list it."""
        from vera.environment import TypeEnv

        env = TypeEnv()
        info = env.effects.get("HttpServer")
        assert info is not None, "HttpServer missing from the effect registry"
        assert info.operations == {}, "HttpServer must be a marker effect"


class TestBareEffectOpRoutable1148:
    """#1148: a BARE (unqualified) effect-op call is codegen-routable only for
    State/Exn (get/put/throw) or when handled by an enclosing `handle` block.
    Every other bare op call (IO/DB/Http/Inference/Random and user effects)
    failed `vera compile` with a confusing "Function 'op' is not defined"; the
    checker now rejects it (E217) at check time.  Qualified `Effect.op(...)`,
    State/Exn bare ops, and handled bare ops stay accepted."""

    def test_bare_unhandled_host_op_rejected(self) -> None:
        _check_err("""
public fn run(-> @Unit) requires(true) ensures(true) effects(<IO>)
{ print("hi") }
""", "must be called qualified")

    def test_bare_unhandled_user_op_rejected(self) -> None:
        _check_err("""
effect Foo { op bar(Unit -> Unit); }
public fn run(-> @Unit) requires(true) ensures(true) effects(<Foo>)
{ bar(()) }
""", "must be called qualified")

    def test_qualified_host_op_accepted(self) -> None:
        _check_ok("""
public fn run(-> @Unit) requires(true) ensures(true) effects(<IO>)
{ IO.print("hi") }
""")

    def test_bare_op_handled_by_enclosing_handle_accepted(self) -> None:
        """No E217 for a bare op its enclosing handler handles.  The handler
        is for a user-declared effect, which no handler lowers (E340), and
        that is the only refusal."""
        errs = _check_err("""
effect Foo { op bar(Unit -> Int); }
private fn run(@Unit -> @Int) requires(true) ensures(true) effects(pure)
{ handle[Foo] { bar(@Unit) -> { resume(0) } } in { bar(()) } }
""", "cannot lower a handler for Foo")
        assert [e.error_code for e in errs] == ["E340"], errs

    def test_bare_state_ops_accepted_unhandled(self) -> None:
        # Clause 1: State (and Exn) bare ops reach the module's cell or tag even without an
        # enclosing handle — get/put/throw must stay accepted, or the fix would
        # break every State helper (e.g. maximum_syntax's increment helper).
        _check_ok("""
public fn counter(-> @Int)
  requires(true) ensures(true) effects(<State<Int>>)
{ put(get(()) + 1); get(()) }
""")

    def test_bare_exn_throw_accepted_unhandled(self) -> None:
        # The Exn side of clause 1: bare `throw` routes to a host tag, so it
        # stays accepted with no enclosing handle — the fix must not over-reject.
        _check_ok("""
public fn boom(-> @Int)
  requires(true) ensures(true) effects(<Exn<String>>)
{ throw("kaboom") }
""")

    def test_state_named_shadow_rejected_at_source(self) -> None:
        # #1147 adversarial workflow: the State/Exn carve-out keyed on the
        # effect NAME only, but codegen bare-routes ONLY get/put (State) and
        # throw (Exn) — not an arbitrary op of an effect that merely happens to
        # be named State.  A user `effect State<T> { op sneak(...) }` called
        # bare passed check and hard-failed compile; the carve-out was narrowed
        # to key on the op NAME too, and #1149 then closed the shadow at its
        # source — the redeclaration itself is E152.  The op-name keying stays
        # in vera/checker/calls.py as defence in depth behind that gate.
        errs = _errors("""
effect State<T> {
  op sneak(Int -> Unit);
}
public fn f(@Unit -> @Int)
  requires(true) ensures(true) effects(<State<Int>>)
{ sneak(5); 0 }
""")
        assert "E152" in [e.error_code for e in errs], \
            [(e.error_code, e.description) for e in errs]

    def test_exn_named_shadow_rejected_at_source(self) -> None:
        # Sibling of the State case: a user `effect Exn<E>` block is likewise
        # rejected at its source (E152, #1149).
        errs = _errors("""
effect Exn<E> {
  op boom(Int -> Unit);
}
public fn f(@Unit -> @Int)
  requires(true) ensures(true) effects(<Exn<String>>)
{ boom(5); 0 }
""")
        assert "E152" in [e.error_code for e in errs], \
            [(e.error_code, e.description) for e in errs]


# =====================================================================
# Built-in effect redeclaration (E152) — #1149 one-canonical-form
# =====================================================================

class TestBuiltinEffectRedeclaration1149:
    """#1149: an ``effect <BuiltinName> { ... }`` block is rejected (E152).

    A built-in host effect (``IO`` / ``DB`` / ``Http`` / ``State`` / ``Exn``
    / ...) is registered by the compiler and lowered by codegen to a fixed
    host import keyed on the *qualifier name*.  A user block redeclaring one
    was honoured by the checker but ignored by codegen, so a **divergent**
    redeclaration (wrong arity/types) passed both ``vera check`` and
    ``vera compile`` and then trapped at ``vera run`` with structurally
    invalid WASM.  Vera now forbids the block outright (spec §0.2 design
    goal 3, one canonical form) — the operations are available automatically
    with ``effects(<Name>)``.
    """

    @staticmethod
    def _codes(diags: list[Diagnostic]) -> list[str]:
        return [d.error_code or "" for d in diags]

    def test_divergent_io_redeclaration_rejected(self) -> None:
        """The #1149 repro: `print` declared with two params, not one.

        Previously check-clean *and* compile-clean, then a WASM trap.
        """
        errs = _errors("""
effect IO {
  op print(String, String -> Unit);
}
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print("a", "b") }
""")
        assert "E152" in self._codes(errs), self._codes(errs)

    def test_faithful_io_redeclaration_rejected(self) -> None:
        """Strict: even a redeclaration that MATCHES the built-in is an error.

        The rule is one canonical form, not signature agreement — a faithful
        block is a second textual spelling of the same program.
        """
        errs = _errors("""
effect IO {
  op print(String -> Unit);
}
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print("hi") }
""")
        assert "E152" in self._codes(errs), self._codes(errs)

    def test_partial_io_redeclaration_rejected(self) -> None:
        """A block declaring an op the built-in does not have is still an error.

        The rule is name-keyed: it does not compare operation sets, so a block
        that only *adds* to the built-in is rejected like any other.  (An
        entirely empty `effect IO {}` is unreachable — the grammar requires at
        least one `op_decl`, so it is a parse error, not an E152.)
        """
        errs = _errors("""
effect IO {
  op shout(String -> Unit);
}
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print("hi") }
""")
        assert "E152" in self._codes(errs), self._codes(errs)

    def test_exn_redeclaration_rejected(self) -> None:
        """`Exn<E>` is gated like any other built-in effect.

        It was recognised only by codegen (``handle[Exn<E>]``) and was absent
        from ``TypeEnv.effects``, so the idiomatic
        `effect Exn<E> { op throw(E -> Never); }` block was the only way to
        bring `throw` and `handle` into scope.  #1149 registers it, which is
        what makes forbidding the block possible: this pins that both halves
        landed — the block is rejected, and (see
        ``test_exn_needs_no_declaration``) the effect still works without it.
        """
        errs = _errors("""
effect Exn<E> {
  op throw(E -> Never);
}
public fn boom(-> @Int)
  requires(true) ensures(true) effects(<Exn<String>>)
{ throw("kaboom") }
""")
        assert "E152" in self._codes(errs), self._codes(errs)

    def test_exn_needs_no_declaration(self) -> None:
        """The other half of #1149's Exn change: `throw` and `handle[Exn<E>]`
        are in scope with no `effect Exn<E>` block.

        Without the registry entry this is `E330 Unknown effect 'Exn' in
        handler` — so forbidding the block without registering the effect
        would have made `Exn<E>` unusable.
        """
        _check_ok("""
private fn safe_div(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  handle[Exn<Int>] { throw(@Int) -> { 0 - 1 } } in {
    if @Int.1 == 0 then { throw(0 - 1) } else { @Int.0 / @Int.1 }
  }
}
""")

    def test_user_named_effect_still_accepted(self) -> None:
        """A non-built-in effect name is untouched — this gate is name-keyed.
        The declaration checks; the only error is the row naming it (E340,
        #1681), never E152."""
        errs = _errors("""
effect Foo {
  op bar(String -> Unit);
}
private fn use_foo(@String -> @Unit)
  requires(true) ensures(true) effects(<Foo>)
{ Foo.bar(@String.0) }
""")
        assert [e.error_code for e in errs] == ["E340"], [
            (e.error_code, e.description) for e in errs]

    def test_builtin_stays_canonical_after_rejection(self) -> None:
        """The rejected block is not registered, so the built-in stays in scope.

        A divergent redeclaration must not cascade bogus arity errors onto the
        call sites: E152 is the *only* diagnostic a faithful use produces.
        """
        errs = _errors("""
effect IO {
  op print(String, String -> Unit);
}
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print("hi") }
""")
        assert self._codes(errs) == ["E152"], self._codes(errs)

    def test_every_builtin_effect_name_rejected(self) -> None:
        """Every name the effect registry reports is gated — no hand-list.

        Parametrised over the live registry so a future built-in effect is
        covered the moment it is registered.
        """
        from vera.checker.registration import builtin_effect_names

        for name in sorted(builtin_effect_names()):
            errs = _errors(f"effect {name} {{\n  op noop(Unit -> Unit);\n}}\n")
            assert "E152" in self._codes(errs), (name, self._codes(errs))

    def test_gate_matches_the_published_effect_registry(self) -> None:
        """Differential: the gate's name set == what ``vera effects`` publishes.

        A unit test of the gate alone cannot catch the gate and the registry
        drifting apart — run both sides and compare.
        """
        from vera.checker.registration import builtin_effect_names
        from vera.introspect import effects_payload

        items = effects_payload()["items"]
        assert isinstance(items, list)
        published = {
            str(i["name"]) for i in items
            if isinstance(i, dict) and i.get("kind") == "effect"
        }
        assert builtin_effect_names() == published

    def test_diagnostic_carries_full_fields(self) -> None:
        """E152 carries rationale/fix/spec_ref, and the fix names the remedy."""
        errs = _errors("effect IO {\n  op print(String -> Unit);\n}\n")
        diag = next(e for e in errs if e.error_code == "E152")
        assert diag.rationale
        assert diag.fix
        assert diag.spec_ref
        assert "delete" in diag.fix.lower()
        assert "effects(<IO>)" in diag.fix
