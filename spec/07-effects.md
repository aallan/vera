# Chapter 7: Effects

## 7.1 Overview

Vera is pure by default. Functions that interact with the outside world, mutate state, throw exceptions, or perform any operation beyond pure computation must declare these **effects** in their type signature.

The effect system is based on algebraic effects with row polymorphism, inspired by Koka. Effects are:

1. **Declared**: each effect defines a set of operations.
2. **Typed**: function signatures include an effect row listing all effects the function may perform.
3. **Handled**: effects are discharged by handlers that provide implementations for each operation.
4. **Composable**: effect rows combine naturally when functions are composed.

## 7.2 Effect Declarations

An effect is a named set of operations:

```vera
effect Store<T> {
  op fetch(Unit -> T);
  op stash(T -> Unit);
}
```

```vera
effect Fail<E> {
  op abort(E -> Never);
}
```

```vera
effect Logger {
  op log(String -> Unit);
}
```

```vera
effect Choice {
  op choose(Bool -> Bool);
}
```

Rules:

1. Effect names MUST begin with an uppercase letter.
2. Effects may be parameterised by type variables.
3. Each operation has a typed signature: parameter types and return type.
4. Operations implicitly have access to the `resume` continuation (see Section 7.5).
5. A declaration MUST NOT name a built-in effect (Section 7.7): `effect IO { ... }`, `effect Exn<E> { ... }`, `effect DB { ... }`, and every other built-in name are compile errors (`E152`). The built-in operations are in scope automatically for any function whose effect row names the effect.
6. A user-declared effect is a declaration only. The reference implementation lowers the built-in effects' operations, and a handler only for `State<T>` and `Exn<E>` (Section 7.5), so nothing implements a user-declared effect's operations: an effect row that names one, in a function's signature, a closure's or a function type's, is a checker error (`E340`), reported at the row entry, and so is a qualified call of one of its operations under a row that does not name it, reported at the call (a bare call outside a `handle` block is `E217`, Section 7.4); the declaration itself checks.

## 7.3 Effect Rows

A function's effect declaration specifies an **effect row**: the sequence of effects it is written with. Row *containment* compares rows by set equality (§7.3.2), so two rows listing the same effects in different orders permit exactly the same callees; the written order is nonetheless meaningful, and resolves which effect a bare operation name belongs to (§7.4, §7.3.3).

<!-- vera:template name="effect-rows" sample="effects(pure)"
private fn example(@Tuple<
Unit
, fn(Int -> Int) $line
> -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
  ()
}
-->

<!-- vera:in template="effect-rows" -->
```vera
effects(pure)                        -- no effects (empty row)
effects(<IO>)                        -- may perform IO
effects(<IO, State<Int>>)            -- may perform IO and use Int state
effects(<Exn<String>, IO>)           -- may throw String errors and perform IO
```

Each entry of a row is a built-in effect (Section 7.7) or, in a function type's row, an effect row variable (Section 7.6.1), and `State` and `Exn` carry their one type argument, which types the cell and the payload. A row naming a user-declared effect (Section 7.2, rule 6), `State` or `Exn` without a type argument, or, in a function's own row, a row variable, is a checker error (`E340`), reported at the entry.

### 7.3.1 Syntax

- `pure` is a keyword denoting the empty effect row.
- `<Effect1, Effect2, ...>` is an effect row with named effects.
- `<E>` where `E` is a type variable is a polymorphic effect row.
- `<IO, E>` is an effect row containing `IO` plus whatever `E` resolves to.

Each name in an effect row must resolve where it is written: to a built-in effect (§7.7), an effect declared in the same module, or an effect type variable of the enclosing `forall`. A declaration further down the file is in scope. Any other name is a compile error (`E338`), reported where it is written, and so is every qualified reference `M.E`: an effect declaration takes a single unqualified name and is module-local (§8.4.1), so a qualified reference names no effect. To perform an effect another module declares, a module declares its own copy of it.

### 7.3.2 Effect Row Ordering

Set equality governs effect *containment*: `<IO, State<Int>>` and `<State<Int>, IO>` permit exactly the same callees, so for the purposes of §7.8 they are the same effect row.

Containment is all that set equality governs. The order a row is **written** in is meaningful and is preserved: it resolves a bare operation name that more than one effect in the row declares (§7.4), and it selects among two instantiations of one effect (§7.3.3). The formatter therefore does not reorder a row; there is no alphabetical canonical form for effect rows, and imposing one would change what a program means.

### 7.3.3 Duplicate Effects

The same effect with different type parameters may appear multiple times:

<!-- vera:template name="effect-row" sample="effects(pure)"
private fn example(@Unit -> @Unit)
  requires(true)
  ensures(true)
$fence
{
  ()
}
-->

<!-- vera:in template="effect-row" -->
```vera
effects(<State<Int>, State<Bool>>)
```

This means the function uses two independent state cells: one `Int` and one `Bool`.

The cells being independent, a form that names one names it by its type argument: `old(State<Int>)` and `new(State<Int>)` (§7.9.2) both read the `Int` cell whatever else the row declares, and their `State<Bool>` counterparts the `Bool` one. Only a *bare* operation call, which names no type argument, falls back on the written order of the row (§7.3.2).

The same effect with the same type parameters MUST NOT appear twice (it would be redundant).

## 7.4 Performing Effects

Within a function that declares an effect, operations are called like regular functions:

<!-- vera:run fn="main" stdout="42" -->
```vera
private fn increment(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<State<Int>>)
{
  let @Int = get(());
  put(@Int.0 + 1);
  ()
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 41) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    increment(());
    get(())
  }
}
```

<!-- vera:run fn="hello" stdout="hello, world" -->
```vera
public fn hello(-> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print("hello, world")
}
```

Effect operations are resolved by the effect declared in the function's effect row. An operation performed where the row in force does not name its effect, at any instance of it, is refused as a call to a function is (§7.8): a checker error at the call (`E125`), or at the function when its row is `effects(pure)` (`E122`), and in a contract predicate, which must be pure whatever the row names, at the call (`E187`, Section 7.9.1); the row in force in a handler's body is the row around it with the handled effect added, and in a closure's body the closure's own row, which a handler around the closure does not extend. If `get` appears in a function with `effects(<State<Int>>)`, it refers to the `get` operation of `State<Int>`.

**Declarations first.** A bare name is resolved as an operation only when no *function declaration* of that name is in scope. A program declaring `fn get` owns every bare `get(...)` in that declaration's scope (including inside a `handle[State<T>]` body, which is not an exception), and the resolution order below never runs for it. Operation names are not reserved, so this is the ordinary shadowing rule rather than a special case, and it is a property of the call site's scope alone. The qualified spelling is unaffected: `State.get(())` names the effect, so no declaration can shadow it, and it is how a program that declares `fn get` still reaches the cell.

**Resolution order.** More than one effect in scope may declare the same operation name: the built-in `State` and `Http` both declare `get`. A bare operation name binds to the **first** effect that declares it in this order: the innermost enclosing `handle[E]` (§7.5), then each enclosing handler outwards, then the function's declared effect row **in the order the row is written**, and finally the **registered** effects in registration order: the built-ins first, then any user `effect` declaration in source order. So `effects(<State<Int>, Http>)` binds a bare `get` to `State`, `effects(<Http, State<Int>>)` binds it to `Http`, and a `handle[State<Int>]` around the call binds it to `State` whatever the row says. Every step of that list is an ordered sequence, so the binding is a property of the program text alone, never of the order an implementation happens to enumerate the row's members.

**Bare operation calls and routing (`E217`).** A bare (unqualified) operation name is only well-formed when the compiler can route it to a concrete implementation. The built-in `State` and `Exn` operations (`get`, `put`, `throw`) are always routable (`get` and `put` read and write the cell's global, and `throw` throws the payload's tag), so they may be called bare, as in `increment` above. Every other built-in operation (those of `IO`, `DB`, `Http`, `Inference` and `Random`) is routable bare only inside a `handle[E]` block for its effect `E` (§7.5); outside such a block it has no bare route and MUST be called qualified as `E.op(...)`, the way `hello` calls `IO.print`. Calling one of these operations bare with no enclosing handler is a compile-time error (`E217`), reported by the checker so the backend never receives an operation it cannot lower. A user-declared effect's operation has no route at all (Section 7.2, rule 6): a call of one is `E217` bare and `E340` qualified.

**Effect ordering.** Effect operations execute in program order.  The one sanctioned relaxation is `async(e)` (§9.5.4): when `e`'s effect row is commutative (its operations' completions cannot be observably reordered against any other effect in the program), an implementation MAY overlap `e`'s execution with subsequent computation, resolving at the corresponding `await`.  Effects outside that whitelist retain strict program order; the checker warns (`W002`) where this forces eager evaluation, so verified sequential semantics hold for every Tier-1 claim.

### 7.4.1 Ambiguous Operations

If two effects in scope define an operation with the same name, the call is ambiguous to a reader and SHOULD be qualified. The compiler does not reject the bare form *for ambiguity*: it binds by the resolution order in §7.4, and qualifying says which effect is meant without depending on that order. The binding it picks must still be well-formed on its own terms. A bare call that resolves to an operation with no bare route is `E217` (§7.4), and one whose signature does not fit the call site is an ordinary type error, so "not rejected for ambiguity" is not "always accepted".

<!-- vera:skip-parse category="FRAGMENT" reason="anonymous fn body" -->
```vera
fn(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<State<Int>, Http>)
{
  let @Result<String, String> = Http.get("https://example.com");  -- qualified: Http's get
  State.get(())                                                    -- qualified: State<Int>'s get
}
```

## 7.5 Effect Handlers

An effect handler provides implementations for an effect's operations and discharges the effect from the type:

<!-- vera:template name="handled" sample="0"
private fn example(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="handled" -->
```vera
handle[State<Int>](@Int = 0) {
  get(@Unit) -> { resume(@Int.0) },
  put(@Int) -> { resume(()) }
} in {
  put(get(()) + 1);
  get(())
}
```

> **Status: Partially implemented.** Code generation compiles handlers only for `State<T>` and `Exn<E>`, and a handler for any other effect, a user-declared one included, is refused at check where it is written (E340). Handlers for the other effects are tracked in [#370](https://github.com/aallan/vera/issues/370).

### 7.5.1 Handler Syntax

<!-- vera:skip-parse category="ILLUSTRATIVE" code="E005" reason="a handler's form, with placeholder names" -->
```vera
handle[EffectName<TypeArgs>](initial_state) {
  operation1(params) -> { handler_body1 },
  operation2(params) -> { handler_body2 }
} in {
  handled_body
}
```

Components:

- `[EffectName<TypeArgs>]`: the effect being handled
- `(initial_state)`: the initial value of the handler's state, `(@T = expr)`. A `handle[State<T>]` MUST give one: it is the first value of the cell. It is optional for a user-declared effect, and an `Exn<E>` handler has no state
- Operation clauses: one per operation in the effect, each providing an implementation as a block
- `resume(value)`: a built-in that continues execution of the handled body with a return value
- `in { ... }`: the body in which the effect is handled

The builtin parameterised effects take exactly one type argument at the handle: `handle[State]`, `handle[State<A, B>]`, and the `Exn` twins are checker errors (E337). The handler state is in scope as a `@T` slot **only inside the operation clauses**: for example `get(@Unit) -> { resume(@Int.0) }` reads the current `Int` state as `@Int.0`. Inside a clause the state slot holds the value **captured before the operation's intrinsic effect** (see §7.5.2): in a `put` clause, `@Int.0` is the state as it was *before* the store, and the put **argument** is `@Int.1` (operation parameters bind first, state last; most-recent wins). A handler **without** a state declaration, which only an effect other than `State` may have, binds no state slot: its clause scope holds only the operation parameters. An operation parameter is a binder: `throw(@T)` and `put(@T)` bind the value the operation is performed with at the type `T` the clause writes, and that value is held to it as a `let` binding's is (Chapter 4, Section 4.7): the operation's parameter type MUST be a subtype of `T` (Chapter 2, Section 2.8). An alias of the operation's type and a wider type bind it; a `@Nat` or refined parameter over an `Int` binds it and is checked where it binds (Chapter 11, Section 11.17); a parameter at any other type is a checker error (`E342`), and one at a function type the operation's fits only by a narrowing is `E190`. A clause declaring **fewer parameters than the operation** binds none of them: a patternless `put()` clause still stores its argument intrinsically, but the value has no name in the clause scope. Clause bodies resolve outer slot references against the **handler-declaration scope**, not the operation call site's; a binding the handled body makes before performing an operation is never visible to the clause. The **handled body reaches state only through the typed operations** `get(())` and `put(...)`; it has no state slot. A slot reference to the state type in the handled body (e.g. `@Int.0` where the only `Int` in scope would be the state) is a checker error (E130); state access there must go through `get(())`. A `get` clause's `@Unit` operation parameter is declaration-only, like every zero-size binding (§2.2.2): reading it (`@Unit.0`) is a checker error (E182).

For the builtin `State` effect the state declaration **is** the `State<T>` cell: its declared type must structurally equal the effect's `T` after alias resolution (for refined types, predicate included), or the handle is a checker error (E336). A type alias that resolves to `T` is accepted (including a refined alias on both sides, or two textually identical refinement declarations); a declaration that widens (`@Int` on `State<Nat>`), narrows (`@Nat` on `State<Int>`), or carries a refinement predicate the effect argument does not (or a different one) is rejected: verification obligations and runtime guards key off `T`, so a divergent declaration would be documentation the toolchain contradicts. Any refinement on the cell belongs in the `State<T>` argument itself **via a named refinement alias** (`type Small = { @Nat | ... }; handle[State<Small>](@Small = ...)`); a handler keys its cell by a type name, so an inline refinement literal as a handler's `State<T>` or `Exn<E>` argument is a checker error (E340). A user-declared effect's handler state is the handler's own accumulator and may take any type.

**No cell has a default value.** The first value of a `State<T>` cell is the one its handler gives, `handle[State<Int>](@Int = 0)`, for every `T`. A `handle[State<T>]` that gives none is a checker error (`E343`). A function whose effect row names `State<T>` leaves the cell to a handler around its call, so nothing outside the program runs it, whatever its visibility: a command, a host or an API that is asked to refuses it (`E914`, Chapter 12, Section 12.3.3). Run a function that calls it inside a handler.

**A cell holds one word.** A `State<T>` cell is one global of the module (Chapter 11, Section 11.7.2), and a global holds one WebAssembly value, so a cell whose value is a `(ptr, len)` pair (`String`, `Array<T>`, and a refinement or alias of either) or has no representation (`Unit`, `Never`) is a checker error (E340), in a handler and in a declared row alike. Scalar, compound, `data` and `Map` cells are lowered; a one-constructor wrapper makes any value one: `private data Text { T(String) }` and `State<Text>`. An `Exn<E>` payload is refused the same way when it has no representation; a pair payload is thrown, since the tag takes two words. A cell typed by a type parameter is lowered at most instantiations and is accepted at the generic; an instantiation at a type no cell can hold is a checker error at the call that chooses it (E607), as an `Exn<E>` payload instantiated at a type with no representation is (E612), and so is a handler whose declared state differs from its cell at the instantiation (E533). The message names the chain of instances from that call.

**Cell identity is the RESOLVED `T`, not the spelling.** `State<T>` is one effect instance per resolved `T`, so every spelling that resolves to the same type names the same cell, whether that type is scalar or composite, and whether the alias is plain or parameterised. A `handle[State<MaybeInt>]` under `type MaybeInt = Option<Int>` therefore handles a callee declaring `effects(<State<Option<Int>>>)`, and the two share one cell:

<!-- vera:run fn="run_stash" stdout="7" -->
```vera
type MaybeInt = Option<Int>;

private fn stash(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<State<Option<Int>>>)
{
  put(Some(7))
}

public fn run_stash(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<MaybeInt>](@MaybeInt = None) {
    get(@Unit) -> { resume(@MaybeInt.0) },
    put(@MaybeInt) -> { resume(()) }
  } in {
    stash(());
    option_unwrap_or(get(()), 0 - 1)
  }
}
```

`run_stash` returns `7`: `stash` writes to the cell the handler established. The same rule governs `Exn<E>` payloads: `Exn<Msg>` under `type Msg = String` catches a `throw` from a function declaring `effects(<Exn<String>>)`. Two cells are distinct exactly when their resolved types are (`State<Option<Int>>` and `State<Option<Bool>>` are two cells; a handler for one does not handle the other). A refinement is part of that resolved type, predicate included, exactly as it is for the state declaration a handler writes: under `type Pos = { @Int | @Int.0 > 0 }` and `type Neg = { @Int | @Int.0 < 0 }`, `State<Pos>`, `State<Neg>` and `State<Int>` are **three** cells, and a function declaring `effects(<State<Pos>>)` writes the `Pos` one wherever it is called from.

Resolved-type identity governs every type that resolves, function types included. Under `type F = fn(Int -> Int) effects(pure)` and `type G = fn(Int -> Int) effects(pure)`, `State<F>` and `State<G>` are one cell, and a composite that carries a function type follows the same rule: `State<Handler>` under `type Handler = Option<fn(Int -> Int) effects(pure)>` is the cell `State<Option<fn(Int -> Int) effects(pure)>>` names. Two function types that differ in a parameter, the result or the effects are two cells. Only a type expression that does **not resolve** is outside the rule (a removed alias, an alias applied at the wrong arity). It names no cell, and a program that declares one is refused before it runs.

### 7.5.2 Handler Semantics

When an effect operation is performed in the handled body:

1. Execution of the handled body is **suspended**.
2. Control transfers to the corresponding operation clause in the handler.
3. The handler may inspect the operation's arguments and the current state.
4. The handler calls `resume(value)` to continue the handled body, providing the return value of the operation.
5. Optionally, the handler overrides its state with `with @T = expr`.

For **`State<T>`** these steps have *intrinsic-hybrid* semantics: the operations carry their declared meaning independently of the clauses, and the clauses refine what the body observes.

- **Intrinsic effect first.** `put(x)` stores `x` into the state; `get` reads the state. This happens whether or not the clause transforms anything; the operations' declared meaning is not the clause's to redefine.
- **The clause body executes**, with the operation's parameters and the state in scope, and its `resume(value)` **is the operation's result** at the call site: a `get` clause that resumes `@Int.0 * 3` makes `get(())` return three times the stored state.  A `get` clause's `resume` argument is held to the cell's type `T`, and a narrowing into it (a refinement's predicate, a `Nat`'s sign) is checked at run time where the solver does not discharge it, as a write to the cell is.
- **The state slot is captured before the intrinsic effect.** In a `put` clause, `@T.0` is the state as it was *before* the store (`@T.1` is the argument being stored).
- **`with @T = expr` overrides the intrinsic store**, evaluated in the clause scope after the body. Because `@T.0` is the pre-store capture, `with @T = @T.0` means *keep the old state*: it undoes the `put`. A clause with no `with` leaves the intrinsic effect in place, so the canonical clauses (`get(@Unit) -> { resume(@T.0) }`, `put(@T) -> { resume(()) }`) are exact identity transforms.
- **`resume` is single-shot and tail-position** in a `State` clause: the clause body's tail expression is exactly one `resume(...)` (reached through a block's trailing expression or a single-arm `match`). To branch on the resumed value, branch *inside* the argument (`resume(if c then a else b)`); a `resume` per branch arm is not compilable (`resume` types as `Unit`, so the branch is a void block that cannot carry the op's result). A clause with a missing, repeated, non-tail or per-arm `resume`, or with a `resume` in its `with` expression, is a checker error (E340), whether or not an operation reaches it. Multi-shot resumption is not implemented (§7.5.3's `Choice` sketch).
- **Clause transforms do not cross a call boundary, and a clause never re-enters itself.** An operation performed inside a *called function* (one declaring `effects(<State<T>>)`) performs the **intrinsic** operation against the same dynamically-scoped state cell: the transforms and overrides of the handler that discharges the effect do not apply to it. Extracting a handled body's ops into a helper therefore changes what a transforming clause observes; keep transformed operations syntactically inside the `in { ... }` body. The same holds for a clause seen from inside itself: an operation written in a clause body never re-enters the clause it is written in. Which handler that operation *does* reach is the next rule.
- **A clause body belongs to the handler's DECLARATION scope, not to the body it refines.** This is one rule with two consequences. A slot reference in a clause body (or in its `with` expression) resolves against the scope where the `handle` expression is written, never against bindings the handled body made before performing the operation (§7.5.1). And a bare `get`/`put` written in a clause body is likewise an operation of the **enclosing** context (the next handler out, or the enclosing function's declared row), never of the handler whose clause it is. It is an operation *site of that enclosing context*, so if the enclosing handler declares a clause for the operation, that clause runs, exactly as it would for the same operation written directly in the enclosing handled body. With two nested handlers over **different** cell types, a bare `put` in the inner handler's clause body therefore writes the **outer** cell, through the outer handler's `put` clause where it has one; to refine the inner cell from its own clause, use `with @T = expr`, which is the clause's own state override. (That a clause cannot re-enter itself is the same rule seen from the other side, and it is what makes clause inlining terminate: each such operation resolves strictly further out.)
- **A clause-body operation cannot reach a same-family outer cell.** When such an operation resolves to a handler for the *same* `State<T>` (`handle[State<Int>]` nested inside `handle[State<Int>]`, or a `handle[State<T>]` written in a function that itself declares `effects(<State<T>>)`), the reference implementation cannot reach the outer cell from inside the inner handler: `get` and `put` address only the innermost cell of each family, which is the module's global for it, and the outer cell's value is in a local of the inner handler's function until that handler ends, so the operation would be routed outward while its cell stayed inward. That operation is a compile error (`E339`), reported where it is written, rather than lowered to hybrid semantics, at any distance, since the shadowing cell need not be the adjacent one: in an `Int`/`Nat`/`Int`/`Nat` nest whose clauses re-enter outward, the third level's clause routes to the second, whose cell the fourth's shadows. A cell named by a type parameter is the family of every cell its type can become at an instantiation (`State<T>` of `State<Int>` and of `State<U>`, `State<Option<T>>` of `State<Option<Int>>`, though never of `State<Int>`), and the check holds no instantiation set, so an operation that some instantiation would shadow is refused at the generic for all of them: a `handle[State<T>]` written inside a `handle[State<Int>]` is refused with `T` instantiated at `Bool` as well as at `Int`. Same-family nesting is otherwise supported: it is only a clause body that performs the operation that is refused, so two handlers over the same cell type whose clause bodies perform none of their own operations compile and run normally, and so does an operation written in the inner handler's *handled body*. Nest handlers over distinct cell types, or refine the inner cell with `with @T = expr`.
- **Outward re-entry is bounded.** Each clause-body operation that re-enters an enclosing handler's clause expands that clause again, so the lowered code grows exponentially with the depth of the re-entry. A chain of clause-body operations that re-enters more than eight enclosing clauses is also a compile error (`E339`).

The handler may also choose NOT to call `resume`, which aborts the handled body. This is how exceptions are implemented (`Exn` clauses run at the catch boundary and never resume).

**An `Exn` handler's value is its body's or its clause's.** A `throw` clause runs in place of the rest of the handled body and does not resume, so its value is the `handle` expression's, as a branch's value is its `if`'s: an `Exn` handler's type is the join of the handled body's type and each `throw` clause's, which meet as the two branches of an `if` do (Chapter 4, Section 4.8), so a `Nat` body and an `Int` clause make an `Int` handler. The type the handler is expected at reaches the handled body and each `throw` clause, as an `if`'s reaches its branches, so under a function that returns a `Result<Int, String>` a body of `Ok(1)` and a clause of `Ok(0)` make a handler of that type, though neither names the error type. A body that always throws has type `Never`, and the handler has its clause's type; a clause that throws again has type `Never`, and the handler has its body's. A clause whose type has no join with the body's is a checker error (`E341`), reported at the clause's value; where a value of the handler's type can be written without context, the fix writes one in its place. A `State` clause resumes, so its value goes back to the handled body, and a `State` handler has its body's type.

![Handler dispatch: an effect operation suspends the handled body, control transfers to the matching clause with the arguments and handler state in scope, resume(value) continues the body with that value and a with clause sets the state later operations see; omitting resume aborts the body. The reference compiler lowers handlers for State and Exn only (E340 for any other effect).](../assets/diagrams/effect-handlers.svg)

### 7.5.3 Examples

**State handler:**

```vera
private fn run_stateful(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    let @Int = get(());           -- returns 0 (initial state)
    put(@Int.0 + 10);             -- state becomes 10
    let @Int = get(());           -- returns 10
    @Int.0                        -- body evaluates to 10
  }
}
```

The result is `10`. The `handle` expression's type is the type of the handled body (`Int`). The enclosing function's effects are `pure` because the handler discharges `State<Int>`.

**Exception handler:**

```vera
private fn parse_or_throw(@String -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<String>>)
{
  match parse_int(@String.0) {
    Ok(@Int) -> @Int.0,
    Err(@String) -> throw(@String.0)
  }
}

private fn safe_parse(@String -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<String>] {
    throw(@String) -> { None }    -- do NOT resume; return None
  } in {
    Some(parse_or_throw(@String.0))
  }
}
```

The built-in `parse_int` is a pure function returning `Result<Int, String>` (Chapter 9); `parse_or_throw` converts its `Err` case into a `throw`. If `parse_or_throw` throws, the handler catches it and returns `None`. If parsing succeeds, the body evaluates to `Some(result)`.

When the handler does not call `resume`, the handled body is abandoned. The handler body's expression (`None`) becomes the value of the entire `handle` expression.

**Choice handler (non-determinism):**

<!-- vera:skip-check category="FUTURE" code="E330" reason="handle[Choice]: the Choice effect is a sketch, not declared, and multi-shot resume is not implemented" -->
```vera
private fn all_choices(@Unit -> @Array<Bool>)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Choice] {
    choose(@Bool) -> {
      let @Array<Bool> = resume(true);
      let @Array<Bool> = resume(false);
      array_concat(@Array<Bool>.1, @Array<Bool>.0)
    }
  } in {
    let @Bool = choose(true);
    [@Bool.0]
  }
}
```

The handler calls `resume` twice, once with `true` and once with `false`, and concatenates the results. The result is `[true, false]`.

This demonstrates that `resume` is a first-class continuation: it can be called zero, one, or multiple times.

## 7.6 Effect Polymorphism

Functions can be polymorphic over effects:

<!-- vera:skip-parse category="FRAGMENT" reason="fn(A -> B) in param position" -->
```vera
private forall<A, B, E> fn map_option(@Option<A>, fn(A -> B) effects(<E>) -> @Option<B>)
  requires(true)
  ensures(true)
  effects(<E>)
{
  match @Option<A>.0 {
    Some(@A) -> Some(apply_fn(@Fn.0, @A.0)),
    None -> None
  }
}
```

Stored function values are applied with `apply_fn` (Section 11.10.5). The effect variable `E` is unified at each call site. If the passed function is `pure`, then `option_map` is `pure`. If it has `effects(<IO>)`, then `option_map` has `effects(<IO>)`.

The reference implementation compiles a generic function once per instantiation of its types, never of its row, so a function's own row naming a row variable is a checker error (`E340`), reported at the entry: `option_map`'s `effects(<E>)` is refused, and its parameter's `fn(A -> B) effects(<E>)` checks and compiles.

### 7.6.1 Effect Row Variables

Effect row variables can appear alongside concrete effects:

<!-- vera:skip-parse category="FRAGMENT" reason="fn(Unit -> A) in param position" -->
```vera
private forall<A, E> fn with_logging(fn(Unit -> A) effects(<E>) -> @A)
  requires(true)
  ensures(true)
  effects(<IO, E>)
{
  IO.print("Starting computation");
  let @A = apply_fn(@Fn.0, ());
  IO.print("Finished computation");
  @A.0
}
```

This function always performs `IO` (for the logging), plus whatever effects `E` the argument function has. In the reference implementation its own row `<IO, E>` is a checker error (`E340`) at `E`, and the parameter's `fn(Unit -> A) effects(<E>)` checks.

## 7.7 Built-in Effects

A built-in effect is one the compiler registers: every effect in this section, and those documented in Chapter 9, Section 9.5. Its operations are in scope for any function whose effect row names it, and no declaration brings them there, so a user `effect <Name> { ... }` block redeclaring a built-in name is a compile error (`E152`), whatever operations the block lists. The rule is stated once here for the whole set rather than repeated per effect; `vera effects --json` enumerates the registered names, and Chapter 9, Section 9.5.1 gives the rationale. A marker effect with no operations (`Diverge`, `HttpServer`, `Async`) is covered by the same rule: having nothing to declare does not make the block legal.

**Design note.** An alternative implementation targeting memory-constrained environments may wish to introduce an `Alloc` marker effect to distinguish allocating from non-allocating functions. The reference implementation omits this because WASM's managed linear memory makes allocation-tracking uninformative at the type level: nearly every non-trivial function allocates, so the effect would carry little signal.

### 7.7.1 `IO`

The `IO` effect is built-in and provides these operations for interacting with the outside world:

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `print` | `String -> Unit` | Write a UTF-8 string to stdout |
| `read_line` | `Unit -> Result<String, String>` | Read a line from stdin, without its `\n`; `Err("EOF")` at end of input; defined in the library over `read_stdin_byte` (Chapter 9, Section 9.5.1) |
| `read_char` | `Unit -> Result<String, String>` | Read one character from stdin; `Err("EOF")` at end of input; defined in the library over `read_key_byte` (Chapter 9, Section 9.5.1) |
| `read_stdin_byte` | `Unit -> Result<Byte, String>` | Read the next byte of stdin; `Err("EOF")` at end of input |
| `read_key_byte` | `Unit -> Result<Byte, String>` | Read the next byte of stdin as a key: cbreak mode on a Unix terminal; `Err("EOF")` at end of input |
| `read_file` | `String -> Result<String, String>` | Read entire file as UTF-8, `Err` for bytes that are not; defined in the library over `read_bytes` (Chapter 9, Section 9.5.1) |
| `write_file` | `String, String -> Result<Unit, String>` | Write a string's bytes to file; defined in the library over `write_bytes` (Chapter 9, Section 9.5.1) |
| `read_bytes` | `String -> Result<Array<Byte>, String>` | Read entire file as its bytes, unchanged |
| `write_bytes` | `String, Array<Byte> -> Result<Unit, String>` | Write bytes to file, unchanged |
| `args` | `Unit -> Array<String>` | Get command-line arguments |
| `exit` | `Int -> Never` | Exit process with a status from 0 to 255; `requires(0 <= @Int.0 && @Int.0 <= 255)` |
| `get_env` | `String -> Option<String>` | Look up environment variable |
| `sleep` | `Nat -> Unit` | Pause execution for N milliseconds |
| `time` | `Unit -> Nat` | Current Unix time in milliseconds |
| `stderr` | `String -> Unit` | Write a UTF-8 string to stderr |

IO operations are performed by the host runtime, except an operation the standard library defines over others, which is a function compiled into the module (Chapter 9, Section 9.1.2; Chapter 12, Section 12.4.1). `IO` is built-in: the operations are available automatically when `effects(<IO>)` is specified, and an `effect IO { ... }` declaration is a compile error (`E152`). See Chapter 9, Section 9.5.1 for detailed documentation and examples.

### 7.7.2 `Exn<E>`

Exception effect, parameterised by the thrown type.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `throw` | `E -> Never` | Abandon the computation with an error value; never resumes |

Like `IO`, `Exn<E>` is built-in: no `effect Exn<E> { ... }` declaration is needed (and one is `E152`). Functions that throw declare the thrown type in their effect row: `effects(<Exn<String>>)`.

### 7.7.3 `Diverge`

The `Diverge` effect has no operations. Declaring `effects(<Diverge>)` means the function may not terminate. Functions without `Diverge` in their effect row MUST be proven to terminate (via `decreases` clauses on recursion); a recursive function with neither is rejected with `E137` (Chapter 5, Section 5.6).

A function that declares `Diverge` needs no `decreases` clause, and compiles like any other; it has a termination guard only if it also declares `decreases`. `Diverge` propagates like any effect: a function that calls one declaring `Diverge` must declare it too (`E125`), so a program whose `main` reaches an unbounded loop declares `effects(<Diverge, IO>)` on `main`. It is the row for a loop with no bound, such as a server or a read-eval loop; a loop that counts to a bound takes a measure instead.

### 7.7.4 `Random`

The `Random` effect models non-deterministic value generation. Functions that draw random values must declare `effects(<Random>)`, making the non-determinism visible in the type signature so callers can audit which functions can produce different outputs across calls.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `random_bits` | `Unit -> Int` | 64 random bits, as the `Int` they are: any `Int`, each as likely as every other |
| `random_int` | `Int, Int -> Int` | An integer drawn uniformly from the inclusive range `[low, high]`, as Chapter 12, Section 12.4.5.2 states; `requires(@Int.1 <= @Int.0)`, that is `low <= high` |
| `random_float` | `Unit -> Float64` | A multiple of `2^-53` drawn uniformly from `[0.0, 1.0)` |
| `random_bool` | `Unit -> Bool` | A coin flip |

A host implements `random_bits` alone. The other three are defined over it in the standard library (Chapter 9, Section 9.1.2), so what value some bits make is decided in the compiled module and is the same on every host. Chapter 12, Section 12.4.5 states the algorithm of each. `random_int` is a callee like any other: a call owes its precondition, which is proved, refused (`E501`) or checked at run time (`E532`) as Chapter 6, Section 6.4.2 says.

Like `IO`, `Random` is built-in: no `effect Random { ... }` declaration is needed (and one is `E152`). Random results are unconstrained in Z3: the verifier assumes nothing of one, not even that `random_int` is between its bounds, so a contract that depends on a random value falls to runtime checking. No determinism or seeding API is offered; handler-based seeding via `handle[Random]` is not supported.

### 7.7.5 `HttpServer`

The `HttpServer` effect has no operations; it is a marker ([#305](https://github.com/aallan/vera/issues/305)).  Declaring `effects(<HttpServer>)` marks a function as an HTTP request handler: a **total**, contract-checked function `handle(Request -> Response)` (§9.5.6).  The accept loop lives in the host `vera serve` driver, not in the program, so handlers do not need `Diverge`; termination-checked request handling is a feature, and per-request effects (`State<T>`, `Exn<E>`) compose inside the handler's row as usual.

### 7.7.6 `Async`

The `Async` effect has no operations; it is a marker. Declaring `effects(<Async>)` enables the built-in generic functions `async(expr)` and `await(future)`, making concurrency explicit and trackable in the effect row. See Chapter 9, Section 9.5.4 for the operation signatures, the `Future<T>` type, and the concurrency semantics (#841).

### 7.7.7 `DB`

The `DB` effect executes SQL against a relational database ([#229](https://github.com/aallan/vera/issues/229)). Functions that read or write the database must declare `effects(<DB>)`, making database access visible in the type signature.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `query` | `String, Array<Option<String>> -> Result<Array<Array<Option<String>>>, String>` | Runs a read (`SELECT`); the `Ok` grid is rows of cells, each cell an `Option<String>` where SQL `NULL` is `None` |
| `execute` | `String, Array<Option<String>> -> Result<Int, String>` | Runs a write (`CREATE`/`INSERT`/`UPDATE`/`DELETE`); `Ok` carries the affected-row count (SQLite reports `-1` where no count applies) |

The second argument is the **positional parameter list**: the values bound, in order, to the `?` placeholders in the SQL. Each parameter is an `Option<String>`: `Some(v)` binds a value, `None` binds SQL `NULL`. Passing data as parameters, rather than assembling it into the SQL text, is what keeps a value from being parsed as SQL, the standard defence against injection. See §9.5.7 for the row and parameter marshalling.

Like `IO`, `DB` is built-in: no `effect DB { ... }` declaration is needed (and one is `E152`). Both operations return `Result`: a failed statement (malformed SQL, a constraint violation, an unreachable database) surfaces as `Err(String)`, never a trap, so every call site must `match` the failure arm. Operations are host-backed; the connection is chosen by the `VERA_DB_URL` environment variable, defaulting to an in-memory SQLite database (`sqlite::memory:`). The effect is not mockable (a `handle[DB]` is not compiled, like every handler for an effect other than `State<T>` or `Exn<E>`, Section 7.5) and targets SQLite only. The browser runtime answers every `DB` operation with `Err` (a deliberate stub, §12), and the wasi-p2 target rejects `<DB>` at compile time.

## 7.8 Effect Subtyping

A function with fewer effects can be used where more effects are expected:

```text
effects(pure) <: effects(<IO>)
effects(<IO>) <: effects(<IO, State<Int>>)
```

`effects(<E1>)` is a subtype of `effects(<E1, E2>)`. A function that performs no IO can safely be called in a context that allows IO.

![Effect subtyping by row inclusion: pure fits where IO is allowed, IO fits where IO plus State is allowed; fewer effects always fit where more are expected.](../assets/diagrams/effect-row-lattice.svg)

This means:
- A `pure` function can be passed where `fn(A -> B) effects(<IO>)` is expected.
- A function with `effects(<IO>)` can be passed where `effects(<IO, Exn<String>>)` is expected.

## 7.9 Effect-Contract Interaction

### 7.9.1 Pure Contracts

Contract predicates (`requires`, `ensures`, `invariant`, `assert`, `assume`), a `decreases` measure and the predicate of a refinement type MUST be pure. They MUST NOT perform effects, whatever the effects clause of their function names. In a `requires`, an `ensures`, a `decreases` measure, an `assert`, an `assume` and a refinement predicate, the checker refuses each place that performs an effect (`E187`): an effect operation, a call to a function whose effects clause names an effect, an `apply_fn` of a function value whose type names one, a `forall` or `exists` whose predicate's type names one, and an anonymous function written in the predicate whose body performs one. A handler written inside the predicate handles its own instance of the effect there, so what it handles keeps the predicate pure; `handle[State<Bool>]` does not handle a `State<Int>`. A `data` invariant is parsed and type-checked but not yet enforced (issue #686), so neither is its purity.

### 7.9.2 State in Contracts

Since contract predicates must be pure (Section 7.9.1), they cannot call effect operations like `get()` or `put()` directly. Instead, contracts on stateful functions use `old` and `new` to refer to the state before and after the function call:

```vera
private fn increment_and_return(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == old(State<Int>) && new(State<Int>) == old(State<Int>) + 1)
  effects(<State<Int>>)
{
  let @Int = get(());
  put(@Int.0 + 1);
  @Int.0
}
```

- `old(State<T>)` refers to the state value before the function executes
- `new(State<T>)` refers to the state value after the function executes

These are contract-only syntax forms that do not perform effects.

The argument to `old` and `new` MUST be an *effect reference* (the name of a stateful effect together with its type arguments), not an arbitrary expression. There is no `old(<expression>)` form. Vera has no mutable variables, so a parameter slot or a let binding holds one value for the whole call and has no separate before-value to name; effect state is the only thing a call can change.  An effect with no state, such as `IO` or `Exn<Int>`, has no value for the form to name, and `old(IO)` is refused (**E189**).

`old` and `new` MUST appear inside an `ensures` clause. A `requires` or `decreases` clause is evaluated before the body runs, so every expression in it already observes the pre-state, and the after-state that `new` names does not yet exist.

Both forms name the cell of the function's **own** row. The row the function declares MUST hold the effect (**E177**); a cell that only a handler in the clause has is not one. A form is refused (**E191**) wherever the clause cannot read the function's cell:

- in a type written in the clause, a refinement's predicate included: a predicate reads the value it refines and nothing else (Section 2.6);
- in the body of an anonymous function, a quantifier's predicate included: the body runs under the row the anonymous function declares;
- in the handled body or a clause of a `handle[State<T>]` for the same `T`: the handler's cell hides the function's until the handler ends. The same holds in a clause of another `State` handler whose handled body contains such a handler, because a clause runs where its operation is performed (Section 7.5.2), and it holds for the whole clause: an operation performed before the nested handler starts does not exempt it.

A cell named by a type parameter may be any cell its type can become, as in Section 7.5.2, so inside a `handle[State<T>]` with `T` a type parameter both forms are refused for `State<Int>` too: a generic function is checked once for every instantiation, and at `T = Int` the handler's cell hides the function's. This function is refused, even where it is only called with a `Bool`:

<!-- vera:skip-check category="WRONG" code="E191" reason="new(State<Int>) inside a handler of State<T>, whose cell is the function's at T = Int" -->
```vera
private forall<T> fn set_five(@T -> @Unit)
  requires(true)
  ensures(handle[State<T>](@T = @T.0) {
    get(@Unit) -> { resume(@T.0) },
    put(@T) -> { resume(()) }
  } in {
    new(State<Int>) == 5
  })
  effects(<State<Int>>)
{
  put(5)
}
```

A handler's initial value is evaluated before the handler's cell exists, so either form may be written there. In a handled body, a handler's clause or an anonymous function, bind the value outside and use the binding:

<!-- vera:run fn="main" stdout="5" -->
```vera
private fn add_two(@Unit -> @Unit)
  requires(true)
  ensures({
    let @Int = new(State<Int>);
    handle[State<Int>](@Int = old(State<Int>)) {
      get(@Unit) -> { resume(@Int.0) },
      put(@Int) -> { resume(()) }
    } in {
      put(get(()) + 2);
      get(()) == @Int.0
    }
  })
  effects(<State<Int>>)
{
  put(get(()) + 2)
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 3) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    add_two(());
    get(())
  }
}
```

A type's predicate cannot read such a binding, so a condition that would stand in one is written in the clause itself, beside the `let` that has the type.

## 7.10 Effect Composition

When a function calls other functions, the effects compose via row union:

<!-- vera:skip-check category="INCOMPLETE" code="E200 E200" reason="calls bar and baz, which the example describes but does not define" -->
```vera
private fn foo(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO, State<Int>>)
{
  bar();    -- bar has effects(<IO>)
  baz();    -- baz has effects(<State<Int>>)
  ()
}
```

The compiler checks that every effect performed in the body is declared in the function's effect row. If `bar` performs `IO` and `baz` uses `State<Int>`, then `foo` must declare at least `effects(<IO, State<Int>>)`.

The compiler verifies this by computing the union of all effects in the body and checking that it is a subset of the declared effects.

## 7.11 Effect Handlers and Types

The type of a `handle` expression:

<!-- vera:skip-parse category="ILLUSTRATIVE" code="E005" reason="a handle expression's form, with placeholder names" -->
```vera
handle[Effect](state) { ops } in { body }
```

If `body` has type `T` and effects `<Effect, E>`, then the `handle` expression has type `T` (or a modified type if the handler transforms it) and effects `<E>`. The handler discharges `Effect` from the effect row.

Special case: a clause that does not call `resume` gives the `handle` expression its own value, so an `Exn` handler's type is the join of its body's type and its clauses' (Section 7.5.2). It differs from the body's type where the body always throws, or where a clause's type is the wider of the two.

<!-- vera:template name="caught" sample="None"
private fn risky_computation(-> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<String>>)
{
  throw("no result")
}

private fn example(@Unit -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="caught" -->
```vera
handle[Exn<String>] {
  throw(@String) -> None           -- returns Option<Int>
} in {
  Some(risky_computation())        -- body type: Option<Int> with effects <Exn<String>>
}
-- Overall type: Option<Int> with no Exn effect
```
