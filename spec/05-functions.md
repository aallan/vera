# Chapter 5: Functions

## 5.1 Overview

Functions are the primary unit of abstraction in Vera. Every function declaration includes:

1. A name (for top-level functions)
2. Parameter types and return type
3. A contract (preconditions, postconditions, and optionally a decreases clause)
4. An effect declaration
5. A body expression

All components are mandatory: there are no defaults, no shortcuts, and no omissions.

## 5.2 Function Declaration Syntax

The canonical form of a function declaration:

<!-- vera:skip-parse category="FRAGMENT" reason="fn function_name(@ParamType1 ...)" -->
```vera
private fn function_name(@ParamType1, @ParamType2 -> @ReturnType)
  requires(precondition)
  ensures(postcondition)
  decreases(measure)
  effects(effect_row)
{
  body_expression
}
```

The clause order is fixed by the grammar (Chapter 10): the signature, then the
contract clauses (`requires`, `ensures` and `decreases`, in any order among
themselves), then exactly one `effects` clause, then the body. `requires` and
`ensures` may each appear more than once, and repeated clauses are conjoined. A
function has at most one `decreases` clause (Section 5.6.1). A contract clause written after
`effects` is rejected with **E032**, which names the clause and the move;
`decreases` is optional (Section 5.6) but takes its place among the contract
clauses when present. `invariant` belongs to `data` declarations (Section
2.4.1), not to functions.

An identifier the grammar claims is unavailable as a function name. Three groups are affected, and a fourth name is reserved for a different reason.

The first is the contract state forms `old` and `new`. In expression position `old(...)` and `new(...)` name an effect's state before and after a call, and take an effect reference rather than an arbitrary expression (Chapter 7, Section 7.9.2). A bare call written `old(x)` is therefore always read as a state reference, never as a function call.

The second is the keywords the lexer admits as a name after `fn` but reads as the keyword everywhere else: `assert`, `assume`, `forall`, `exists`, `match`, `if`, `let`, `fn`, `true`, and `false`. A body containing `match(x)` does not parse as a call at all.

The third is the remaining keywords, which the *contextual* lexer admits wherever a name is expected: `then`, `else`, `data`, `type`, `module`, `import`, `public`, `private`, `requires`, `ensures`, `invariant`, `decreases`, `effect`, `with`, `in`, `where`, `pure`, `ability`, `effects`, `op`, and `result`. These differ from the first two groups in that nothing stops a call reaching them: `private fn with(@Int -> @Int)` declares, and `with(1)` resolves to it. They are reserved because Chapter 1, Section 1.4 reserves the identifier: a keyword names one construct, and a second meaning for the same spelling (the language's construct in one position, a user function in another) is what the one-canonical-form rule excludes. Because reachability is not the argument here, the compiler derives this group from the grammar rather than from a list, which is why it covers `ability`, `effects`, `op` and `result`, and why a keyword added to the grammar joins it automatically.

`resume` is reserved on separate grounds. It is not a keyword (a declaration parses, and outside a handler clause a bare `resume(...)` reaches it), but inside every handler clause body `resume` names the operator that resumes the suspended operation (Chapter 7, Section 7.5.2), bound there rather than declared. A function of that name would give one spelling two meanings by position, which the one-canonical-form rule does not admit. Chapter 1, Section 1.4 lists the identifier as reserved; **E153** enforces it, at the declaration and alone: a clause body in the same file still resolves `resume` to the operator, so the rejected declaration draws no second error. Resuming inside a handler clause is unaffected.

In both of the first two groups the declaration parses and no bare call can reach it, in its own file or in one that imports it. The only route to one would be a module-qualified call (`mod::old(...)`), from a file that imports the module or from the module's own file where `mod` is its own path (Chapter 8, Section 8.5.3), which parses through the module-call rule. That would leave the name a trap in every unqualified position and usable in the qualified one alone. Vera reserves the whole identifier instead. In the third group the declaration is reachable and the program works; what the reservation removes there is the second meaning, not a trap.

Declaring a function under any name in any of the three groups, or under `resume`, is a compile error (**E153**); rename the function. Because the groups are reserved for different reasons, the diagnostic explains the one that applies, since a reader told that `with` can never be called, when their own program just called it, would be misled. The restriction is on the whole identifier, so names that merely begin with a reserved word (`older`, `renew`, `matched`) are ordinary function names.

`handle` is the one exception: it is a keyword, and equally uncallable from Vera source, but `public fn handle(@Request -> @Response)` is the entry point a *host* invokes under `vera serve` and `wasi:http` (Chapter 9, Section 9.5.6), so it is not dead code and stays legal. A future host-invoked entry point is exempted on the same grounds; nothing else is.

The same one-canonical-form reasoning rejects redefining a built-in function (**E151**, Chapter 9, Section 9.6) and redeclaring a built-in effect (**E152**, Chapter 9, Section 9.5.1).

### 5.2.1 Complete Example

<!-- vera:run fn="absolute_value" args="3" stdout="3" -->
```vera
public fn absolute_value(@Int -> @Nat)
  requires(@Int.0 > -9223372036854775808)
  ensures(@Nat.result == if @Int.0 >= 0 then { @Int.0 } else { -@Int.0 })
  effects(pure)
{
  if @Int.0 >= 0 then {
    @Int.0
  } else {
    -@Int.0
  }
}
```

The precondition excludes `-2^63`, whose negation `2^63` is outside the `Int` range (Chapter 6, Section 6.4.3).

### 5.2.2 Multiple Preconditions and Postconditions

Multiple `requires` and `ensures` clauses may be specified. They are conjunctive (all must hold):

<!-- vera:run fn="safe_divide" args="2 10" stdout="5" -->
```vera
public fn safe_divide(@Int, @Int -> @Int)
  requires(@Int.1 > 0)
  requires(@Int.0 >= 0)
  ensures(@Int.result >= 0)
  ensures(@Int.result <= @Int.0)
  effects(pure)
{
  @Int.0 / @Int.1
}
```

Multiple `requires` clauses are equivalent to a single `requires` with `&&`. They are provided as separate clauses for readability and for more precise error reporting (the compiler indicates which specific precondition was violated).

The equivalence rests on §4.6's short-circuit `&&`: a later conjunct is evaluated only where the earlier ones hold, as a later clause is checked only once the earlier ones have passed, and the verifier checks each under the ones before it.  With `need_pos` requiring a positive argument, `requires(@Int.0 >= 1) requires(need_pos(@Int.0) > 0)` and `requires(@Int.0 >= 1 && need_pos(@Int.0) > 0)` both verify, and on `0` both fail the function's own precondition without calling `need_pos`.

## 5.3 Parameter Binding Order

Parameters are bound left-to-right, with the leftmost parameter having the highest De Bruijn index and the rightmost parameter having index 0:

<!-- vera:skip-parse category="FRAGMENT" reason="a signature shape, not a declaration" -->
```vera
fn(@Int, @String, @Int -> @Bool)
```

Bindings (innermost first):
- `@Int.0` = third parameter (rightmost `Int`)
- `@String.0` = second parameter
- `@Int.1` = first parameter (leftmost `Int`)

This follows the De Bruijn convention where the most recently introduced binding has index 0. Since parameters are processed left-to-right, the rightmost parameter is "most recently introduced."

## 5.4 Contract Clauses

Every function MUST have at least one `requires` clause and one `ensures` clause. The trivial contract is:

<!-- vera:template name="contract" sample="requires(true)\nensures(true)"
private fn example(@Int -> @Int)
$fence
  effects(pure)
{
  @Int.0
}
-->

<!-- vera:in template="contract" -->
```vera
requires(true)
ensures(true)
```

This states no preconditions and no postconditions. `requires(true)` and `ensures(true)` are the canonical spelling of a function with no precondition and no postcondition.

Contract syntax and semantics are detailed in Chapter 6.

## 5.5 Effect Declaration

Every function MUST declare its effects:

<!-- vera:template name="effect-rows" sample="effects(pure)"
private forall<E> fn example(@Tuple<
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
effects(pure)                           -- no effects
effects(<IO>)                           -- performs IO
effects(<IO, State<Int>>)               -- performs IO and uses Int state
effects(<E>)                            -- polymorphic over effect E (function types only)
effects(<IO, E>)                        -- IO plus additional effects E (function types only)
```

A function that declares `effects(pure)` MUST NOT perform any effects in its body. A function that declares `effects(<IO>)` may perform IO operations but no other effects. An effect variable such as `E` is bound by the function's `forall` and stands in a function type's row, such as a parameter's; a function's own row that names one is refused (Section 5.9.1).

Effect syntax and semantics are detailed in Chapter 7.

## 5.6 Recursive Functions

Recursive functions are functions that call themselves (directly or mutually). A recursive function MUST declare a `decreases` clause, unless its effect row names `Diverge` (Chapter 7, Section 7.7.3). The rule holds for every effect row: an `<IO>` or `<State<T>>` function that recurses is recursive in the same sense as a pure one. A recursive function that declares neither is rejected at check time with `E137`.

Whether a function is recursive is decided over the program's **call graph**. Its nodes are the program's function declarations, `where` helpers at every depth included. Its edges are bare calls, resolved as the checker resolves them (Section 5.6.2), and the calls a module makes by its own path (`ma::f(...)` inside `module ma;`, Chapter 8, Section 8.5.3), each an edge to the top-level function it names, as the bare call to it is. A declaration refused at check time, such as a redefinition of a built-in (`E151`) or a second declaration of a name in one namespace (`E184`, Chapter 8, Section 8.5.5), is not in the graph, so it draws that refusal alone, and a call to its name reaches the built-in or the first declaration. A call written in the body, including one in a closure or handler clause inside the body, is a **computation edge**. A call written in a contract, or in a refinement predicate of a type the declaration names or of a field of a constructor it applies, is a **specification edge**. A function is recursive when it lies on a cycle of computation edges, which includes a function that calls itself and every function on a cycle through other declarations, whether they are its `where` helpers, its parent, or other top-level functions. A cycle through a specification edge is not recursion: it is rejected with `E138` (below). Two kinds of call are not edges:

- A call through a function value, `apply_fn(f, …)`, whose callee is a closure the checker does not track. Recursion that exists only through such calls, for example a closure stored in a data value and later applied to that value, is not detected, and no measure is required for it.
- A module-qualified call into another module. The module graph is acyclic (`E011`), so no cycle can pass through one. A call by a module's own path is not such a call: it stays inside the module, and it is an edge.

A contract, or a refinement predicate in a type the function names or in a field of a constructor it applies, MUST NOT call back into its own function, directly or through other calls: such a call is rejected with `E138` (Chapter 6, Section 6.3.1).

<!-- vera:run fn="factorial" args="5" stdout="120" -->
```vera
public fn factorial(@Nat -> @Nat)
  requires(@Nat.0 <= 20)
  ensures(@Nat.result >= 1)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    1
  } else {
    let @Nat = @Nat.0 - 1;
    @Nat.1 * factorial(@Nat.0)
  }
}
```

### 5.6.1 Decreases Clauses

The `decreases` clause specifies an expression that must strictly decrease (in a well-founded ordering) on each recursive call. The compiler verifies this:

1. The `decreases` expression is evaluated at function entry.
2. At each recursive call site, the compiler verifies that the `decreases` expression (with the recursive call's arguments substituted) is strictly less than the value at function entry.
3. The expression MUST have a type with a well-founded ordering: `Nat`, `Int` (floored at zero: the runtime check rejects a step whose new value is negative), an algebraic data type (ordered by the structural size of its concrete constructors), or a lexicographic tuple of these. A measure of any other type (`Float64`, `String`, `Bool`, a function type) is rejected at check time with `E127`. `Float64` has no well-founded ordering the runtime can check: values are dense below any floor, and `NaN` and the infinities do not participate in the order at all. A float measure never reaches the runtime check, because `E127` rejects it statically.

**The measure's own operations.** The measure is an expression the compiled function evaluates, so each operation in it carries the obligation it would carry in a body (§6.4.3), discharged where the compiled code evaluates it. On entry the measure is evaluated after the refined parameters and every `requires` are checked, so those are its premises. A self-recursive tail call evaluates it on the call's arguments before the call is made (the site check described under *Runtime checking* below), so there the premises are the call site's (the caller's facts and the path to the call) with the arguments substituted, and never the callee's `requires`, which is checked only afterwards; an obligation from that evaluation is reported at the call. A non-tail recursive call evaluates nothing at the call: the callee evaluates the measure on its own entry, after its own `requires`. So the count-up measure `decreases(@Nat.1 - @Nat.0 + 1)` underflows (`E502`) wherever `@Nat.0` can exceed `@Nat.1`, as it does on a count-up loop's last call, where `@Nat.0` is `@Nat.1 + 1`. The loop is written `decreases(@Nat.1 + 1 - @Nat.0)` with `requires(@Nat.0 <= @Nat.1 + 1)`, the invariant each call re-establishes, or with a measure that counts down without a subtraction.

Lexicographic decrease:

```vera
private fn ackermann(@Nat, @Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.1, @Nat.0)
  effects(pure)
{
  if @Nat.1 == 0 then {
    @Nat.0 + 1
  } else {
    if @Nat.0 == 0 then {
      ackermann(@Nat.1 - 1, 1)
    } else {
      ackermann(@Nat.1 - 1, ackermann(@Nat.1, @Nat.0 - 1))
    }
  }
}
```

The tuple `(@Nat.1, @Nat.0)` decreases lexicographically on each recursive call.

**One clause.** A function MUST NOT have more than one `decreases` clause, whether or not it is recursive. Each clause after the first is rejected with `E194`. A recursive call compares the callee's one measure with the caller's (Section 5.6.2), so two clauses would leave it unsaid which measures are compared. A measure of several components is one clause that holds a lexicographic tuple.

**Runtime checking.** Whenever the backend can generate a supported guard (the exclusions, listed below, are a parameterised or indirectly parameterised ADT measure, a function declaring `Exn`, and a measure the backend cannot translate), a `decreases` clause is also enforced at run time, for every function regardless of its static tier: for a Tier 3 obligation (`E525`) the guard is the promised fallback, and for a proved obligation it is belt-and-braces against any divergence between the proof and the machine. The measure is evaluated with machine 64-bit arithmetic and compared signed, while the proof reasons over unbounded integers, so the two agree exactly while the measure's value is an i64 (which every `@Int` and `@Nat` component is, §2.2), and an ADT component is ranked by a structural size bounded by the heap. For a guarded function, on each re-entry, the measure (an ADT component through its structural size) is compared with the previous activation's. A scalar measure MUST be strictly less than the previous value and non-negative. For a lexicographic tuple, the first component that differs MUST be strictly less than its previous value and non-negative, with every earlier component equal; later components are unconstrained on that hop; each is checked on the hop where it becomes the deciding component. A violating re-entry traps through the contract-violation channel with a message naming the function, so a non-terminating recursion in a guarded function fails loudly instead of hanging; an excluded function's obligation remains disclosed by the static tier only. Consequences of the mechanism:

- Tail-call optimisation is preserved for self-recursion: a self-recursive tail call keeps its `return_call`, with the hop checked at the call site (the arguments are captured, the measure evaluated over them and compared against the live chain state, and this activation's guard state closed out before the transfer), so guarded iteration runs at constant stack depth when the call-site check can be generated; a self-tail site whose measure the backend cannot express at the site lowers to a plain call instead, still guarded at entry, at native stack depth. A postcondition or a refined return type does not cost the tail call: the function is compiled as an entry, which runs the check once where the function returns to its caller, and a body, whose self tail calls transfer to the body (Chapter 11, Section 11.8.3), so the hop is checked at the call site as in any other function. A *mutually*-recursive tail call between two guarded functions lowers to a plain call instead (with the frame elided there is no placement of the state restore that both preserves the chain and unwinds it), so that corner is bounded by the native stack, which the measure itself bounds.
- An ADT component is ranked in constant stack depth: every walk keeps its working stack in memory rather than on the call stack. The new value is compared with the previous activation's: the same value is equal, and a value reached from the previous one through fields is smaller. A hop to a value within four levels of fields of the previous one (the usual structural recursion) costs a few steps whatever the structure's size. Otherwise the previous value is counted whole, unless an earlier hop ranked against it counted it and kept its size, and that walk looks for the new value at every depth, stopping where it finds it; a new value it does not find is counted too, and the two sizes are compared. So a hop to a value inside the previous one costs no more than counting the previous value, and a hop to any other value costs counting the new one, and the previous one too where its size is not kept: a recursion whose every hop moves to a value outside the previous measure still does work proportional to the structure at every hop. The verdict is the one the structural sizes give on every hop; only the cost depends on how the new value was reached.
- An ADT measure is runtime-checked only when its type's reachable field structure is fully concrete. A measure whose type is parameterised (`List<Int>`), or whose fields reach a parameterised type, is not runtime-ranked. Static verification still classifies the obligation as usual: a provable measure stays Tier 1; what is absent is the runtime fallback for an obligation the prover cannot discharge (Tier 3).
- A function whose effect row declares `Exn` receives no runtime guard: a thrown exception unwinds past the exit restores, and the stale chain state would make a later, unrelated call trap a terminating program. Static verification still classifies the obligation as usual; only the runtime fallback is absent.

### 5.6.2 Mutual Recursion

Mutually recursive functions are commonly declared together in a `where` block, but a cycle through top-level functions is mutual recursion in the same sense. Every function on the cycle whose effect row does not name `Diverge` MUST have its own `decreases` clause, and the verifier checks the measure on every call from one member of the cycle to another: the callee's measure, evaluated at the call's arguments, must be strictly less than the caller's measure at entry. The members' measures must therefore have a common type; where they do not, or where a call cannot be proved to decrease, the obligation is Tier 3, and the runtime guard of Section 5.6.1 checks it wherever the backend generates one. Section 5.6.1 lists the exclusions (a parameterised or indirectly parameterised ADT measure, a function declaring `Exn`, a measure the backend cannot translate); for those, the Tier 3 obligation has no runtime check. Two functions on one cycle, each with its own measure:

<!-- vera:run fn="is_even" args="4" stdout="1" -->
```vera
public fn is_even(@Nat -> @Bool)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    true
  } else {
    is_odd(@Nat.0 - 1)
  }
}
where {
  fn is_odd(@Nat -> @Bool)
    requires(true)
    ensures(true)
    decreases(@Nat.0)
    effects(pure)
  {
    if @Nat.0 == 0 then {
      false
    } else {
      is_even(@Nat.0 - 1)
    }
  }
}
```

A `where` block is a **namespace**, and a name may be declared in it only once. Two helpers of one name in the same block are rejected (**E184**): they have no distinguishing spelling, so every call inside the parent would resolve to one of them and the other could never be called. The rule is per block: a helper may carry a `where` block of its own, and the namespace that opens is a different one, so a name used in both is not a collision. It is one instance of the rule every namespace follows (§8.5.5).

A helper's **name** is scoped to its parent as well: it is callable from that function's body and contracts, from any closure or handler clause inside them, and from the parent's other helpers, and from nowhere else. A bare call naming a helper anywhere else is rejected (**E178**), in the declaring file and in a file that imports the parent's module, where the helper is no more callable than it is next door. A helper cannot be imported either (**E150**), being no part of that module's namespace. Where the name is also an effect operation's, a call outside the parent resolves the operation, by the ordinary bare-call rule (§7.4).

A `where`-helper is a closed, param-rooted scope: its body resolves slot references only against its **own** parameters, never the outer function's. The outer function's parameter slots are not in scope inside a helper; everything a helper needs must be passed as an explicit argument (a helper's mandatory contract covers only its own parameters, so an implicit outer-frame capture would move a value across a contract boundary). Reading an outer parameter slot from a helper body is an unresolved-slot error (E130). The parent's `forall` **type** parameters remain in scope, so a helper of a generic parent may still be written over `@T`; only value slots are isolated. A helper may also declare `forall` parameters of its own, including one named like a parameter of its parent: inside the helper that name is the helper's parameter, which shadows the parent's, and each call instantiates it independently of the parent's.

## 5.7 Anonymous Functions (Closures)

Anonymous functions (lambdas/closures) use the same `fn` keyword without a name:

<!-- vera:skip-parse category="FRAGMENT" reason="an anonymous function, an expression rather than a declaration" -->
```vera
fn(@Int -> @Int) effects(pure) {
  @Int.0 + 1
}
```

Anonymous functions:
- Do not have a name
- Do not have explicit contracts (they inherit the safety guarantees of their type)
- MUST declare their effects
- Can capture bindings from enclosing scopes (closures)

A closure's body is checked under the effects the closure declares, not the enclosing function's (§7.4): a `pure` closure that performs an effect is a checker error at the closure (`E122`). Where the row in force is `pure`, a closure that performs an effect, directly or through a closure written in it, is a checker error at the function or closure in whose body it is written (`E122`), whether or not it is applied, and wherever a closure is applied, the row in force must permit the closure's row (`E125`). The reference implementation compiles a closure as a function of its own, apart from the handlers around it, so a `State` or `Exn` operation in a closure's body is lowered only under a handler for the effect written inside the closure, and one outside such a handler, a handler around the closure included, is a checker error at the operation (`E340`). A quantifier's predicate is the exception: it is compiled into the function around the quantifier (Chapter 11, Section 11.13.2), whose cells and tags its operations reach.

### 5.7.1 Closure Capture

Anonymous functions capture bindings from enclosing scopes by reference. The captured bindings are immutable (since all bindings in Vera are immutable):

<!-- vera:skip-parse category="FRAGMENT" reason="fn make_adder returns fn(...) inline" -->
```vera
private fn make_adder(@Int -> fn(Int -> Int) effects(pure))
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Int) effects(pure) {
    @Int.0 + @Int.1    -- @Int.1 captures the outer parameter
  }
}
```

### 5.7.2 Typed Closures in Arguments

When passing closures to higher-order functions:

```vera
type IntPred = fn(Int -> Bool) effects(pure);

private fn filter_positive(@Array<Int> -> @Array<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  array_filter(@Array<Int>.0, fn(@Int -> @Bool) effects(pure) { @Int.0 > 0 })
}
```

## 5.8 Function Visibility

Every top-level `fn` and `data` declaration MUST have an explicit visibility modifier: either `public` or `private`. There is no default visibility. Omitting the modifier is a compile error. This enforces design principle 3 ("one canonical form"): every declaration has exactly one valid shape, eliminating ambiguity about whether an unadorned `fn` is public or private.

<!-- vera:run fn="add" args="3 3" stdout="6" -->
```vera
public fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.1)
  effects(pure)
{
  @Int.0 + @Int.1
}

private fn helper(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + 1
}
```

`public` functions are visible to importing modules. `private` functions are visible only within their own module.

The same rule applies to `data` declarations:

```vera
public data Color {
  Red,
  Green,
  Blue
}

private data InternalState {
  Active(Int),
  Idle
}
```

For generic functions, the visibility modifier precedes `forall`:

```vera
private forall<T> fn identity(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}
```

Type aliases (`type Foo = ...`), effect declarations (`effect E { ... }`), module declarations, and import statements do not take visibility modifiers. Functions declared inside `where` blocks do not take visibility modifiers (they are always local to the parent function).

Chapter 8 gives the full module system: imports, resolution, cross-module type checking, verification, and compilation.

## 5.9 Generic Functions

Functions may be parameterised by type variables using `forall`:

```vera
private forall<T> fn identity(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}
```

```vera
private forall<A, B> fn pair(@A, @B -> @Tuple<A, B>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(@A.0, @B.0)
}
```

Type variables are introduced by `forall<...>` and are scoped to the entire function declaration (including contracts and body).

A call's type arguments are inferred from its arguments. An argument that is an integer literal, or is built from literals, takes its type from the call's context (the other arguments first, then the type the result is expected at, which gives it only an integer type that holds its value), and is an `Int`, the literals' own type, when neither fixes it (§4.2). A refinement unifies by its base, on either side and at every level of the type: `type NE<T> = { @Array<T> | array_length(@Array<T>.0) > 0 }` at a parameter binds `T` from an `Array<Int>` argument, and an argument of type `{ @fn(Int -> Int) effects(pure) | true }` binds `array_map`'s `B`; the predicate is the obligation discharged where the value binds (§2.6.4), never a condition on the binding.

A type variable takes the type its arguments give it.  Where they give it different types it takes the type they share, whichever argument comes first and whatever the call's result is expected at: the join of Section 4.8, which at a function type's parameter is what each of them accepts (`second(fn(@Int -> @Int) ..., fn(@Nat -> @Int) ...)` is `second` at `fn(Nat -> Int)`).  With `forall<T> fn second(@T, @T -> @T)`, `let @Nat = second(@Nat.0, @Int.0)` and `let @Nat = second(@Int.0, @Nat.0)` are `second` at `Int`, and the narrowing into `Nat` is the binding's, of the call's result, obligated and guarded where it is bound (Section 2.6.4); bind the `Int` argument at `Nat` first for a narrowing the caller's facts prove where it is passed.  A variable at a function-typed argument's positions is fixed by their polarity (Section 4.2), not by the join.  A type variable no argument gives a type takes it from the type the call's result is expected at (§4.2), and otherwise stays open in the call's type, and stands for one type; so does one an argument leaves open beside a literal (`let @Tuple<Int, Int> = idg(Tuple(head_ord([]), 1))` is `head_ord` at `Int`).  Each argument is then checked against its parameter as the call instantiates it, so an argument that leaves a part open (an empty literal, `None`, a call no argument of which fixes its variable, an index over an empty literal) takes that part from the instantiated parameter: `let @Array<Int> = array_reverse([])` reverses an `Array<Int>`, and `let @Int = idg([][0])` reads one.  An ability operation's argument is checked the same way once the other arguments fix the ability's variable (`compare(head_ord([]), 5)` is `head_ord` at `Int`).  The type a context names reaches every construct that types a value in the same way: an `Exn` handler's body and clauses (Section 7.5.2), an array literal's element (§4.12.1), a tuple's component, a field of a data type with or without type parameters (`Box([][0])` with `data Box { Box(Int) }`), a closure's argument through `apply_fn`, and a `match` scrutinee a binding pattern names (§4.9.1).  The type a sibling branch of an `if` or a `match` has is no expected type: it fixes no variable. A value of that type fits a parameter, the bindings of a destructuring `let` taken together (Section 4.7.1), an array literal's other elements or the other branch of an `if` or a `match` only where one type for each open variable gives it their type: `twice(None)`, of type `Tuple<Option<T>, Option<T>>`, fits a `Tuple<Option<Int>, Option<Int>>` parameter and not a `Tuple<Option<Int>, Option<String>>` one. With those types found, the value is held to the parameter by subtyping (Section 2.8), as a `let` binding's value is, each variable still open read as unknown and each of the enclosing function's own as itself; so are a destructured component, an array element and a generic call's result taken at the type its context expects. Inside a `forall<T>` body a `fn(@P, @T -> @Int)` closure, `P` a pure callback, does not fit a `fn(I, T -> Int)` parameter, `I` a callback that performs IO, since a function type takes its parameters contravariantly (**E202**). A function the call builds, or one a data value it builds holds, is compiled at a type of its own for such a variable, so where the variable stands in a function type, or in a type argument a constructor field holds a function over, the value fits no type that gives the variable one: the identity `fn(T -> T)` from a call no argument of which fixes `T` does not fit `fn(Option<Nat> -> Option<String>)`, which gives `T` two types and so fixes none (**E202**), and applied with `apply_fn`, which expects no type of it, it takes no argument of another type (**E202**); at a `fn(Int -> Int)` parameter that type fixes `T`, and the closure is compiled at it. Write the closure at the type the parameter asks, or give the call an argument that fixes the variable. A variable of the enclosing function's own `forall` is one type throughout its body and fits only itself: a parameter of that type takes only a value of that type, at a call (**E202**), at an effect operation (**E204**), at an ability operation (**E241**) and where a function value is applied (**E202**); and a value of that type is no function, so `apply_fn` of it is refused (**E202**).

### 5.9.1 Effect-Polymorphic Functions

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

The stored function value is applied with `apply_fn` (Section 11.10.5). The effect variable `E` means: "whatever effects the function argument has, this function also has." The reference implementation refuses a row variable in a function's own row (`E340`, Chapter 7, Section 7.6), and accepts one in a parameter's function type.

## 5.10 Function Type Summary

The type of a function with parameters `P1, P2, ..., Pn`, return type `R`, and effects `E` is:

<!-- vera:skip-parse category="FRAGMENT" reason="a function type template, not a declaration" -->
```vera
fn(P1, P2, ..., Pn -> R) effects(<E>)
```

Functions are first-class values, which can be:
- Passed as arguments
- Returned from other functions
- Stored in data structures
- Applied to arguments

## 5.11 Entry Point

A Vera program's entry point is a function named `main`:

<!-- vera:run fn="main" stdout="Hello, Vera!" -->
```vera
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print("Hello, Vera!");
  ()
}
```

The `main` function:
- MUST have the signature `fn main(@Unit -> @Unit)`
- MUST declare `effects(<IO>)` (or any superset)
- Is the only function that may declare IO effects without being called by another IO function
- Every program MUST have exactly one `main` function (in the root module)
