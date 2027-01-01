# Chapter 6: Contracts

## 6.1 Overview

Contracts are the mechanism by which Vera ensures that code is checkable. Every function declares what it requires from its callers and what it guarantees to them. The compiler verifies these contracts statically where it can prove them, and compiles every non-trivial contract it can express into a runtime check, whatever it proved.

Contracts serve as executable specifications. They are the source of truth about what a function does; the implementation must satisfy them.

## 6.2 Contract Forms

### 6.2.1 Preconditions (`requires`)

A precondition is a predicate that MUST hold when the function is called. It is the caller's responsibility to ensure preconditions are met.

<!-- vera:run fn="safe_divide" args="2 10" stdout="5" -->
```vera
public fn safe_divide(@Int, @Int -> @Int)
  requires(@Int.1 > 0)
  ensures(@Int.result == @Int.0 / @Int.1)
  effects(pure)
{
  @Int.0 / @Int.1
}
```

At every call site of `safe_divide`, the compiler verifies that the first argument is positive: `@Int.1` is the first parameter under most-recent-first indexing (Chapter 3). A call whose first argument it can show may not be positive is refused with a counterexample (E501); a call it can neither prove nor refute is checked at run time (E532).

### 6.2.2 Postconditions (`ensures`)

A postcondition is a predicate that MUST hold when the function returns. It is the function's responsibility to ensure postconditions are met.

<!-- vera:run fn="absolute_value" args="3" stdout="3" -->
```vera
public fn absolute_value(@Int -> @Nat)
  requires(@Int.0 > -9223372036854775808)
  ensures(@Nat.result >= 0)
  ensures(@Nat.result == @Int.0 || @Nat.result == -@Int.0)
  effects(pure)
{
  if @Int.0 >= 0 then {
    @Int.0
  } else {
    -@Int.0
  }
}
```

The precondition excludes `-2^63`, whose negation `2^63` is outside the `Int` range (Section 6.4.3).

The special reference `@T.result` (where `T` is the return type) refers to the function's return value within `ensures` clauses.

A postcondition that code generation compiles into a check is checked where the function returns to its caller, at the arguments that caller passed: every value a caller receives has passed it, whether the verifier proved the clause or left it to run time. A non-trivial `ensures` on a function that returns a `String` or an `Array` is not compiled into a check (Chapter 11, Section 11.8): where the verifier does not prove it either, it is disclosed as neither proved nor checked. A self call in tail position does not return to a caller, since the value it computes is the function's own, so the hops of a tail-recursive loop are not checked one by one: the loop keeps its tail calls (what its termination measure costs at each hop is Chapter 5, Section 5.6.1's) and its answer is checked once, when it leaves the function (Chapter 11, Section 11.8.3). A hop whose own instance of the postcondition would fail therefore does not trap inside a call whose result satisfies the postcondition at the caller's arguments; a direct call at that hop's arguments does. A self call that is not in tail position returns to the function itself, so its value is checked.

Postconditions on stateful functions also have `old(State<T>)` and `new(State<T>)`, which name an effect's state before and after the call. Both are specified in Chapter 7, Section 7.9.2. Like `@T.result`, both are valid only inside `ensures` clauses.

### 6.2.3 Invariants (`invariant`)

> **Status: Not implemented.** The `invariant(...)` clause on `data` declarations is specified here and does not work in the reference compiler. Every documented form fails with `[E130] no <DataName> bindings in scope`, because the slot environment for the invariant predicate is not wired up.  Tracked in [#686](https://github.com/aallan/vera/issues/686).  Refinement types (Chapter 2, Section 2.6) are the working alternative for expressing constraints on data values.

An invariant is a predicate declared on a data type that MUST hold for all values of that type:

<!-- vera:skip-check category="FUTURE" code="E130 E200" reason="the data invariant clause is not implemented yet (#686), so vera check reports E130; is_sorted_impl is defined elsewhere (E200)" -->
```vera
private data SortedArray
  invariant(is_sorted_impl(@SortedArray.0))
{
  Mk(Array<Int>)
}
```

The compiler verifies the invariant at every construction site. If a value of type `SortedArray` exists, the invariant holds.

Invariants on built-in types are expressed as refinement types (Chapter 2) rather than as `invariant` declarations.

### 6.2.4 Termination Measures (`decreases`)

A `decreases` clause specifies an expression that strictly decreases on each recursive call (see Chapter 5, Section 5.6.1):

```vera
private fn sum_to(@Nat -> @Nat)
  requires(true)
  ensures(@Nat.result == @Nat.0 * (@Nat.0 + 1) / 2)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    0
  } else {
    @Nat.0 + sum_to(@Nat.0 - 1)
  }
}
```

### 6.2.5 Assertions (`assert`)

An assertion is a predicate that MUST hold at the point where it appears in the function body:

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int, @Int -> @Int)
  requires(@Int.0 > 0 && @Int.1 > 0)
  ensures(@Int.result > @Int.0)
  effects(pure)
{
  let @Int = @Int.0 + @Int.1;
  assert(@Int.0 > @Int.1);     -- compiler verifies this holds
  @Int.0
}
```

Assertions serve two purposes:
1. They document intermediate invariants for human readers.
2. They provide "stepping stones" for the verifier, breaking complex proofs into smaller steps.

**Every obligation discharged inside a `match` arm** (an assertion, a call precondition, a `@Nat` narrowing, and each §6.4.3 primitive-operation safety obligation) is discharged against the facts that arm establishes, including the declared-type facts its constructor sub-pattern bindings carry ([#1403](https://github.com/aallan/vera/issues/1403)).  One arm establishes one set of facts and every obligation in it reads them: binding `Some(@Nat)` off an `Option<Nat>` proves `assert(nat_to_int(@Nat.0) >= 0)` at Tier 1, and binding `Some(@PosInt)` off an `Option<PosInt>` likewise discharges `100 / @PosInt.0` rather than reporting E526.

The rule of §6.4.2 applies to all of them, and it keys on whether the fact was ESTABLISHED rather than on any one way of failing to establish it: where the producer's own obligation left the fact unestablished (disclosed as unguarded, refuted, or undecided within the solver budget), the fact is withheld, the obligation falls to its runtime check, and the demotion is reported, as **E535** for an assertion, whose guard is the §11.14.1 trap, and **E534** for a contract or a safety obligation, whose guard is the operation's own trap.  A producer's own obligation is discharged without the fact it publishes: where a narrowing in the function (a `let`, a constructor field, a tuple component, a store, a `put`, an argument or a return) gives a value a type whose components are refined, that narrowing is the producer of every fact a reader takes off that type, and its own obligation is offered them on no attempt: it is proved without them, or it is refuted (**E505**) or falls to its runtime check ([#1897](https://github.com/aallan/vera/issues/1897)).  Every other obligation reads them where the narrowing is checked at run time, since its check runs where the value takes the type, before any reader of it; where no check covers the narrowing (a constructor payload, a component below a store), only its own proof would establish them, so they are withheld from the function's obligations as a disclosed producer's are.  A demoted obligation is never silent: a `tier3` that no diagnostic surfaces would break the accounting `vera verify --json` documents.

The demotion says which of the three it was, because they ask the reader to do different things: raise the budget, fix the producer, or plant a guard.

An arm's **context is one derivation** for every obligation in it, which is what makes the rule above a rule rather than a property of a particular walk.  It follows that an arm's pattern binder shadows a same-named outer slot for *every* obligation in the arm (no obligation is discharged against the enclosing value a binder has taken the name of) and that where the scrutinee cannot be modelled at all, every binder the pattern declares stands for an unreadable value: an obligation over one is neither discharged nor refuted, but falls to its runtime guard.  Refusing such a value is as wrong as proving from it, because the counterexample names nothing the program can produce.

### 6.2.6 Assumptions (`assume`)

An assumption is a predicate that the compiler MUST accept as true without proof:

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
  let @Int = external_library_call(@Int.0);
  assume(@Int.0 > 0);   -- trust that the library returns positive
  @Int.0
}
```

The compiler MUST emit a warning (**W003**) for every `assume` statement. `vera verify` reports it as:

```text
warning: [W003] Warning at example.vera, line 7, column 3:

      assume(@Int.0 > 0);   -- trust that the library returns positive
      ^

  Unverified assumption in 'trusted': taken on trust, not proved.

  `assume` tells the verifier to accept a predicate without proof. If it does not hold at run time the program's behaviour is undefined, and every obligation discharged from it inherits that.

  See: Chapter 6, Section 6.2.6 "Assumptions (`assume`)"
```

`vera verify --json` also counts each `assume` in the `assumptions` field of its `verification` summary.

`assume` is an escape hatch, and it is unsound: if the assumption is false, the program's behaviour is undefined. It should be used only when interfacing with verified external code or when a proof is beyond the verifier's capability.

## 6.3 Contract Predicate Language

Contract predicates use the same expression syntax as Vera programs, with the following restrictions and extensions.

### 6.3.1 Allowed in All Contracts

Everything allowed in the decidable fragment (Chapter 2, Section 2.6.1):
- Integer literals and slot references
- Float64 literals and values (`1.5`, `-0.5`), modelled by Z3's IEEE-754 binary64 FloatingPoint sort (`FPSort(11, 53)`, round-nearest-ties-to-even), so Tier-1 proofs respect `NaN` / `±Inf` / signed zero / rounding and match the runtime; `==`/`!=` are IEEE `fpEQ`/`fpNEQ` and `%` is the Euclidean remainder of §4.4: stated with the solver's IEEE remainder (`fp.rem`) where both operands are constants, and otherwise exactly in every case but finite operands with `|a| >= |b|`, where the exact remainder is a long division over the whole exponent range that the solver does not finish within a query's budget.  There the verifier states only that the result lies in `[0, |b|]`, and a refutation counts only once its model agrees with the remainder at every operand pair it reads: where it does not, the exact remainder over that pair's band of dividends (those with the same quotient) is added and the query asked again, so a contract whose operands the premises fix is decided, and one the added bands do not decide is Tier 3 ([#1978](https://github.com/aallan/vera/issues/1978)) ([#667](https://github.com/aallan/vera/issues/667), [#797](https://github.com/aallan/vera/issues/797)).  Equality on an ADT whose fields transitively include `Float64` decomposes per-field (same-constructor recognisers plus fieldwise `fpEQ` for Float64 fields, recursing into nested Float64-containing ADTs), so the Tier-1 model matches the runtime's structural per-field `f64.eq` (Chapter 9, Section 9.8.2) rather than Z3's structural datatype `=` (under which `NaN = NaN` holds and `+0.0 = -0.0` does not, both wrong at runtime); a *recursive* Float64-containing ADT has no finite decomposition, so its equality falls to Tier 3 ([#871](https://github.com/aallan/vera/issues/871))
- String literals
- Linear arithmetic (`+`, `-`, `*` with literal multiplier)
- Comparisons (`==`, `!=`, `<`, `>`, `<=`, `>=`)
- The `Eq` / `Ord` ability operations `eq(a, b)` and `compare(a, b)` (Chapter 9, Section 9.8), the generic-programming spelling of `==` and the three-way `Ordering` comparison.  A contract predicate may use either form; `eq(a, b)` is verified and compiled *as* `a == b`, and `compare(a, b)` *as* the canonical `Ordering` if-chain over its operands' values, each evaluated once (`if a < b then Less else if a == b then Equal else Greater`, with two more tests on `Float64` operands that place every NaN after every number, Chapter 9, Section 9.8.3), so on `Float64` the verifier states the total order of Chapter 9, Section 9.8.1, and not IEEE 754's comparison ([#1978](https://github.com/aallan/vera/issues/1978)).  The two spellings are semantically identical and share one internal representation (one canonical form, Section 0.2.3), so a contract written with the ability op enjoys the same Tier-1 reasoning and runtime enforcement as its operator form ([#874](https://github.com/aallan/vera/issues/874))
- Boolean connectives (`&&`, `||`, `!`)
- `array_length()` on arrays, `string_length()` on strings
- Array index expressions (`@Array<T>.0[i]`): an uninterpreted `index_<T>(arr, i)` function, sound for relational facts but not reasoning about element structure beyond what explicit predicates assert ([#667](https://github.com/aallan/vera/issues/667))
- Array literals (`[a, b, c]`): a fresh `Array_<T>` constant with `length(lit) == N` and per-element `index(lit, i) == elt_i` axioms asserted ([#667](https://github.com/aallan/vera/issues/667))
- Logical implication (`==>`)
- `true`, `false`
- The `@T.result` reference (in `ensures` only)
- Conditional expressions (`if ... then ... else ...`)
- Calls to `pure` functions that have their own contracts: the verifier inlines the callee's contract at the call site. The callee MUST NOT lead back to the function whose contract makes the call, directly or through other calls: a contract defined through its own function would need itself to be checked, so such a call is rejected at check time with `E138`. The same holds for a call inside a refinement predicate of a type the function names, or of a field of a constructor it applies, since the compiled program evaluates that predicate as a check

### 6.3.2 Additionally Allowed in Contracts (Tier 2)

> **Status: Not implemented.** Tier 2 (Z3-guided) is specified here but not implemented in the reference compiler. Tracked in [#427](https://github.com/aallan/vera/issues/427). Contracts using these constructs fall to Tier 3 (runtime check).

Beyond the decidable fragment, contracts may also use:
- Quantified expressions (limited, see below); `forall` / `exists` fall to Tier 3 in the reference compiler

Array element access (`@Array<T>.0[i]`) and array literals (`[a, b, c]`) are NOT Tier 2; both are Tier 1 with the uninterpreted-function encoding described in §6.3.1 ([#667](https://github.com/aallan/vera/issues/667)).  Tier 2 is reserved for predicates that the decidable fragment cannot decide on its own and need user-provided lemmas.

### 6.3.3 Quantified Expressions

Vera supports bounded quantification in contracts:

<!-- vera:skip-parse category="FRAGMENT" reason="a quantifier expression, not a declaration" -->
```vera
forall(@Nat, array_length(@Array<Int>.0), fn(@Nat -> @Bool) effects(pure) {
  @Array<Int>.0[@Nat.0] > 0
})
```

This reads: "for all `@Nat.0` in `[0, array_length(@Array<Int>.0))`, the array element at that index is positive."

The syntax is:

<!-- vera:skip-parse category="FRAGMENT" reason="the quantifier's form, with placeholder slots" -->
```vera
forall(@IndexType, @BoundExpr, @PredicateFn)
```

The bound is an **integer count**: the quantified index runs over `0 .. bound-1`.  An `@Int`/`@Nat` (or a refinement over one) is required; any other domain type (an array, a string) is a check-time error (**E128**).  To quantify over an array's elements, pass `array_length(arr)` as the bound and index the array inside the predicate.

Where:
- `@IndexType` is the type of the bound variable: `Nat` or `Int`, an alias of either, or a refinement of one (**E186** otherwise)
- `@BoundExpr` is the exclusive upper bound (inclusive lower bound is always 0)
- `@PredicateFn` is an anonymous function returning `Bool`

A refinement of the index type narrows the range to the values below the bound that satisfy it. `forall(@{ @Nat | P }, n, fn(@Nat -> @Bool) effects(pure) { Q })` holds when `Q` holds for every index below `n` that satisfies `P`, which is `forall(@Nat, n, fn(@Nat -> @Bool) effects(pure) { P ==> Q })`. The `exists` form holds when some index below `n` satisfies both, which is `exists(@Nat, n, fn(@Nat -> @Bool) effects(pure) { P && Q })`.

The predicate is applied to every value in that range, so it takes exactly one parameter (the index, of type `Int` or `Nat`, or an alias of either) and returns `Bool`. A refinement is not a valid parameter type, spelled inline or through an alias. Put the condition on the index type, or test it in the body, with `P ==> ...` for `forall` and `P && ...` for `exists`. Any other predicate signature is a check-time error (**E179**). The predicate's body is checked under the effects the predicate declares, as any closure's is (Chapter 5, Section 5.7), and the quantifier applies the predicate where it is written, so the row in force there must permit those effects, as for a call (**E125**).

A type parameter is accepted as the index type, which a quantifier reads only for its refinement, so it means the same at every instantiation. At the predicate's parameter or result, or as the bound's type, a type parameter is a checker error (**E179**, **E128**): the index is a 64-bit count and the predicate's result a `Bool`, so the position means a count or a truth value only at the instantiations that make it one, and the check holds no instantiation set to tell those from the others.

Bounded quantification with concrete literal bounds is decidable via finite unrolling, and symbolic bounds are decidable via inductive reasoning, but **both reach the decidable fragment only via Tier 2 (Z3-guided)**, which is [not implemented](https://github.com/aallan/vera/issues/427). In the reference compiler every `forall` / `exists` in a contract falls to Tier 3 (runtime check) regardless of whether its bound is a literal, a length expression, or symbolic.

The `exists` quantifier uses the same syntax and asserts that at least one value in the range satisfies the predicate:

<!-- vera:template name="precondition" sample="true"
private fn example(@Array<Int> -> @Int)
  requires(
$fence
  )
  ensures(true)
  effects(pure)
{
  array_length(@Array<Int>.0)
}
-->

<!-- vera:in template="precondition" -->
```vera
exists(@Nat, array_length(@Array<Int>.0), fn(@Nat -> @Bool) effects(pure) {
  @Array<Int>.0[@Nat.0] == 0
})
```

This reads: "there exists some `@Nat.0` in `[0, array_length(@Array<Int>.0))` such that the array element at that index is zero."

The syntax is:

<!-- vera:skip-parse category="ILLUSTRATIVE" code="E005" reason="the quantifier's form, with placeholder slots" -->
```vera
exists(@IndexType, @BoundExpr, @PredicateFn)
```

Where the parameters have the same meaning as for `forall`. Like `forall`, bounded existential quantification reaches the decidable fragment only via Tier 2 (Z3 with finite unrolling for small bounds, or Skolemization for symbolic bounds), which is [not implemented](https://github.com/aallan/vera/issues/427). In the reference compiler every `exists` in a contract falls to Tier 3 (runtime check).

## 6.4 Verification Architecture

### 6.4.1 Verification Condition (VC) Generation

For each function, the compiler generates verification conditions: logical formulas that, if valid, imply the function satisfies its contract.

The VC generation follows a weakest-precondition calculus:

1. Start with the postcondition.
2. Traverse the function body backward, computing the weakest precondition at each step.
3. At the function entry, check that the declared precondition implies the computed weakest precondition.

For each statement type:

| Statement | WP transformation |
|-----------|-------------------|
| `let @T = expr;` | Substitute `expr` for `@T.0` in the current WP |
| `if @Bool.0 then { e1 } else { e2 }` | `(@Bool.0 ==> WP(e1)) && (!@Bool.0 ==> WP(e2))` |
| `assert(P)` | `P && WP(rest)` |
| `assume(P)` | `P ==> WP(rest)` |
| Function call `f(args)` | Verify `f`'s precondition holds with `args`, then assume `f`'s postcondition |
| `match` | One VC per arm, conjoined |

### 6.4.2 Call Site Verification

At each call site, the compiler generates two VCs:

1. **Precondition check**: the caller's current context implies the callee's precondition (with actual arguments substituted).
2. **Postcondition assumption**: after the call, the callee's postcondition (with actual arguments and return value substituted) is assumed to hold of arguments that fit the callee's parameters.  The callee's verification assumed of each parameter what its type states (`>= 0` for a `@Nat`, a refinement's predicate, the refinements written inside the type), so the postcondition and a refined return's predicate are assumed under those facts stated over the actual arguments, and no obligation an argument owes its parameter is discharged by the postcondition of the call it feeds ([#1706](https://github.com/aallan/vera/issues/1706)).

This means the verifier is modular: each function is verified independently, assuming its callees satisfy their contracts.

**Two calls of a pure function** ([#2107](https://github.com/aallan/vera/issues/2107)). A function whose effect row is `pure` returns one result for one list of arguments, so two of its calls on equal arguments have equal results, whatever the callee's `ensures` says and wherever they are written, except in the places listed below. A caller that requires `pos(@Int.0)` can therefore call a function with the same `requires`, state it in its own `ensures`, or narrow the value to a type `pos` refines. The rule is stated of the functions a program declares and of the built-in functions ([#2137](https://github.com/aallan/vera/issues/2137)), by the effect row each is declared with. Each instance of a generic is a function of its own.

- **Equal arguments.** Two arguments are equal where they are one value: one slot, or two that a fact makes equal, such as `requires(@Int.0 == @Int.1)`. On a `Float64`, alone or inside a data type, `==` is not such a fact, since `0.0 == -0.0` holds and `1.0 / @Float64.0` tells the two apart. Some values are not known to be equal even where they are written alike: two array literals, two closure literals, or two calls that the rule does not reach (below). Bind the array or the call's result with a `let` and pass the slot.
- **Closures.** A closure is one value where it is a function's parameter or a call's result, and a `let` of one keeps it. After `let @F = above(5)`, where `above` returns a closure, two calls given `@F.0` agree. The verifier has no value for a closure literal, so a slot that a `let` binds to one is not known to equal itself. Nor is a closure that a pattern binds.
- **Equal results.** The results are one value. A `Float64` result that may be `NaN` is still not `==` to itself.
- **Built-in functions.** Where the verifier has no model for a pure built-in (Section 2.6.1 lists those it models), two of its calls on equal arguments have equal results, and nothing is stated of what the result is. `string_upper(@String.0) == string_upper(@String.0)` is proved, and so is a call that requires `string_length(@String.0) > 0` under the same `requires`. A claim that depends on the value, such as `string_length(string_upper(@String.0)) > 3`, is neither proved nor refused. A goal that reads the result is refused only where no value of the result makes it true, given what the verifier knows there. `string_upper(@String.0) != string_upper(@String.0)` is refused, and so, under `requires(string_length(@String.0) > 3)`, is a call that requires `string_length(@String.0) <= 3`, whether or not a run reaches it. A `requires` that no value of the result makes true is refused as well (`E538`). A call that the rule reaches is not what leaves a `requires` to a run-time check (`E521`), and that holds of a declared function whatever its own `ensures` calls. A value that the rule does not reach still leaves it there, whether the clause reads it directly, as an argument, or in the refinement of a type. What a caller assumes after a call is the same as where the rule does not reach. An argument that is not shown to meet a refinement that calls such a built-in is checked when the callee is entered (`E506`), and the callee's postcondition holds of every run past that check. An `ensures` that calls such a built-in can be proved from a callee's `ensures` that does, as with a declared function. Where the callee's own is neither proved nor checked (`E543`), nothing checks what the caller's proof rests on, and a true goal that contradicts the callee's `ensures` is refused ([#1993](https://github.com/aallan/vera/issues/1993)). The callee's warning says that its `ensures` is not checked. For an imported callee that warning is printed only where the callee's module is verified, and not where the importing file is.
- **Any other row.** A call of a function with an effect in its row has a result of its own, and nothing says that it equals another call's.
- **Places the rule does not reach.** What a call shows is not read in the predicate of a `forall` or an `exists`, in a closure's body, or in a handler's clause. Nor is it read in the `requires` of a built-in itself: under `requires(@Int.0 >= 0 && @Int.0 < string_length(@String.0))`, the call `string_char_code(@String.0, @Int.0)` is still checked at run time (`E532`). Nor is it read of a generic built-in that is not written in Vera (`map_get`, `array_map`), or of `show` and `hash`: the verifier does not know which instance such a call is of. Nor of a built-in whose result has a type the solver has no sort for: a `Byte`, a `Decimal`, a `Json`, an `HtmlNode` or an `MdBlock`, a type that holds one, or an array inside an `Option` or a `Result`. A call of one (`json_get`, `md_parse`) has no term. A built-in's call whose arguments are all known has its value (below), and is not known to equal a call on an argument that is not known: under `requires(@Int.0 == 5)`, `int_to_string(@Int.0) == int_to_string(5)` is not proved. A goal that reads a `Float64` result of a built-in the verifier has no model for is not asked (below). Nor is what a call shows read in the predicate of a refinement that calls a generic function, or of one over an `Array`, a `Map`, a `Set`, a `Decimal` or a data type that holds an array. An obligation there is checked at run time (Tier 3), or disclosed (`E506`) where code generation plants no check. A refinement's predicate that calls a function is not read of an array's elements either: where `Held` is refined by `pos`, `pos(@Array<Held>.0[0])` is not known to hold.

The standard library's functions (Chapter 9, Section 9.1.2) are callees like any other: a call of one owes its `requires`, a call of an effect operation the library defines (`Random.random_int`) included, and their bodies are verified once, against their own contracts, with the library, and not again in each program that calls them. An effect operation a host implements can declare a precondition as well (`IO.exit`, Chapter 12, Section 12.4.1.6); a call owes it in the same way, and its check is made at the call, before the host is given the argument.

**What a type states.** What a type states of a value is its range (Section 2.2: an `Int` is in `-2^63 .. 2^63 - 1`, a `Nat` in `0 .. 2^63 - 1`) and every level of a refinement's predicate, over any base, a data type's included, at the value itself and at every position inside its type: a constructor's fields where the constructor is the value's, a tuple's components, an array's elements, and a recursive type's positions at every depth ([#1814](https://github.com/aallan/vera/issues/1814)).  The verifier states it one level at a time: at a value, what the type states of the value itself and of each component one constructor down, where a component that is itself a data value is stated to meet its own type as one fact, without being taken apart ([#1731](https://github.com/aallan/vera/issues/1731)).  A component's own level is read where the program names the component, in a pattern or a `let` destructure, and a construction's where the program writes it.  Where a call asks that a component meet its type and the argument is built or joined in place, the component's own level shows it.  A value that meets a type meets the same type with an `Int` where the first has a `Nat`.  Every range the type states is reached this way at any depth, since a value meets a data type exactly when its own level and each of its components do (Section 2.6.4).  A `Byte`'s range, 0 to 255, is not among what is stated: a JavaScript host can call an exported function with a number no `Byte` holds, and no check refuses it ([#2136](https://github.com/aallan/vera/issues/2136)), so the range is not a fact of every run, and no proof rests on it.  Nor is the predicate of a refinement over a `Byte` (Section 2.6.4, cause 2).  A refutation is held to it (Section 6.4.2).  It is stated of a refinement predicate's binder alone, which is any value of the base type (Section 2.6).  The verifier assumes what a type states of a value whose producer the program checks before anything reads the value: a parameter, a refinement predicate's binder, and a stand-in (below), except the stand-in of an operation whose own overflow obligation asks whether its exact result is in range (`+`, `-`, `*`, a negation, `abs`; a quotient's obligation asks of its operands).  A call's result carries its callee's postcondition and its return type's refinements.  A call's result is a value of its callee's declared return type, which the callee's return position and the value's representation guarantee, so it carries too what that type states, as the callee's module declares the type: its range, a `Nat`'s `>= 0`, and the refinements at every position inside it ([#1963](https://github.com/aallan/vera/issues/1963)).  A call's result is read by that declared type wherever the call is written, in a clause that is not compiled included, and never by the callee's body.  The same membership is the obligation where a value is given a refined type: a refinement over a data type is decided from the value, so passing `Red` where `{ @Color | @Color.0 != Red }` is expected is refused (`E505`).

The precondition VC is discharged at **Tier 1** when the actual arguments and the callee's precondition both translate to the decidable fragment.  When an argument or the precondition uses a construct outside that fragment (an ADT field of a host-handle type such as `Map`, or a precondition over a generic built-in the verifier has no model for), the obligation cannot be checked statically.  Rather than let it vanish (which would make `vera verify` overstate coverage), the verifier degrades it **loudly** to a runtime-guarded **Tier 3** obligation with an **E532** warning ([#882](https://github.com/aallan/vera/issues/882)), counted in `vera verify --json`; the codegen precondition guard still enforces the contract at runtime.  This holds for calls in every position: statement, `requires`, and `ensures` predicates alike.

A practical implication: if a function `bad` has an implementation that does not satisfy its own `ensures(...)` clause, the verifier reports E500 on `bad`'s body, but a caller `main` that uses `bad`'s declared contract is still verified.  The bug is contained to `bad`'s body-vs-contract mismatch; `main`'s reasoning is sound under the assumption that `bad` honours its declared postcondition.  This is intentional: it keeps verification compositional and bounded by per-function complexity, rather than requiring whole-program reasoning at every call site.  The cost is that an E500 on `bad` is a real failure that downstream consumers (`vera test`, `vera verify`) MUST surface; silently classifying `bad` as verified while `main` reads its contract would break the soundness chain.

**A built-in's call on known values.** The value of a pure built-in's call whose arguments are all *known* is the value the built-in returns for them. The verifier gets it by running the compiled built-in, so what it states is what the program computes: `nat_to_string(42) == "42"` is proved, and so is the precondition of `string_slice("é x", 0, 2)`, while `string_slice("é x", 0, 1)` is refused (**E501**).

- **Which built-ins.** Every pure, non-generic one whose parameters and result are of the types `Bool`, `Int`, `Nat`, `Byte` and `String`, and whose compiled code takes no value from the host. `hash` is not one: it is generic, and its key is random in each run.
- **Which values are known.** A literal of one of those types; a slot or `@T.result` bound to a known value; and a built-in's call, or an operator, on known values. A `let` binds its slot to the value it is given. A call binds each parameter, where the callee's contract reads it, to its argument. A refinement's predicate binds its slot to the value narrowed. `@T.result` is bound to the last expression of the function's body. No other slot is known: one that a destructuring or a pattern binds, a closure's or a handler clause's parameter, a function's parameter in its own body, or the slot of a `let` that narrows its value (an `Int` to a `Nat`, or a value to a refined type). An `if`, a `match` and a block are not known, even where each run gives the same value. Nor is an effect operation's result, an interpolated string, or a user function's result, of which a caller knows what its contract says and that a pure function's calls on equal arguments agree (above).
- **Which texts.** A text that holds a character above U+2FFFF, which the solver's strings do not hold (Section 6.4.3), is known only where a literal is written as the call's own argument.
- **Which calls have a value.** One that returns. A call that stops, on its precondition or on a trap, has none. Nor has one that passes a limit: 65,536 bytes of text in its arguments together, 65,536 bytes of text in its result, 1,000,000,000 units of fuel (WebAssembly instructions, as the runtime counts them), and 64 MiB of memory. Each limit is the call's own, and none is a time, so a verdict does not depend on the machine, on the rest of the program, or on an environment variable.

A call with no value under this rule is read as any other is, and where the solver has no term for it, it is a stand-in, as below.  That is so of every built-in the verifier has no model for (Section 2.6.1 lists those it has), whatever arguments the built-in takes: it has no contract of the program's to describe its result by, as a declared function has ([#2158](https://github.com/aallan/vera/issues/2158)).  The stand-in of a pure built-in's call is equal to another's on equal arguments (above).

**A goal in code a known value shows is never reached.** Premises that contradict each other prove every goal, and a known value can contradict the condition a branch stands under. The rule is that the value of a known call can prove a goal, and it cannot excuse a wrong one by making its code unreachable.

The verifier asks each goal without the known values first, by the path any goal takes. A goal proved so is proved. Any other goal is asked again with the values, and a goal they do not prove has the outcome any unproved goal has. For a goal that only the values prove, the verifier asks whether the premises hold together with them:

- **The premises hold together.** The goal is proved. With `requires(@Int.0 > nat_to_int(string_length(string_lower("abc"))))`, the division `100 / (@Int.0 - 3)` is proved.
- **The premises contradict each other.** A goal that the premises refute without the values, both as it is written and with the known values put in, is refused. With an `@Int` parameter, `if string_length(string_lower("abc")) > 5 && @Int.0 < 0 then { needs_pos(@Int.0 + 1) } else { 0 }` is **E501** where `needs_pos` requires a positive argument: no value of the length makes `@Int.0 + 1` positive there. The proof of any other goal stands only where no run reaches it: the conditions of the branches entered, the function's `requires`, and the known values contradict one another. Elsewhere the answer without the values is the answer, whatever it is. After `let @Nat = string_length(string_lower("abc")); assume(@Nat.0 != 3);`, an `assert` that only this contradiction proves is checked at run time (Tier 3). No run checks the `assume`, and a run gets to the `assert`.
- **The solver does not settle it.** The goal is neither proved nor refused, and is checked at run time (Tier 3).

So a goal that a guard makes right is proved: after `let @String = ""; let @Nat = string_length(@String.0);`, the division in `if @Nat.0 > 0 then { 100 / @Nat.0 } else { 0 }` is proved, though `@Nat.0` is 0 and the branch never runs. A branch that a type alone shows is never entered proves its goals as it does with no known value in sight.

A join or a call that only a known value shows no run gets past (Section 6.4.3) teaches nothing past it, unless a run can avoid it by an enclosing branch, and what is learned is then learned under that branch. The code around it does not read it as one that never returns.

**A built-in's call that no input makes right.** The precondition of a built-in's call is asked one question before these. Where no value of its arguments meets it, with the known values put in, the call is **E501** wherever it is written. The question is asked with what the arguments' own types state and nothing else. No `requires`, `assume`, branch condition or callee's contract (a refined return type included) is read for it, so it does not matter whether the code runs, or what shows that it does not. What a pattern or a destructuring binds, and a closure's parameter, is read with no fact of its type. All three of `if string_upper("a") == "B" then { string_slice("é x", 0, 1) } else { "" }`, `if 1 > 2 then { string_char_code("abc", 4) } else { 0 }` and, with a `@Nat` parameter, `if 1 > 2 then { string_char_code("abcd", @Nat.0 + 4) } else { 0 }` are **E501**. The question is asked of a whole precondition. Where the verifier has no term for some part of one, it asks nothing, and the call is checked at run time (**E532**), though another part may be false at the known values. With a `@Nat` parameter, `string_slice("é x", 1, @Nat.0)` is **E532**: byte 1 is inside `é`, and nothing is stated of whether `@Nat.0` is on a character boundary. A precondition that some value of its arguments meets, or that the solver does not settle, is a goal like any other. `string_char_code("abcd", @Nat.0)` in the last branch is proved, as every other obligation there is, since a literal condition shows that the branch never runs. The precondition of an effect operation's call (`IO.exit`, `Random.random_int`) is asked the same question, so `if 1 > 2 then { IO.exit(256) } else { () }` is **E501** too.

**What the diagnostic says.** Where no input makes a precondition right, or a refinement's predicate at a narrowing, the diagnostic (**E501**, **E505**) says that no input makes the code right, and its fix names both ways out: correct the code, or delete the branch that holds it if it is never meant to run. A goal refused in unreachable code that some input would make right has the ordinary diagnostic, with no counterexample. The diagnostic says that the code never runs only where three things contradict one another: the conditions of the branches entered, the function's `requires`, and the known values. Every run that is there meets all three. A fact that rests on an `assume` is not read, since no run checks one. After `let @String = "abc"; assume(string_length(@String.0) > 5);`, the call `string_char_code(@String.0, 4)` is **E501**, and the run reaches it and stops there. The diagnostic does not say that the code never runs, and its fix is to correct the call and to check the `assume`.

**Stand-ins for what the verifier cannot translate.** A value outside the decidable fragment, such as an effect operation's result (`let @Int = random_int(0, 9);`), a closure applied through `apply_fn`, a generic call, a fold, a `Map` or `Set` built in place, or a `match` on `map_get`'s result, is modelled as a *stand-in*: one constant of the sort of its checked type, named by the expression and read as one term by every pass over it, carrying what its type states and nothing more (`Nat`'s `>= 0`, the translatable conjuncts of a refinement, over any base) ([#1696](https://github.com/aallan/vera/issues/1696); [#764](https://github.com/aallan/vera/issues/764) and [#1199](https://github.com/aallan/vera/issues/1199) for a `let` of an effect operation's result).  The same applies per-component to a tuple destructure whose source cannot be projected, and a call's result is one term per call, equal to another's where both are calls of one pure function on equal arguments (above).  The context translates around a stand-in: an `if` whose condition it stands for holds each branch's facts, a callee's `ensures` among them, under the stand-in and its negation; a `match` arm runs under the negation of every earlier arm's pattern; a call with a stand-in argument keeps its callee's `ensures`; a literal with a stand-in element keeps its length; and a `State` handler whose every clause is `{ resume(x) }` has its body's value.  Three rules govern how obligations over a stand-in classify:

- **A precondition refuted only over a stand-in is checked at run time, in every position.**  A user function's precondition that cannot be proven at a call because an argument is a stand-in is a check the compiled program makes where it evaluates it ([#1480](https://github.com/aallan/vera/issues/1480)): in the function body as in a `requires`, an `ensures`, a `decreases` measure or a refinement predicate, or at a call only the verifier's obligation walk reaches (in an argument of a built-in the verifier does not model, in an interpolated part, in a `handle` body), and for a built-in's declared precondition at any call, a library function's `requires` included.  A precondition refuted only over a stand-in, one that some value of the stand-in satisfies, takes the **E532** Tier-3 demotion above, with that check behind it; one false for every value the stand-in could take is **E501**; and an `assume` about the value discharges either.  A stand-in's model value is not a run.  A call precondition over a binder of a closure, of a quantifier's predicate or of a handler clause, which the verifier reads without its value, is E532 as well, as an argument that does not translate is.  A value is unknown only as far as its binder's type leaves it: code generation guards the bind of a binder declared at a refinement type before anything in its scope runs (Section 2.6.5), so the verifier takes the binder's predicate as a fact about it, and a precondition that predicate entails is discharged: `need_pos(@Pos.0)` after `let @Pos = get(())`, or in a `Some(@Pos)` arm whether or not the scrutinee translates, verifies, and a violating value traps at the bind.  Under a scrutinee that translates, the binder would read the projection its own bind is obligated over, so it is bound to a fresh value equal to that projection, and only a goal that reads the fresh value is given the predicate: the bind's obligation stays the runtime guard.  The predicate is given on the runs where the bind runs (the arm's own pattern matched and no earlier arm's did, and the same of every arm and branch enclosing the `match`) and on no others: in the verifier's translation of the `match`, whose value can carry the binder past the arm, the binder of an arm whose pattern holds a `String` literal inside a constructor, a test that translation does not state, is the projection and carries nothing.  A contract the verifier assumes rather than checks (a callee's `ensures` at the call, the function's own `requires`) states what it says about the projection itself.  A bind that narrows into a refinement over a refinement has no guard and carries no such fact; a binder declared at its payload's own type narrows nothing, and reads what that type states, whatever the base.
- **A goal that holds only from a disclosed fact is Tier 3, not Tier 1.**  A declared-type fact whose own obligation was reported as neither proved nor guarded is not a fact the run established.  A postcondition provable only once it is assumed is reported **E534** and checked at run time; a call precondition in the same position takes the E532 demotion rather than an E501 violation, since no violating model exists.  Disclosure is a property of the **value**, not of the expression that names it ([#1406](https://github.com/aallan/vera/issues/1406), [#1407](https://github.com/aallan/vera/issues/1407)): the demotion is the same whether the disclosed result reaches the goal directly, through a `let` binding or a chain of them, through a projection or a destructure, joined from a branch that discloses on one arm, or taken apart and rebuilt; a value CONSTRUCTED from a disclosed component is disclosed, because the component's fact is what the reconstruction rests on.  A function whose own result is such a value is itself disclosed for its callers, however many forwarding hops separate them (recorded against the function it belongs to, so a `where` helper's disclosure is scoped to its top-level owner and never reaches a same-named helper under a different one), so a wrapper, a pipe or a `where` helper carries the fact's provenance rather than laundering it.  The rule binds every reader of the fact, not only a `match` arm's bindings ([#1413](https://github.com/aallan/vera/issues/1413)): a projected value re-narrowing into a second refinement, and a `let`-destructure's component invariant, are each Tier 3 when the goal *depends* on a fact withheld because the value they read from was disclosed, and Tier 1 still when it does not, the withheld facts being offered back only after a proof without them fails, so a goal that never needed one keeps it.  This rule is **independent of module layout** ([#1399](https://github.com/aallan/vera/issues/1399)): a disclosure made in an imported module demotes its importer exactly as an in-module one does, and transitively along the import graph, so splitting a program across files never turns a Tier-3 truth into a Tier-1 proof.  A module's disclosed set is derived from that module's own verification (the same set `vera verify <module>` reports) and read by its importers; the importer's obligation stream stays its own.
- **An `assert` that is neither proved nor refuted says so.**  A body `assert(P)` the solver cannot settle falls to a runtime check and MUST be reported (**E535**), so the construct that moved the tier count is named, the same disclosure `requires` (E521), `ensures` (E522) and `decreases` (E525) already carry.
- **Refutations over stand-ins are not violations.**  An obligation of any kind (a postcondition, a refined return, a primitive-operation obligation, a narrowing, a call precondition) that *fails* to prove where the refutation rests on a stand-in demotes to a runtime-checked **Tier 3** obligation (`E522` for a postcondition) rather than reporting a definite violation, since a countermodel over an unconstrained stand-in says nothing about the value the program produces (`random_int(1, 9)` never returns `0`, but its stand-in would "witness" a zero divisor).  A refutation rests on a stand-in where the goal mentions one, where the obligation is asked under a branch premise (an `if` condition, a `match` arm's pattern, a short-circuit operand's left side) that mentions one, or where the refuting model's choice for a stand-in is forced by the refutation itself, as when a fact assumed under a condition's stand-in is escaped by choosing the condition false ([#1571](https://github.com/aallan/vera/issues/1571)); a fact a block establishes over a stand-in (an `assert`) leaves a refutation of an unrelated goal the violation it is.  The forced choice is a choice of one value: a refutation tied to a stand-in only through such a fact, by a range of the goal's own inputs, stands even where no run produces the stand-in it needs (after `let @Int = apply_fn(…abs…, @Int.0); assert(@Int.0 == @Int.1)`, a `@Nat` narrowing of `@Int.1` is `E503` with `@Int.1 = -1`), while one that needs the stand-in at a single value (a divisor of `0`) is Tier 3.  Whether a run enters a branch whose condition the verifier does not state is not a choice a refutation may make either: an arm of a `match` on a value with no term, or an arm whose pattern, or an earlier arm's, it reads only in part (`Some("a")`).  So a refutation must stand with what every such branch teaches taken as learned, all of them at once, whatever branches a run enters; where it does not, the obligation is Tier 3 ([#2072](https://github.com/aallan/vera/issues/2072)).  A goal false for every value the stand-in could take is a violation whatever the value.  A proof that *succeeds* despite the stand-in is kept at Tier 1: it holds for every value the constant could take.  A goal over a `Float64` stand-in itself is undecided without the query, as a symbolic floating-point argument of `float_to_int` is: it is Tier 3 whether or not it holds for every float value, since the solver's floating-point search takes seconds to find the countermodel the rule would discard.  A call's result over such a stand-in is not one: it carries its callee's `ensures`, and a goal over it is asked.  A refutation MUST also give every `Byte` it reads a value of its type: one in 0 to 255 ([#2158](https://github.com/aallan/vera/issues/2158)).  It MUST meet a refinement's predicate too at a parameter and at a call's result, where the type is one the program checks values against (Section 2.6.5): a parameter's on entry, and a result's in the callee, before it returns.  So no run reads such a value with the predicate false: a check stops it, or the callee returns nothing, or the call stands in a clause that never runs or in an `assume`, which no run evaluates.  A generic function's result is excepted where its declared type is a type variable that the call gives the refined type: the program does not check it on return, a run can read it with the predicate false, and a refutation need not meet the predicate there.  What it meets is as much of the predicate as the solver reads: where a part is unread, a claim that depends on the value is undecided, as it is over any base, and a refutation of another claim can name a value that only the unread part refuses.  Where nothing checks a type's values, such as those of a refinement over a refinement, a run can go on with the predicate false, and the refutation stands.  The same holds for a refinement over any other base no proof is told of, a function type or `Unit`.  No proof query is given either.  A refutation that needs a `Byte` outside its type is withheld, and the obligation is then decided as any undecided one is.  Over `byte_to_int(@Byte.0)`, `ensures(@Int.result <= 100)` is `E500`, with a counterexample such as `@Byte.0 = 101`, while `ensures(@Int.result <= 255)`, which only the range proves, is Tier 3 (`E522`).  A call reached only where `byte_to_int(@Byte.0) > 300` holds has a precondition no `Byte` breaks, and it is Tier 3 (`E532`), not proved unreachable; it is Tier 1 where another condition on its path is false by its value.  The demotion is per-obligation, not per-function: a genuine violation elsewhere in the same body is still reported.  A value narrowed into a `@Nat` or refined slot is treated alike where it is, or embeds, a placeholder for a `match` binder under a scrutinee the verifier cannot translate, or for a `let` or a destructured component whose value it cannot translate inside a `requires`, an `ensures`, a measure or a predicate: refuted only over the placeholder, the narrowing is Tier 3 behind its guard, or disclosed (`E504`, `E506`) where code generation plants none, rather than refused; refuted for every value the placeholder could take, it is a violation.  This holds at every narrowing: a binding, a constructor sub-pattern's field, and a payload a call argument's type refines (Section 6.4.3).

Distinct effect-op bindings are distinct constants: two `random_int` results are never provably equal.  The variadic `Tuple` pseudo-constructor participates in the decidable fragment: a tuple literal in expression position, and a destructured tuple's components, translate via an on-demand single-constructor datatype sort keyed on the component types ([#747](https://github.com/aallan/vera/issues/747)), so tuple construction and projection are Tier-1-decidable when every component's type and value translate to the decidable fragment (a component of an unsupported type, such as a function value, leaves the tuple unmodelled, and the enclosing obligations fall to Tier 3).

### 6.4.3 Primitive Operation Safety

The verifier checks the contracts the programmer wrote, and **auto-synthesises** a proof obligation at every primitive operation whose well-definedness depends on operand values.  Each is discharged from the surrounding preconditions and path conditions exactly like a call-site precondition check (§6.4.2):

| Operation | Obligation | Code |
|---|---|---|
| `a - b` (Nat) | `a >= b` (no underflow) | E502 |
| `@Int` value into a `@Nat` slot | `value >= 0` | E503 |
| `a / b`, `a % b` (Int / Nat) | `b != 0` | E526 |
| `arr[i]` (`Array<T>`) | `0 <= i < array_length(arr)` | E527 |
| `a + b`, `a * b` (Int / Nat); `a - b` (Int); `-a` (Int, not a literal); `abs(a)`; `a / b` (Int, for `INT_MIN / -1`) | result within the i64 range (no overflow) | E528 |
| `float_to_int(x)`, `floor(x)`, `ceil(x)`, `round(x)` | `x` finite (not NaN / Inf) and its truncated, floored, ceiled or rounded value within i64 range | E529 |
| `string_char_code(s, i)` | `0 <= i < string_length(s)`, the length in bytes, which is the built-in's declared `requires` (§9.6.14) | E501 |
| `clamp(v, lo, hi)`, `float_clamp(v, lo, hi)` | `lo <= hi` (for `float_clamp` the IEEE `<=`, false on a NaN bound), the built-in's declared `requires` (§9.6.10) | E501 |
| `decimal_from_float(f)` | `f` finite (not NaN / Inf), the library function's own `requires` (§9.7.2) | E501 |
| `string_repeat(s, n)` | `string_length(s) * n < 2^31`, the result's size in bytes below what any heap holds, the built-in's declared `requires` (§9.6.14) | E501 |
| `string_pad_start(s, n, fill)`, `string_pad_end(s, n, fill)` | `fill` one ASCII character and `n < 2^31`, the built-in's declared `requires` (§9.6.22) | E501 |
| `array_range(start, end)` | `end - start < 2^28`, eight bytes an element below 2^31 bytes, the built-in's declared `requires` (§9.6.3) | E501 |

**Where an operation is obligated.** An operation is obligated wherever the compiled program evaluates it, and discharged under the facts that hold at that point in the compiled code: a function body; each `requires`, under the clauses before it, which the compiled check has already passed; each `ensures`, after the body; the `decreases` measure, on entry and on a self-recursive tail call's arguments (§5.6.1); and a refinement predicate, once, at its declaration, under only its base type's facts (§2.6). The same holds for a call's precondition (§6.4.2) and for an `@Int` value narrowed into a `@Nat` slot, wherever either is evaluated. An `if` is a premise of its branches, and the left operand of `&&` or `==>` is a premise of its right operand, as the left operand's negation is of `||`'s: the right operand is evaluated only there (§4.6). A built-in whose compiled translation traps outside a domain carries that domain: `string_char_code`, `clamp`, `float_clamp`, and the built-ins whose result's size the arguments decide (`string_repeat`, `string_pad_start`, `string_pad_end`, `array_range`), each declare it as a `requires`, obligated at each call like a user function's (`E501` where it is refuted, or `E532` where the refutation rests on a value the verifier cannot state, or, for `string_char_code` and `string_repeat`, where the string's byte length is not known statically, §6.4.2) and recorded when it is discharged too, since the check it stands for is made at the call rather than in a callee's prologue; the float-to-integer truncations carry `float_to_int`'s domain obligation below.  The declared clause is the built-in's one statement of its domain, and the compiled program checks it as a function's `requires` is checked at entry: the call evaluates its arguments once, left to right, and the clause, compiled over those values, runs before the built-in does, whether or not the verifier proved it, and a false clause stops the call with the precondition's violation (Section 11.8.5; `string_char_code`'s as `string_index_out_of_bounds`).  The built-in's own translation compares its arguments with no bound of its own.  A clause is written so that it is total over every value its parameters can take, with no division, no index and no arithmetic that can overflow an `Int` under the short-circuit evaluation of `&&` and `||`, so the compiled check reads it as the verifier does, over the mathematical integers.

**The point an obligation is discharged at** ([#1925](https://github.com/aallan/vera/issues/1925)).  Within a function body, a fact the verifier learns (a callee's `ensures` and its result's declared type, an `assert`, a `match` arm's pattern facts, an array literal's length) holds from the point the compiled code learns it, in the evaluation order of Section 4.1, and an obligation reads only the facts learned before its own point.  An operation's obligation (a division's divisor, an index, an overflow, a `@Nat` subtraction, an `assert`, a call's precondition, a recursive call's `decreases` measure) sees the facts learned before the operation runs: after its operands or arguments are evaluated, before it.  A call's precondition is checked there, after the last argument and before the callee's body, and a call written inside the precondition is part of that check, so its `ensures` is read by it.  The facts a call's result carries (its callee's `ensures` and what its return type states) are learned when the call returns: an obligation evaluated after that point reads them on the paths that ran the call, and one evaluated before it, an earlier statement or operand, the call's own arguments or the call's own precondition, reads none of them.  A binding's obligation (a `@Nat` or refined slot taking its value) sees the facts up to and including its initialiser's.  A fact learned at a later statement, a later operand or argument, or inside a call an operand feeds, therefore proves nothing about an earlier obligation: on the runs that stop at the earlier one, the later code never runs.  A fact learned inside a `match` arm, an `if` branch or the right operand of `&&`, `||` or `==>` (the arm's pattern facts, a narrowing made there, a callee's `ensures` there) holds only on the runs that evaluate that code, and is never read on a path that did not: an obligation in another arm or branch reads none of it.  The rule is the same where the verifier cannot state when the code runs (a `match` on an effect operation's result, an arm after a pattern it reads only in part): the fact is read in that code and proves nothing outside it, and an obligation outside it that could be refuted only by assuming the code did not run is Tier 3, not a violation.  An obligation after the `match` or `if`, the function's `ensures` included, is discharged when its goal holds on every path that reaches it, each path resting on its own facts (an arm's facts on that arm's path, and whatever else the path learned): with `g` ensuring `@Int.result > 0`, `if @Bool.0 then { g(()) } else { 1 }` proves `@Int.result > 0`, by `g`'s `ensures` on one path and the literal on the other, and with `0` in place of `1` it is refused.  Facts that hold at every point (the function's `requires` and parameter types, an axiom of a function the verifier models, a collection's non-negative size) are read everywhere.  A contract's own obligations are outside the body's order: a `requires` clause's are discharged before the body, under the clauses before it, and an `ensures` clause's after it, so they read every fact that holds once the body has run.  What an `ensures` clause's own evaluation learns is learned after the body, and no obligation of the body reads it, a recursive call's `decreases` included.

**A join with an arm that does not complete** ([#2072](https://github.com/aallan/vera/issues/2072)).  A branch of an `if` or an arm of a `match` whose type is `Never` (a `throw`, an `IO.exit`, a block or a join that ends in one) gives the join no value, so the join's value is the other arms' (Section 4.8 gives its type the same way).  A run that is past the join did not take that arm, and this is a fact learned at the join's end, whether or not the join's value is used: with `if @Int.0 == 0 then { throw(0) } else { () };` before it, `100 / @Int.0` is proved.  It is read as any fact learned there is: by no obligation before the join's end, by none on another path, and, where the join is in a handled body, by none past that body, which is where the `throw` goes.  With no `handle` around the join the function's `ensures` reads it, since a run that threw or exited never reaches the `ensures`.  A join never returns where no run is past it: where every arm is of type `Never`, and where no arm that may return can run under the facts that hold there, whatever decides it (a literal, a `requires`, an earlier `assert` or join, a constructor the scrutinee is known to be).  Nothing is then learned at its end, and an obligation after it is asked as one after a `throw` is.  A call never returns where no run is past it either: its callee's effect row lets it leave another way (it names `Exn`, `IO` or `Diverge`), and what the callee promises of a run that returns is false of every run that reaches the call.  After `if @Int.0 > 0 then { throw(1) } else { () };`, a call whose `ensures` says `@Int.0 > 0` is one.  Where a run can avoid the call by an enclosing branch, the callee's promises are learned under that branch as any call's are, and leave the code after the call in it unreachable; where none can, they are not learned.  A function's premise set (Section 6.8.2) is not contradictory for holding such a join or call.  An expression never returns where something it always evaluates does not, and one that never returns is, as an arm of an enclosing join, an arm that gives no value.  Where the arm's condition rests on a stand-in (Section 6.4.2), or on a pattern the verifier reads only in part, the join's value is a stand-in too, so an obligation over it that is not proved is Tier 3.  An `if` or a `match` inside a contract learns nothing this way.

**The last point a fact is read at** ([#2074](https://github.com/aallan/vera/issues/2074)).  A fact learned in code that a run can skip, or leave before its end, holds only inside that code.  There are three such parts of a function body: the body of a `handle[Exn<E>]`, which a `throw` leaves for the clause (Section 7.5.2); a handler's clause, which runs only if its operation is performed; and a closure's body, which runs only when the closure is applied.  An obligation in the clause, one after the `handle` and the function's `ensures` are proved from no fact learned in the handled body, whether or not that body can throw: with `chk` ensuring `@Int.0 >= 0` and throwing otherwise, `handle[Exn<Int>] { throw(@Int) -> { 7 } } in { chk(@Int.0) }` proves nothing about `@Int.0` after it.  A recursive call's `decreases` is discharged where the call is: a call in the clause or after the `handle` reads no fact from the handled body, and a call inside that body reads the facts learned there before it.  The body of a `handle[State<T>]` runs to its end before the code after the `handle` does, each operation returning into it, so what it learns is read after it as a block's is; where an `Exn` handler encloses the `handle`, the facts end with that handler's body.  A `State` handler's clause runs at its operation, which may be the first thing the handled body does ([#2083](https://github.com/aallan/vera/issues/2083)).  An obligation in the clause is therefore proved from no fact learned in the handled body, before the operation or after it, and is answered as it is where the body learns nothing.  Such a fact is not one that has ended, so it is not offered back as the next paragraph says.  What held before the `handle` is read inside it and after it.

**A goal that holds only from a fact that has ended is Tier 3, not Tier 1, and not a violation**, as one that holds only from a disclosed fact is (Section 6.4.2): the facts are offered back only after a proof without them fails.  The obligation is checked at run time and reported **E544**, or **E506** with the same reason where it is a refinement narrowing; where its site has no runtime check it is disclosed (Section 6.8.1).  One that is refuted with the ended facts as well is a violation.  Facts that have ended can contradict one another, or the branch they are offered in, and every goal follows from a contradiction: such an obligation is Tier 3 and never proved.  To prove it, establish the fact where it is needed: an `if` whose condition states it, a `requires`, or a call outside the handled body to the function that promises it.

To discharge an operation obligation, the programmer encodes the constraint in a precondition (`requires(@Int.0 != 0)`), a guarding `if` (whose path condition holds in the relevant branch), or a refinement type (`{ @Int | @Int.0 != 0 }`).  A function that performs `@Int.1 / @Int.0` with `requires(true)` therefore does not verify cleanly: the unguarded divisor is a compile error (E526).

**Division and modulo** are Tier-1-decidable (the divisor is a concrete integer term), so an unguarded `a / b` whose Tier-1-translatable divisor admits a zero counterexample is a compile error (E526); a divisor beyond the translatable fragment (a fresh-scope slot in a closure or handler clause, an opaque effect result, a solver timeout) degrades to a runtime-guarded Tier-3 obligation instead, while a manifest zero divisor is E526 in any position.  (Float division is exempt: `f64.div` by zero yields inf/NaN, not a trap.)  **Array indexing** depends on `array_length`, which the SMT layer models as an *uninterpreted* function (§6.3.2), so bounds reasoning is beyond Tier 1 unless the length is pinned.  The verifier therefore tiers the obligation: it proves the bound at **Tier 1** when a literal length, refinement, precondition, or path condition pins the length; reports a compile error (**E527**) when the index provably exceeds a statically-known length (e.g. `[1, 2, 3][5]`); and otherwise (a dynamic, opaque length) degrades to a runtime-guarded **Tier 3** obligation (counted in `vera verify --json`, never a silent pass).  An index inside a closure body, quantifier predicate, or handler-clause body is walked under a fresh (empty) slot scope; one that depends on a captured length or fresh slot is reported as a runtime-guarded **Tier 3** obligation (beyond the fresh scope's decidable fragment, with the codegen bounds-check backing it), while a literal-only shape still classifies exactly (a manifest out-of-bounds literal is a loud E527). An index in a quantifier *domain* or a handler *body* (enclosing-scope positions) is tiered at full precision like any direct-position index; lifting the fresh-scope sites to a Tier-1 proof is the Tier 2 work in [#427](https://github.com/aallan/vera/issues/427).  Indexing applies to `Array<T>` only; indexing a `String` is a type error (E161).

The `@Nat` obligations (E502 / E503) carry the most nuance, spanning many binding sites.  The verifier emits an E502 obligation `lhs >= rhs` at every `@Nat - @Nat` subtraction site (see [#520](https://github.com/aallan/vera/issues/520)), and an E503 obligation `value >= 0` where an `@Int` value narrows into a `@Nat` **binding** slot: `let`, call-argument, effect-operation-argument, constructor-field, top-level match-bind, and literal-tuple-destructure sites (see [#552](https://github.com/aallan/vera/issues/552)), plus the generic-instantiation, ADT sub-pattern, non-literal-destructure, and cross-module imported-constructor sites (see [#747](https://github.com/aallan/vera/issues/747)), and the function **return** position, where an `@Int` value (including an `if`/`match` tail) narrowing into a `@Nat` return is obligated `result >= 0` under the body's path conditions (see [#758](https://github.com/aallan/vera/issues/758)), and a `@Nat` position a construction writes a value at, at any depth: a tuple component, a constructor field, an array element, a `Set` element, a `Map` key or value (§2.6.4, see [#1943](https://github.com/aallan/vera/issues/1943)).  The codegen mirrors the subtraction obligation and the `@Nat` binding and return sites with runtime guards: every concrete site (`let`, destructure, match-bind, sub-pattern, concrete constructor field, concrete call-argument) plus **generic function-formal calls**, which guard the argument at a formal the checker instantiated at `@Nat`, read from the argument's recorded target: the specialization is named from the arguments' own types, so its formals do not carry an instantiation the expected type fixed.  Every `@Nat` narrowing at a **pattern bind** (`let`, match bind, tuple destructure, constructor sub-pattern at any nesting depth) or at a **boundary** (call argument, closure argument / return, the function return position, a constructor field concrete or generic-instantiated, a tuple component at construction and at destructure, a BUILT-IN effect operation's argument) is runtime-guarded.  What stays unguarded is a **clamping builtin**, `string_slice`, whose `@Nat` index arguments code generation does not guard because the builtin CLAMPS them to `[0, len]` (#475), so a negative becomes a valid `0` and no invalid `@Nat` propagates (an index the verifier refutes, a negative literal among them, is `E503` as at every narrowing; one it can neither prove nor refute is disclosed `E504`, and the roster is `_NAT_ARG_UNGUARDED_BUILTINS`), and a **user-declared effect operation's argument**, whose row is refused at check (`E340`) so no run reaches it.  At a **tuple component at construction**, the built-in `Tuple` carrier's layout has no per-field `@Nat` metadata, so the component's target type is read from the threaded target-type table, which the narrowing guard reads ([#1416](https://github.com/aallan/vera/issues/1416)).  The **tuple-destructure** component's narrowing, and a constructor sub-pattern's, read the component's sources on both sides ([#1503](https://github.com/aallan/vera/issues/1503)): the argument that built the component where the source is a constructor application (read through blocks, `if`s, `match`es, `handle`s, an index into an array built here, and nested constructor patterns), and the declared type of the constructor's field where the source is opaque.  The same rule decides when a refined component binding may assume its source's type as a fact: only where every source of the component is opaque.  The **generic-instantiated constructor field** and a **built-in effect operation's argument** are guarded: the field reads its instantiation from the argument's own recorded target (the same table `_nat_binding_target` consults to decide the obligation exists), and an operation reads its declared formals from the registry the checker typed the call against ([#757](https://github.com/aallan/vera/issues/757), [#754](https://github.com/aallan/vera/issues/754)).  A user-declared effect's operation argument is obligated and unguarded, but a row naming the effect is refused at check (`E340`), so no run reaches it. A tuple is checked in BOTH directions ([#1416](https://github.com/aallan/vera/issues/1416)): on the way in at construction and on the way out at destructure.  The §2.6.5 PREDICATE is guarded at every construction-position component ([#1426](https://github.com/aallan/vera/issues/1426)), namely a constructor field (concrete or generic-instantiated), a tuple component (including a nested tuple's own components), an array element, a `Set` element `set_add` adds, and a `Map` key and value `map_insert` inserts, by the same lowering the pattern binds use, read from the one site table both the verifier and code generation consult; a violating `Set` element or `Map` key traps with `Refinement violation in set element insert` or `Refinement violation in map key insert` ([#1861](https://github.com/aallan/vera/issues/1861)), and those two checks bind the refinement as the program writes it, as a closure argument's does (§6.7).  A store checks a refinement over a scalar base (`Int`, `Nat`, `Float64`, `Bool`, `Byte`) and no other: a refinement over an `Array`, a `String`, a data type or a function type at any of these positions is disclosed `E506` (§2.6.5).  At a `Set` element and a `Map` key the check binds the refinement as written, so one a generic alias writes over its own type parameter (`type Wrapped<T> = { @T | … }` at `Wrapped<Int>`) has no binder there and is disclosed `E506` too, though its resolved base is a scalar (§2.6.5).  A store checks the component's own refinement and not a tuple component below it; a component below it is decided where it is written (§2.6.4), `verified`, `E503` or `E505`, and one the solver neither proves nor refutes is disclosed `E506`.  A refined value's own predicate (its head) is checked once, where the value reaches its position (a `let`, a call argument, a store, a return): for an `if` or `match`, at the outermost join, so a construction that is a leaf of a join has no head check of its own.  The guard is emitted for the refinement BASES the lowering can compare: a base that is itself a refinement, or one that erases at run time, is guarded nowhere and is disclosed `E506` instead (a function boundary refuses it outright with `E618`, since there the verifier would otherwise be promising a check).  The SIGN direction is guarded at an array element and a `Map` value too ([#1440](https://github.com/aallan/vera/issues/1440)), and the predicate at the `State` write boundaries ([#1439](https://github.com/aallan/vera/issues/1439)) and at a `get` clause's `resume` argument ([#1542](https://github.com/aallan/vera/issues/1542)), so every construction position and every write boundary is checked in both directions.  EVERY built-in effect operation's argument is guarded at its op-call site, from the declared formals the checker typed the call against (see [#754](https://github.com/aallan/vera/issues/754)), the `State` write boundaries (see [#1203](https://github.com/aallan/vera/issues/1203)) and the `Exn` `throw` payload, which also carries the §2.6.5 refinement-predicate guard (see [#1268](https://github.com/aallan/vera/issues/1268)), included, not only those.  Division, modulo, and array indexing follow the same auto-synthesis pattern ([#680](https://github.com/aallan/vera/issues/680)); lifting dynamic or closure-captured array bounds from a runtime-guarded Tier 3 to a Tier-1 proof is part of the Tier 2 verification work in [#427](https://github.com/aallan/vera/issues/427).

**Integer overflow** ([#798](https://github.com/aallan/vera/issues/798)).  `@Int` is a signed 64-bit machine integer and `@Nat` its non-negative half (§2.2); the machine's `+` / `-` / `*` wrap at the i64 boundary, and Vera's do not: like `@Nat` underflow and signed-division `MIN / -1`, an overflowing operation is a *partial* operation that **traps** at run time, so each `@Int` / `@Nat` `+` / `-` / `*` carries an obligation that the result stays in the i64 range.  It is classified at the operands' **common type** (`@Int` if either operand is `@Int`, since `@Nat <: @Int`, else `@Nat`), not the possibly-narrowed result type (an `@Int.0 + 1` stored into a `@Nat` slot is still an `@Int` add), and the class decides one thing: a `@Nat` subtraction is the underflow obligation (E502) above, never a high-overflow.  A literal is an `Int` (§4.2), so `@Nat.0 + 1` and `@Nat.0 - 1` are `@Int` operations and carry this obligation.  `abs(a)` carries it too: its result for `a = -2^63` is `2^63`, past the range.  So does the negation `-a` of an `Int`, which is `0 - a`: a negated literal is that literal's value (§4.2) and carries none, and the negation of a `Nat` cannot leave the range.  A two-check mirrors array indexing: the result provably in range → **Tier 1**; provably out of range (e.g. a literal `9223372036854775807 + 1`, or `@Int.0 + 1` under `requires(@Int.0 == 9223372036854775807)`) → a compile error (**E528**); otherwise (dynamic operands) a runtime-guarded **Tier 3** trap.

**String length** ([#802](https://github.com/aallan/vera/issues/802)).  Vera strings are UTF-8 byte sequences and `string_length` returns the **byte** count, but Z3's string theory (SMT-LIB 2.6) models strings as sequences of Unicode **code points**: its `Length` counts code points, which disagrees with the runtime on every multibyte character (`string_length("é")` is `2`, not `1`).  `string_length` is therefore modelled at **Tier 1** only for a **known** string, one the verifier has the value of (Section 6.4.2), whose exact byte length it knows; on any other argument it defers to a runtime-guarded **Tier 3** obligation (Z3's string theory has no byte-length operator).  The boolean predicates `string_contains` / `string_starts_with` / `string_ends_with` stay **Tier 1**: UTF-8 is self-synchronising, so a valid substring / prefix / suffix matches at the byte level exactly when it matches at the code-point level.  The other byte/offset-sensitive string builtins (`string_slice`, `string_index_of`, `string_char_code`, `string_chars`) are not translated to Z3 and fall to **Tier 3**, but for a call of `string_slice` or `string_char_code` on known values, which has its value (Section 6.4.2).  Z3's string-sort alphabet only reaches U+2FFFF, and its Python binding silently stores any higher code point as the literal's *escape text* rather than the character, so a literal containing a code point **above U+2FFFF** is unusable in the `z3.StringVal`-based predicate translation (`string_contains` / `string_starts_with` / `string_ends_with`) and defers to **Tier 3** there, instead of letting a predicate match phantom escape bytes the runtime never sees.  `string_length` is unaffected by this one: it takes the bytes of the *decoded* literal, so an astral literal's length stays **Tier 1**.  A **lone surrogate** (U+D800–U+DFFF) defers on **both** paths: `z3.StringVal` stores it as phantom escape text just like the astral case, and, since it has no UTF-8 encoding at all, `string_length`'s byte count cannot be taken either.

**Numeric type conversions** ([#807](https://github.com/aallan/vera/issues/807)).  Three Float64 builtins are modelled at **Tier 1**.  `float_clamp(v, lo, hi)` is pure Float64 and modelled **unconditionally** as the faithful WASM `f64.min(f64.max(v, lo), hi)`, which is NaN-propagating and ±0-correct.  Z3's own `fp.min` / `fp.max` *diverge* from WASM here (SMT-LIB returns the non-NaN operand and leaves ±0 implementation-defined, whereas WASM propagates NaN and pins the ±0 sign), so a naive `fpMin` / `fpMax` model would be **unsound**: it would prove `!float_is_nan(float_clamp(NaN, …))`, which the runtime refutes.  `float_clamp` is partial in its bounds only: its declared `requires`, `lo <= hi` (§9.6.10), is obligated at each call as the table above says, and the model of its value does not assume it, so a call whose precondition is not proved gains no fact from it; a NaN `v` within valid bounds is not a failure, and the model gives NaN for it as the runtime does.  `int_to_float(n)` and `float_to_int(x)` cross the Int↔Float boundary, and Z3's *symbolic* Int↔Real↔FP reasoning is **unreliable**: it returns spurious counterexamples that do not satisfy their own constraints, non-deterministically across timeouts.  These are therefore modelled at Tier 1 **only for a concrete (constant-foldable) argument**, where Z3 is merely constant-folding; a symbolic argument defers to a sound **Tier 3** (the guiding principle: defer to Tier 3 what Z3 cannot soundly model).  `int_to_float` is total (`f64.convert_i64_s` never traps).  `float_to_int` is **partial** (it traps, as `float_conversion`, Chapter 11, Section 11.8.5, on NaN / ±Inf / out-of-i64-range), so a concrete argument additionally carries the domain obligation above (a provable violation is a loud **E529**), and a symbolic argument's Tier-3 obligation is guarded by that check.  `floor`, `ceil` and `round` make the same check after `f64.floor`, `f64.ceil` or `f64.nearest`, and carry the same obligation over the rounded value.  `float_to_string` truncates nothing: it prints every `Float64` (§9.6.11, [#1978](https://github.com/aallan/vera/issues/1978)), so neither it nor a `show` or interpolation of a `@Float64` carries an obligation.  (The results of the four format/parse Float64 builtins (`float_to_string`, `parse_float64`, `decimal_from_float`, `decimal_to_float`) remain **Tier 3** by necessity: Z3's string theory cannot format or parse a float, and the two `Decimal` conversions are functions of the standard library that the verifier does not model.)

**Refinement predicates at a call argument** (§2.6.4).  A refinement the caller must establish is obligated wherever the value enters a refined slot, and that includes the refinements a parameter's type writes on a **component**: an ADT payload, a tuple component.  Those are *assumed* by the callee, which is verified once for every caller, so the value's own positions must establish them: the argument (a closure's included), a `let` binder, a pattern binder, a constructor field, a tuple component, an array element, a `Set` element, a `Map` key or value, an effect-operation argument, and the function's return slot, the last of which is what makes the rule transitive.  A construction is excluded only where its own site raises the obligation, which at a pattern binder is a construction written as the binder's component itself.  The discharge is a solver query with the source's component invariants as premises, withheld when that source's producer was disclosed.  The tiering follows the guard rather than the site: the boundary guard reaches a parameter's own refinement and its tuple components only (§2.6.5), so an undischarged payload or array-element obligation is `tier3_unguarded`/`E506`.  An undischarged tuple-component obligation is a guarded Tier 3 only where code generation takes the tuple apart: a function's or a closure's entry, a return, and an argument applied to a function value.  At every other position (a `let` binder, a pattern binder, a constructor field, a tuple component, an array element, a `Set` element, a `Map` key or value, an effect-operation argument) it is `tier3_unguarded`/`E506` (§2.6.5).

Runtime traps for unguarded primitives are Vera-native: each trap carries a kind label (`divide_by_zero`, `out_of_bounds`, etc.), a per-kind Fix paragraph naming the precondition that would have prevented it, and a source backtrace, so a missing static guarantee is still a recoverable signal.

### 6.4.4 SMT Solver Integration

VCs are translated to SMT-LIB format and solved by Z3:

1. **Tier 1 VCs** (decidable fragment): sent directly to Z3. Z3 returns `unsat` (VC is valid), `sat` (VC is invalid, with counterexample), or `unknown`. Each invocation is bounded to **10 seconds** by default to prevent pathological blowup on adversarially crafted contracts. Tier 1 contracts that time out fall to Tier 3.
2. **Tier 2 VCs** (with hints, not implemented): the compiler provides additional axioms from `assert` statements and lemma functions. Z3 has a timeout of 10 seconds. In the reference compiler, contracts requiring hints fall to Tier 3.
3. **Tier 3 fallback**: if Z3 returns `unknown` or times out, the VC is compiled as a runtime check.

### 6.4.5 Counterexample Reporting

When Z3 finds a counterexample (a VC is invalid), the compiler reports the specific input values that violate the contract, each under the slot reference the function's signature gives it, the scope a `requires` that rules it out is written in; where the diagnostic stands in a body that binds one of those names again (a `let`, a `match` binder, a closure parameter), the line may read the name as another value, and the header says whose names they are, `Counterexample (the function's inputs, as its signature names them):`:

For `private fn foo(@Int -> @Int)` with `ensures(@Int.result > @Int.0)` and the body `@Int.0`:

```text
[E500] Error at example.vera, line 3, column 3:

      ensures(@Int.result > @Int.0)
      ^

  Postcondition does not hold in function 'foo'.
    Counterexample:
        @Int.0 = 0
        @Int.result = 0

  The SMT solver found concrete input values for which the postcondition is false. This means the function body does not satisfy its ensures() contract for all valid inputs.

  Fix:

    Resolve the mismatch between the function body and its contract: fix the implementation so it satisfies this ensures() clause, strengthen requires(...) if the counterexample is outside the intended input domain, or weaken/change ensures(...) if the postcondition overstates the intended guarantee.

  See: Chapter 6, Section 6.4.1 "Verification Condition (VC) Generation"
```

A counterexample's values, the fix computed from them, and the trial inputs `vera test` generates depend only on the program and the compiler, never on what the process verified or tested before. Where the values cannot be reproduced within the solver's budget, they are withheld, and the line under the header says so: `A counterexample was found; its values are withheld because they could not be reproduced.`

## 6.5 Runtime Contract Checking

When a contract cannot be verified statically (Tier 3), the compiler inserts a runtime check:

```text
-- For a requires clause:
if !precondition {
  trap("Precondition violation in function_name: requires(@Int.0 > 0)")
}

-- For an ensures clause:
let @ReturnType = body_result;
if !postcondition {
  trap("Postcondition violation in function_name: ensures(@Int.result > 0)")
}
@ReturnType.0
```

Runtime contract violations cause a WASM trap with a diagnostic message.

The compiler MUST emit a warning for each runtime-checked contract. The code names the cause: E521 for a precondition outside the decidable fragment, E522 and E523 for a postcondition whose body or expression is, E524 for a postcondition that timed out, E525 for a termination metric, E520 for a generic function with no concrete instantiation, E532 for a call-site precondition, E534 for a contract that holds only from a disclosed fact, E544 for one that holds only from a fact that has ended (Section 6.4.3), and E535 for an assertion. A precondition with a quantifier gives:

```text
warning: [E521] Warning at example.vera, line 3, column 3:

      requires(forall(@Nat, array_length(@Array<Int>.0), fn(@Nat -> @Bool) effects(pure) { @Array<Int>.0[@Nat.0] > 0 }))
      ^

  Precondition in 'first_positive' uses constructs outside the decidable fragment, or reads a value whose type does. Contract will be checked at runtime.

  The contract expression, or a predicate of a refined type it reads, contains constructs that cannot be translated to SMT (e.g., pattern matching, effect operations, quantifiers).

  See: Chapter 6, Section 6.8 "Summary of Verification Tiers"
```

## 6.6 Lemma Functions

> **Status: Not implemented.** Lemma functions are part of Tier 2 verification ([#427](https://github.com/aallan/vera/issues/427)) and are not supported by the reference compiler.

A lemma function is a `pure` function whose sole purpose is to establish a fact for the verifier. Its body must type-check and its contract must verify, but it is never called at runtime:

```vera
private fn lemma_sum_positive(@Nat, @Nat -> @Unit)
  requires(@Nat.0 > 0 && @Nat.1 > 0)
  ensures(@Nat.0 + @Nat.1 > @Nat.0)
  effects(pure)
{
  ()
}
```

Lemma functions are declared with the same syntax as regular functions. The compiler recognises that a function whose body is `()` and whose return type is `Unit` with non-trivial contracts is a lemma, and does not emit code for it.

To use a lemma, call it in an `assert`:

<!-- vera:template name="uses-the-lemma" sample="let @Int = 0;"
private fn lemma_sum_positive(@Nat, @Nat -> @Unit)
  requires(@Nat.0 > 0 && @Nat.1 > 0)
  ensures(@Nat.0 + @Nat.1 > @Nat.0)
  effects(pure)
{
  ()
}

private fn example(@Nat, @Nat -> @Unit)
  requires(@Nat.0 > 0 && @Nat.1 > 0)
  ensures(true)
  effects(pure)
{
$fence
  ()
}
-->

<!-- vera:in template="uses-the-lemma" -->
```vera
assert(lemma_sum_positive(@Nat.0, @Nat.1) == ());
```

After this point, the verifier knows that `@Nat.0 + @Nat.1 > @Nat.0`.

## 6.7 Contract Inheritance

When a function type is used as a parameter, the caller can rely on the contracts of the concrete function passed:

<!-- vera:skip-parse category="FRAGMENT" reason="type SafeDiv = fn(...) + fn apply_div" -->
```vera
type SafeDiv = fn(Int, { @Int | @Int.0 != 0 } -> Int) effects(pure);

private fn apply_div(@Int, @Int, @SafeDiv -> @Int)
  requires(@Int.1 != 0)
  ensures(true)
  effects(pure)
{
  @SafeDiv.0(@Int.0, @Int.1)
}
```

The refinement on `SafeDiv`'s **second** parameter serves as the contract. The call passes `@Int.1` into that refined position, so the compiler verifies `@Int.1 != 0` at the call site. `@Int.1` is `apply_div`'s first `@Int` parameter, and the fact follows from the precondition. Where the solver can neither prove nor refute such an argument, the run-time check stands at the call too, against the function type's parameter, for every form of the function value (a slot, a call's result, a join), since the closure that runs can declare a wider parameter (Section 2.8, rule 5) and check nothing at its entry; where the closure declares the refined parameter itself, its entry check runs as well, after the call's ([#1861](https://github.com/aallan/vera/issues/1861)).  The argument's refined tuple components are checked at the call too, each refinement as the program writes it, so a predicate reads its binder by the base it was written over (`@Count.0` for `type Count = Int`).  A refinement on a payload or an element below the argument, and one a generic alias writes over its own type parameter (`type NonEmptyOf<T> = { @Array<T> | … }`, whose binder the call cannot name), is checked at no call, and is disclosed `E506`.  An argument that is a `handle` expression's value is checked as any other argument is, its head and its refined tuple components at the call, and a construction inside the handle that builds it is checked where it is stored ([#1542](https://github.com/aallan/vera/issues/1542)).  A closure literal applied in place is checked at its own entry, which checks exactly the function type's parameter, and the call adds no check of its own.

## 6.8 Summary of Verification Tiers

![Three-tier verification: each contract obligation goes to Z3 with a ten-second default budget. Unsat is verified (Tier 1) and sat is a vera verify error with a counterexample, unless the countermodel rests on a stand-in for a value the verifier cannot translate, which counts as unknown; unknown or timeout becomes a Tier 3 runtime check compiled where the obligation arises, whose violation traps with E800 and a source backtrace, or, where no check can be emitted, a disclosed warning or the E538 error, counted in no tier. Tier 2, hints from assert axioms and lemmas, is specified but not implemented.](../assets/diagrams/tiers.svg)

| Tier | Scope | Solver | Timeout | Failure mode |
|------|-------|--------|---------|--------------|
| 1 | Z3 quantifier-free decidable fragment: linear integer + real arithmetic, bool, strings (Z3 `String` sort), uninterpreted sorts/functions (length, **array literals and indexing via `index_<T>` functions**, [#667](https://github.com/aallan/vera/issues/667)).  No single SMT-LIB logic name covers all of these; QF_UFLIRA is the closest standard logic (integer + real + uninterpreted functions, without strings); strings are a Z3-specific extension. | Z3 | 10 seconds | `vera verify` error with counterexample; falls to Tier 3 on unknown or timeout |
| 2 | Extended: quantifiers, lemma/assert hints ([not implemented](https://github.com/aallan/vera/issues/427)) | Z3 with hints | 10 seconds | Falls to Tier 3 |
| 3 | Runtime | None (checks emitted as code) | N/A | Runtime trap; a site no check can evaluate is disclosed instead and counted in no tier (§6.8.1) |

The ten-second figure is the DEFAULT per-query budget, not a fixed property of the
language: `vera verify --timeout-ms N` sets it for one run and `VERA_Z3_TIMEOUT_MS`
for an environment, in that precedence. This matters for reading a Tier 3: an
obligation whose proof lands near the budget is Tier 1 on a fast host and Tier 3 on
a slow one, so raising the budget is what distinguishes a claim that needed more
time from one the solver can never see through.

When the solver has worked on one obligation for more than two seconds, `vera verify`
and `vera test` write one line to stderr that names the function, what the solver is
asked about it, the place, and the budget. An obligation has at most one such line in a
run. Obligations of one kind that start at the same line and column count as one. The
line is not a diagnostic: it changes neither stdout, the `--json` envelope nor the exit
code. `vera verify --quiet` writes no such line.

Tier 1 knows two facts of every array's length: it is non-negative, and it times the bytes the verifier takes one element to hold is below the allocator's request limit (Chapter 12, Section 12.5.2). An array that is not empty lies in one block the allocator handed out, of at least its length times the bytes one element takes. An empty array has length 0, and may have no block at all (Chapter 11, Section 11.12.1). So the bound holds of both. The size the verifier takes is the one its model of the array fixes, which for some arrays is one byte, the smallest size any element takes, and smaller than the element's own (Chapter 9, Section 9.6.1 states the bound and which arrays it is stated with one byte for).

A fully Tier 1-verified program has the strongest guarantee: the contracts hold for all inputs. A program with Tier 3 contracts may fail at runtime if the contracts are violated.

`vera verify` reports a one-line summary:

```text
$ vera verify tests/conformance/ch06_assert_assume.vera
OK: tests/conformance/ch06_assert_assume.vera
Verification: 9 verified (Tier 1), 3 runtime checks (Tier 3)
Reconciliation: 3 of 3 runtime checks (Tier 3) found in the compiled module
```

The last line is the reconciliation's (Section 6.8.1), printed when the program claims a runtime check.  That program contains an `assume` statement. An assumption reaches no tier (see the table below), so the summary line does not count it: `vera verify` reports it with a W003 warning (Section 6.2.6), and `vera verify --json` counts it in the `assumptions` field of its `verification` object.

### 6.8.1 Obligation Vocabulary

Every obligation this chapter describes ends in exactly one of the first four states below; the remaining rows name adjacent concepts that are easily mistaken for them. The middle column is the `status` field `vera verify --json` reports for that obligation, so the words used in prose and the machine output are the same set.

| Word | `--json` status | Meaning |
|------|-----------------|---------|
| **proved** | `verified` | Tier 1. Z3 discharged the obligation; it holds for every input. Counted in `tier1_verified`. |
| **runtime-guarded** | `tier3`, `timeout` | Tier 3. Not proved, but the compiler emitted a guard that traps on violation. Counted in `tier3_runtime`. A call precondition over a binder of a closure, a quantifier's predicate or a handler clause lands here (`E532`, Section 6.4.2), as does one refuted only over a stand-in for a value the verifier cannot translate, in every position. |
| **unguarded** | `tier3_unguarded` | Neither proved nor guarded. Counted in no tier, and reported as a warning (`E504`, `E506`, `E539`, `E540`, `E543`), or, for `E538`, as an error that refuses the program (§6.8.2). An obligation lands here where its site is one no runtime check can evaluate, and the warning's rationale is that site's reason: a `decreases` on an `Exn` row, an `ensures` on a function that returns a `String` or an `Array`, a refinement over a refinement, and the like. So does one whose proof is not counted, because its function's premises contradict one another (`E538`, `E539`) or are not shown to be satisfiable (`E540`): §6.8.2. |
| **refuted or unprovable** | `violated` | The obligation did not discharge and the compiler refuses the program. Two ways in: Z3 returned a concrete counterexample, or the goal is false for every value a stand-in for a value the verifier cannot translate could take (Section 6.4.2). Both report `violated`, which is why the diagnostic says a call *may* violate the precondition rather than that it does. A compile error (`E500`, `E501`, `E502`, `E505`, …), counted in no tier. |
| **assumed** | none | An `assume` statement (Section 6.2.6), not an obligation: the fact is taken on trust rather than discharged, so it reaches no tier. It draws a W003 warning and is counted in the `assumptions` field. It is an unsound escape hatch. |
| **tested** | none | `vera test` generates inputs from the contracts and runs them through WASM. A distinct activity rather than a tier: it samples inputs, it does not quantify over them. |
| **specified, not implemented** | none | Carried by the `Status:` callouts in this specification and collected in the [implementation-status appendix](../docs/implementation-status.md). |

The counts partition accordingly: `total == tier1_verified + tier3_runtime`. A `violated` or `tier3_unguarded` obligation is discharged to no tier, so it appears in the `obligations` array and in the diagnostics, but in neither count.

Every obligation site is listed once, before verification and code generation, as a row of one table both read: the verifier records each row exactly once, and code generation emits a check for each row a runtime check can evaluate and for no other.  Where one written site is evaluated at several places (a measure at the entry and at each self tail call, a predicate at each guard that lowers it, a `State` clause at each operation call), each place is a row and the site has one obligation, whose status is the worst of its places' and whose description names the place that decided it.  A runtime-guarded claim is held to the compiled module.  `vera verify` compiles the program as `vera compile` does and joins each obligation with the checks the module holds by the rows they share: a refined parameter's guard answers the narrowing at each call's argument, a `requires` check the precondition at each call that reaches its function, a measure's checks its evaluation at each tail call.  A `tier3` or `timeout` obligation with a row the module holds no check for is an E541 error, since the claim is not true of the compiled module, and a check whose row no obligation records is a W004 warning.  A program code generation refuses fails `vera verify` with that refusal, except a program holding typed holes (Section 4.17), whose verification stands without the join and carries a W005 warning that its runtime checks were not reconciled.  `vera verify --no-reconcile` verifies without compiling.

### 6.8.2 Premise Consistency

A proof is worth no more than the premises it rests on, and a contradictory premise set entails every goal.  Before any obligation of a function is trusted, its premise set MUST be checked for satisfiability; where it has no model, every obligation in that function that would otherwise have been PROVED is reported `tier3_unguarded` rather than `verified`, because none of them was discharged against a reachable state.  An obligation that reached any other verdict keeps its own status and its own code: a contradiction can manufacture a proof and nothing else, so `violated`, `tier3`, `timeout` and `tier3_unguarded` were each reached for a reason the contradiction did not supply ([#1451](https://github.com/aallan/vera/issues/1451)).

The check is stated in two layers, because the two causes ask the reader for different things.

**The author's layer** is everything the program asserts without proof: the parameters' declared types, their refinement predicates, the `requires` clauses, and every top-level `assume`.  An `assume` (§6.2.6) is taken on trust rather than discharged, which makes it a premise in exactly the sense that matters here: `assume(@Int.0 < 3); assume(@Int.0 > 5);` is the same garbage-in as `requires(@Int.0 > 5 && @Int.0 < 3)`, and both MUST be read by this check.  REFUTED here means no call can reach the body under the program's own premises, so nothing in it was verified against anything. That is **E538**, an error, and the demotion above.  The program is refused.  A refutation is what the refusal rests on, not an unsatisfiability the check merely failed to rule out: where this layer is undecided the program stands, however contradictory its premises may in fact be.  The diagnostic is placed at a BEST-EFFORT site (the first top-level `assume` when the function has one, and otherwise the first non-trivial `requires`), and that placement is not an attribution: the screen establishes only that the premise set as a WHOLE has no model, so the clause named may be one that is perfectly satisfiable on its own.  The refuted object is the whole author layer, and the reader checks all of it: the `requires` clauses, every top-level `assume`, and the parameters' declared types and refinement predicates.  Naming the clause that contributes the contradiction requires an unsat core over that layer, which the screen does not compute.

**The full premise set** adds every fact the verifier itself derives: an assumed callee postcondition, a refined return's predicate, a declared-type fact read off a constructor sub-pattern.  A call that never returns (Section 6.4.3) adds nothing that would contradict the rest: its callee may leave by its effect row, so its `ensures` is no claim that the call returned.  Satisfiable at the author's layer and unsatisfiable here means the contradiction needs at least one derived fact: **E539**, with the same demotion.  E539 also covers the case where the author's layer could not be decided, since neither can be blamed on the author's clauses.  That is usually the program disagreeing with itself (an `assume` or a `requires` that no callee's contract permits), and the remedy is to weaken one of them; only where no such premise is at fault is the derived fact the compiler's.  The diagnostic therefore names the contradiction rather than declaring an internal error.  A `violated` obligation already on record is left alone, since a contradiction cannot manufacture a refutation.

Where the full set is refuted and the author's layer is neither proved satisfiable nor refuted inside the budget, the contradiction cannot be attributed to either.  The function is demoted just the same, and reported under **E539** with the diagnostic saying that the premise at fault could not be determined and how to obtain the attribution.  **E538** requires a REFUTATION of the author's layer, never an undecided one: a refusal names the clause to weaken, and `unknown` names nothing.  That is also what keeps acceptance checkable: refusing on an undecided attribution would leave the same program refused under one budget and accepted under a larger one, where the layer answers *satisfiable*.  A larger budget may turn an acceptance into the attributed refusal, which is the direction every Z3-backed diagnostic in this chapter already moves in, and never the other way.

A generic function is screened through its INSTANTIATIONS.  A still-generic signature has no SMT sort for its type parameters, so there is nothing to screen until a call monomorphizes it; the check runs on each clone, and a `forall` generic that nothing instantiates is reported uninstantiated (`E520`, counted in no tier) rather than refused.  Nothing is certified either way; what such a program does not get is the refusal.

A branch's own path condition is NOT part of either layer.  An `if` or `match` arm whose guard cannot hold under the precondition is *unreachable*, not contradictory: its obligations are discharged under that guard by construction, and demoting the function for it would report the program's shape as a defect.  So the check is per *function*, not per *path*, and a `tier1_verified` count may still contain an obligation proved inside an arm no call can enter.

A Tier-1 proof under premises OUTSIDE the decidable fragment requires those premises to be SHOWN satisfiable.  "Not refuted" is not the same claim as "has a model", and on a nonlinear premise the solver may answer *unknown* to both questions, in which case an obligation recorded `verified` was discharged against a premise set nobody has exhibited a model of, and a contradictory one entails it.  The screen ends in one of three states.  Where it REFUTES the premise set, the demotion and the codes above apply.  Where it establishes a model the tier stands: the first stage answers *satisfiable*, or the second does and its model extends to the whole premise set.  That extension has a route per regime below, and the summary is not one condition: a **rank** axiom is dropped by the second stage, so its `sat` extends only when the quantified and quantifier-free halves share no uninterpreted symbol; a **totality** or an **element** axiom is not dropped but carried as ground instances, so its `sat` extends whether or not the halves share symbols, and they routinely do, since the axiom constrains a symbol the quantifier-free premises are about.  Where it does neither, AND the premises are not ENTIRELY inside the fragment §2.6.1 defines, every obligation the function would have proved is reported `tier3_unguarded` under **E540**, a warning: nothing is refuted, so nothing is refused, but nothing is certified either.  The test is an allowlist (linear `Int` and `Real` arithmetic, comparisons, boolean connectives and the conditional, the datatype operations, the array and string operations this chapter lists, the uninterpreted constants and functions the translation mints, and the quantified axioms the screen installed under a regime), and anything else is outside: a floating-point or bit-vector term, nonlinear arithmetic in any theory, a quantified premise the screen installed under no regime, an operation the list does not name.  A classifier whose unlisted case would be a false Tier 1 MUST fail closed.

Premises INSIDE the fragment keep their tier on an undecided screen.  The quantified premises a `decreases` measure installs are the verifier's own rank axioms, consistent by construction and neither written nor simplifiable by the author, so reading their *unknown* as "not established" would withdraw Tier 1 from ordinary recursive programs to close a hole none of them has.

One consequence is disclosed rather than hidden: for a function whose premises leave the fragment, `tier1_verified` MAY differ between runs of the same compiler on the same program, because the solver need not answer an undecidable query the same way twice.  `ok` does not vary with it (nothing here refuses a program), and the warning says which function and why.

Only a REFUTATION refuses, and only of the author's layer.  An undecided satisfiability check has established nothing, so it names no clause to weaken and the program stands: the distinction §6.8 draws everywhere else between "could not decide" and "decided against".  Demotion is the weaker act and has the wider trigger: a refutation demotes, and so does an undecided screen over premises outside the decidable fragment, under the rule above.  Inside the fragment an undecided screen changes nothing at all.

The refutation is sought in two stages, because one budget cannot serve both.  The first asks the WHOLE premise set under a short budget: a contradiction that propagates is refuted there whatever else is in the context.  The second asks the premise set's **quantifier-free subset** under the full query budget; a refutation on a subset is a refutation on the whole, so this is sound, and it is affordable precisely because the quantified facts (the rank axioms a `decreases` measure installs) are what make a satisfiability question undecidable at any budget.  Between them they reach both a contradiction that propagates and one that needs real search, such as `@Int.0 * @Int.0 == 2 * (@Int.1 * @Int.1)` over `0 < @Int.0, @Int.1 < 60`.  Reaching is not deciding: that second query is nonlinear integer arithmetic, where *unknown* is a legitimate answer at any budget, and the solver need not give the same answer twice for the same query.  So a contradiction of that kind MAY be refuted and MUST NOT be relied on to be; what is guaranteed is that the question is asked, at the full query budget, of a premise set the quantified facts cannot make undecidable on their own.

The second stage is asked only where the first decided nothing.  A model of the whole premise set is a model of every subset of it, so a first stage that answers *satisfiable* has already answered for the subset; asking again would spend the full query budget to be told what is known.  Nothing is lost by the restriction, since an unsatisfiable quantifier-free subset is still reached wherever the first stage fails to decide.

Stage 2 is not merely sound but **refutation-complete**, and what makes it so depends on the SHAPE of each quantified premise.  A quantified axiom the verifier installs is recorded, where it is installed, under one of three regimes.

A **rank** axiom relates one symbol's value at two points (`rank(accessor(x)) < rank(x)`), so no finite set of ground instances captures it.  Stage 2 drops these, and a `sat` it returns establishes a model of the whole premise set only when the quantified and quantifier-free halves share no uninterpreted symbol, which is checked FOR THAT RUN rather than assumed: the rank symbol is fresh, so a model of the quantifier-free part extends by interpreting it as structural depth.

A **totality** axiom constrains one application's value, pointwise: `length(x) >= 0`.  Stage 2 does not drop it: it carries the axiom's ground instances on the `f(t)` terms the quantifier-free premises mention.  A model of those premises together with those instances extends to the axiom itself by choosing the symbol's value freely everywhere else, so the completeness holds without any disjointness condition.

An **element** axiom constrains each element of one sequence, pointwise, by ranges alone: `forall i. 0 <= i < length(s) => -2^63 <= index(s, i) <= 2^63 - 1`, the range an `Array<Int>` parameter's type states of its elements (§6.4.2), at any depth of a data type the element holds.  Stage 2 carries its ground instances at every index term `index(_, t)` the quantifier-free premises mention.  A model of those premises together with those instances extends to the axiom, because `index` is free at every point no ground term names and an element whose every `Int` position is `0` satisfies every range at once.  A refinement's predicate stated of the elements, or a nested array's, is not of this shape: the first may have no value, and the second is still quantified once instantiated.

A quantified premise under NO regime is foreign to the screen, and its presence puts the premises outside the fragment: the screen has no answer for it, so nothing in the function is certified on a stage-2 `sat`.  The regime MUST be read from what the installation recorded and never inferred from a symbol's name; an unrecognised axiom MUST be treated as foreign.

Any future quantified premise reopens the design of this screen, and so does any future SORT or theory.  A Tier 2 hint ([#427](https://github.com/aallan/vera/issues/427)) is the live candidate for the first: a quantified fact that is not a rank axiom, or a rank symbol occurring in an ordinary premise, makes the residual real: a contradiction refutable only through a quantified fact, that does not propagate inside the first stage's budget, would go undetected.  The second is the same question one theory over, and the allowlist above is where it lands: `str.substr` and `str.to_int` are inside it while the solver is INCOMPLETE on both, so an *unknown* under them would be undecidability rather than slowness.  Neither is reachable as a premise (every string builtin that would introduce one leaves the fragment earlier and is disclosed (`E521`) with no premise behind it), but a sort or operation admitted here without that check would repeat the case that made this an allowlist.

An UNSAT precondition is an **error**, at the definition.  A premise set with no model admits no argument, so it constrains no behaviour: there is nothing for a tier to describe, and a language whose contracts are its source of truth does not accept a declaration whose contract says nothing.  The signal belongs where the clause that is wrong is, rather than at a call site that may be in another module or may not exist yet.  Its sibling `E539` stays a warning, because the premise at fault there can be a derived one the author does not directly control.

The call sites answer separately, and MUST continue to: a call to a MONOMORPHIC function whose precondition has no model reports the ordinary `E501`.  Through a `forall` generic callee the same call is only disclosed (`call_pre` at Tier 3, `E532`), and that leaves a gap this rule does not close for a callee whose definition this run never sees.

## 6.9 Limitations

| Limitation | Issue |
|-----------|-------|
| Tier 2 verification (Z3-guided with `assert`/lemma hints) is specified in §6.3.2 and §6.6 but not implemented; contracts requiring hints fall to Tier 3 | [#427](https://github.com/aallan/vera/issues/427) |
| The `invariant(...)` clause on `data` declarations is specified in §6.2.3 but not implemented; every documented form fails with `[E130] no <DataName> bindings in scope`.  Use refinement types (Chapter 2, §2.6) for the same effect on constraint-bearing data values. | [#686](https://github.com/aallan/vera/issues/686) |
