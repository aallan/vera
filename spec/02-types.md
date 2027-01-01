# Chapter 2: Types

## 2.1 Overview

Vera's type system is the primary mechanism for constraining the space of valid programs. It combines:

- Primitive and compound types
- Algebraic data types (ADTs)
- Parametric polymorphism
- Refinement types (types with logical predicates)
- Function types with effect annotations

Every expression in a Vera program has a statically determined type. There is no type inference for top-level function signatures; all types must be explicitly declared. A `let` binding declares its type too (Section 4.7). Within a function body, inference fixes the type arguments of a generic call or constructor (Sections 4.2 and 5.9).

## 2.2 Primitive Types

| Type | Description | Size | Range / Values |
|------|-------------|------|----------------|
| `Int` | Signed 64-bit integer | 8 bytes | -2^63 to 2^63 - 1 |
| `Nat` | Non-negative integer | 8 bytes | 0 to 2^63 - 1 |
| `Bool` | Boolean | 1 byte | `true`, `false` |
| `Float64` | IEEE 754 double | 8 bytes | Standard double-precision |
| `String` | UTF-8 string | Variable | Immutable, heap-allocated |
| `Byte` | Unsigned 8-bit integer | 1 byte | 0 to 255 |
| `Unit` | Unit type | 0 bytes | `()` |
| `Never` | Bottom type (no values) | None | Uninhabited |

A `String` is well-formed UTF-8, by the Unicode Standard's table of well-formed byte sequences (the one `bytes_to_string` holds bytes to, §9.6.11). No pure built-in returns a `String` that is not, alone or inside a value: the built-ins whose declared `requires` calls `string_is_char_boundary` take a position only on a character boundary (§9.6.13), and the decoders `base64_decode` and `url_decode` hold the bytes they decode to `bytes_to_string` (§9.6.16, §9.6.17).

`Nat` is a refinement of `Int`: it is equivalent to `{ @Int | @Int.0 >= 0 }`. It is represented as the `Int` it refines, a signed 64-bit integer, holding the non-negative half of that integer's range. The compiler recognises `Nat` as a built-in alias and optimises accordingly.

### 2.2.1 `Int` and `Nat` compatibility

`Int` and `Nat` interoperate in both directions, but the two directions sit at different layers of the type system:

- **`Nat <: Int` is a formal subtyping rule** at the *type* level. It follows from refinement subtyping (§2.6.2, §2.8 rule 3): `Nat` is `{ @Int | @Int.0 >= 0 }`, and a refined type is always a subtype of its base.  Use a `@Nat` anywhere `@Int` is expected, with no `nat_to_int` call and no source-level conversion.  The widening is a no-op at the *value* level as well: a `@Nat` is an `@Int` whose value is non-negative, in the same representation, so it is read as an `@Int` unchanged and nothing is checked where it is.
- **`Int -> Nat` is not a formal subtyping rule** (it is explicitly excluded by §2.8 rule 5: "no other subtyping").  Instead, the type checker permits the flow as a **verifier-mediated relaxation**: the narrowing requires `@Int.0 >= 0`, and the type checker emits a verification obligation that the contract verifier (Tier 1) discharges via Z3 from the surrounding context (`requires`, `if` conditions, prior `assert`s).  If the obligation cannot be discharged statically, it falls to a runtime check (Tier 3).  The relaxation applies where a value can be checked: a scalar, a construction's component, a data value's.  It never applies inside a function type, whose parameter and result hold no value, so `fn(@Nat -> @Int)` does not fit `fn(Int -> Int)` nor `fn(@Int -> @Int)` fit `fn(Int -> Nat)` (**E190**).  The implementation note in §2.8 documents this relaxation alongside the formal rules.

The distinction matters because of §0.2.2 ("no implicit behaviour"): `Nat <: Int` is a true formal subtyping rule consistent with the principle (it's a logical consequence of refinement subtyping, not an implicit conversion); `Int -> Nat` is a verifier-mediated convenience that's syntactically silent but semantically verified: the verifier is the explicit check, not the syntax.

The practical implication for user code: do **not** insert `nat_to_int` defensively.  A `@Nat` read as an `@Int` needs no conversion, and an `@Int` such as `array_length`'s result flows into a `@Nat` position as the verifier-mediated narrowing above, statically discharged or guarded at runtime.  `nat_to_int` is the identity and is never needed to widen; it is needed only where an operation on `@Nat` values is meant to give an `@Int` that may be negative: `nat_to_int(@Nat.1) - @Nat.0` is an `@Int` subtraction, while `@Nat.1 - @Nat.0` is a `@Nat` one, which traps where it would go below zero (§4.4).

`Never` is the type of expressions that never produce a value (e.g., functions that always diverge or branches that are statically unreachable). `Never` is a subtype of every type.

### 2.2.2 Zero-size types are declaration-only

`Unit` is zero-size: a `Unit` value occupies no bytes and compiles to no runtime local. A `Unit`-typed binding may be **declared** (a `@Unit` function parameter or a handler clause's `@Unit` operation parameter erases cleanly from the ABI), but it cannot be **materialised**:

- Reading a zero-size slot (`@Unit.0`) is a checker error (**E182**) in every binding form: function parameters, handler-clause operation parameters, and closure parameters alike, and so is a postcondition's reference to a zero-size result (`@Unit.result`). The unit value has exactly one spelling: the literal `()`.
- A `let` binding of a zero-size type (`let @Unit = put(5);`) is a checker error (**E183**): the binding could never be read, and sequencing is the expression statement's job (`put(5);`).
- An array of a zero-size element type is a checker error (**E135**), as are a `Map` whose key or value type is zero-size and a `Set` of a zero-size element type (container entries are raw, unboxed values with no representation to store or load), a `Map` whose value type is an `Array`, which no map operation stores, and a `Map` whose key type or a `Set` whose element type is any type but the ones Section 9.4.3 lists. The rule is applied where the type is written, at a map or set operation whose component only inference gives, and at each instantiation of a generic whose component is a type parameter, at the call that chooses it. Instantiating a type parameter that is *read* at `Unit` is a checker error (**E206**, §2.7). A built-in reads the type parameters its lowering holds a value of: a prelude combinator those its body reads (`option_unwrap_or`'s `T`, `option_map`'s `A`), and `array_fold` its accumulator's `U`.

A zero-size value is still a value, with exactly one inhabitant, and every operation over one that the checker accepts has its meaning. Its operands are evaluated, in order, for their effects. `()` equals `()`, so `==` gives `true` and `!=` gives `false` (it is `Eq`, §9.8.1, and the verifier proves it). `show` gives `"unit"` and `hash` gives `0`. A `match` on one takes its first arm, since every pattern over it (a wildcard or a binder) matches. So `IO.print("a") == IO.print("b")` prints `ab` and is `true`.

These rules key on representation, not on the name `Unit`: a `Future` transparently wrapping a zero-size payload (`Future<Unit>`) is rejected the same way, while boxed shapes with a real runtime representation (`Option<Unit>`, a tag plus a pointer) are ordinary values.

On the legal side of the line, a `@Unit` parameter is declared and satisfied with the unit literal:

<!-- vera:run fn="use_poll" stdout="7" -->
```vera
private fn poll(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

public fn use_poll(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  poll(())
}
```

`poll` declares a `@Unit` parameter (legal, since it erases from the ABI) and the call site supplies the literal `()`; neither body ever reads a `@Unit` slot.

## 2.3 Compound Types

### 2.3.1 Tuple Types

<!-- vera:template name="named-type" sample="Int"
type Example =
$fence
;
-->

<!-- vera:in template="named-type" -->
```vera
Tuple<Int, String, Bool>
```

Tuples are fixed-size, heterogeneous ordered collections. There is no empty tuple: `Tuple<>` is a parse error, and the zero-size type is `Unit`.

Tuple elements are accessed by type-indexed slot references within the destructured binding (see Chapter 3).

### 2.3.2 Array Types

<!-- vera:in template="named-type" -->
```vera
Array<Int>
```

Arrays are fixed-size, homogeneous, immutable ordered collections. Array length is known at runtime and accessible via the `array_length` built-in.

Array elements are accessed by integer index: `@Array<Int>.0[3]` accesses the element at index 3 of the nearest `Array<Int>` binding.

### 2.3.3 Option Type

<!-- vera:in template="named-type" -->
```vera
Option<Int>
```

`Option<T>` is a built-in algebraic data type equivalent to:

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data Option<T> {
  Some(T),
  None
}
```

It represents a value that may or may not be present.

### 2.3.4 Result Type

<!-- vera:in template="named-type" -->
```vera
Result<Int, String>
```

`Result<T, E>` is a built-in algebraic data type equivalent to:

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data Result<T, E> {
  Ok(T),
  Err(E)
}
```

It represents a computation that may succeed with a value of type `T` or fail with an error of type `E`.

## 2.4 Algebraic Data Types (ADTs)

User-defined algebraic data types are declared with the `data` keyword:

```vera
private data List<T> {
  Cons(T, List<T>),
  Nil
}
```

```vera
private data Tree<T> {
  Leaf(T),
  Node(Tree<T>, Tree<T>)
}
```

```vera
private data Color {
  Red,
  Green,
  Blue
}
```

Rules:

1. The type name MUST begin with an uppercase letter, and MUST NOT be a built-in type name (`Array`, `Map`, `Set`, `Future`, `Tuple` or a primitive type name) or the name of a prelude data type (§8.4.1; E158).
2. Constructor names MUST begin with an uppercase letter.
3. Constructor names MUST be unique within the data declaration (E184), and across the file's `data` declarations (E159; §8.5.5).
4. ADTs may be recursive (a constructor may reference the type being defined), but the recursion MUST be **regular**. In a declaration `N<P…>`, every occurrence of `N`, or of any type mutually recursive with it, MUST supply each type argument as either a **bare parameter of `N`**, or a type that does **not mention any parameter of `N`** at all. An argument that wraps a parameter inside another type constructor is rejected with **E129**.

   `data List<T> { Cons(T, List<T>), Nil }` passes the parameter along unchanged. `data Expr<T> { Lit(T), Add(Expr<Int>, Expr<Int>) }` uses a closed argument, and `data Decl { D(Body<Int>) }` with `data Body<T> { B(T, Decl) }` mixes the two across a mutually recursive pair; all three are regular. `data Nest<T> { N(Nest<Option<T>>), Z }` is not: `Option<T>` wraps the parameter, so each level's argument is larger than the last and the chain of instantiations (`Nest<Int>`, `Nest<Option<Int>>`, `Nest<Option<Option<Int>>>`, …) never repeats. Nothing that reasons over the type structurally can terminate on one: equality, code generation and verification each need the set of instantiations to be finite.

   An occurrence of the declaration's **own** name must additionally keep its parameters in their original positions: `data R<A, B> { CR(R<B, A>), ZR }` is rejected. A permutation does stay finite, but it multiplies (five parameters reach 610 distinct instantiations), and the rule this section states is reuse unchanged and in order. Across a mutually recursive pair there is no such ordering to keep, since each member's parameters are its own.

   The condition is on the *arguments*, so it applies wherever a group member occurs, including inside a carrier's type argument: `data Av<T> { CV(Array<Av<Option<T>>>), ZV }` is rejected, while `Array<Av<T>>` is regular.
5. ADTs may be parameterised by type variables.
6. Type parameters are introduced by `<A, B, ...>` after the type name.
7. Each constructor is a distinct variant. Constructors with fields carry positional data.
8. ADTs are immutable: there is no way to modify a value after construction.

### 2.4.1 ADT Invariants

> **Status: Not implemented.** The `invariant(...)` clause on `data` declarations is specified here and does not work in the reference compiler. Every documented form fails with `[E130] no <DataName> bindings in scope`, because the slot environment for the invariant predicate is not wired up.  Tracked in [#686](https://github.com/aallan/vera/issues/686).  Refinement types (Section 2.6) are the working alternative for expressing constraints on data values.

An ADT may declare an invariant that all values must satisfy:

<!-- vera:skip-check category="FUTURE" code="E130 E200" reason="the data invariant clause is not implemented yet (#686), so vera check reports E130; is_sorted is defined elsewhere (E200)" -->
```vera
private data SortedList<T>
  invariant(is_sorted(@SortedList<T>.0))
{
  SCons(T, SortedList<T>),
  SNil
}
```

The contract verifier checks the invariant at every construction site.  The reference compiler parses the form and fails it in type checking with E130, so it checks nothing, and refinement types (§2.6) are the working alternative.

## 2.5 Function Types

Function types include parameter types, return type, and effect annotation. The parameter and return types are written without the `@` a slot declaration carries:

<!-- vera:skip-parse category="FRAGMENT" reason="a bare function type, not a declaration" -->
```vera
fn(Int, Int -> Int) effects(pure)
```

<!-- vera:skip-parse category="FRAGMENT" reason="a bare function type, not a declaration" -->
```vera
fn(String -> Unit) effects(<IO>)
```

<!-- vera:skip-parse category="FRAGMENT" reason="a bare function type, not a declaration" -->
```vera
fn(Array<T>, fn(T -> Bool) effects(<E>) -> Array<T>) effects(<E>)
```

The effects clause is mandatory: a function type without one is a parse error (E002).

Function types are first-class: functions can be passed as arguments, returned from functions, and stored in data structures.

## 2.6 Refinement Types

A refinement type constrains a base type with a logical predicate:

<!-- vera:in template="named-type" -->
```vera
{ @Int | @Int.0 > 0 }
```

This denotes the type of integers greater than zero. The `@Int.0` in the predicate refers to the value being refined.

More examples:

<!-- vera:template name="listed-types" sample="Int"
type Example = Tuple<
Unit
, $line
>;
-->

<!-- vera:in template="listed-types" -->
```vera
{ @Int | @Int.0 >= 0 && @Int.0 < 100 }       -- integers in [0, 100)
{ @Array<Int> | array_length(@Array<Int>.0) > 0 }   -- non-empty integer arrays
{ @String | string_length(@String.0) <= 255 }  -- strings of at most 255 bytes
```

**Predicate well-formedness.** The predicate `P` is type-checked exactly like a contract predicate (Chapter 6): it MUST evaluate to `Bool`, and its operands are typed by the ordinary expression rules of Chapter 4. A predicate that is not `Bool`, such as the bare value `{ @Int | @Int.0 }`, is rejected with error `E126` (the refinement counterpart of `E123` for a non-`Bool` `requires()` and `E124` for a non-`Bool` `ensures()`), and an ill-typed predicate such as `{ @String | @String.0 < 3 }` is rejected by the offending operator's own rule (here `E142`, comparing a `String` with an `Int`). The predicate binder `@T.0` is the sole slot in scope, bound to the base type `T`. The predicate is checked in an isolated scope, so it cannot reference bindings from a surrounding function body or handler clause (any other slot reference is `E130`), regardless of where the refinement is written.

This rule applies at **every** position where a refinement type can be written: type-alias bodies, function and anonymous-function signatures, constructor fields, effect and ability operation signatures, `let` and destructure annotations, `match` binding patterns, `forall`/`exists` binder types, handler state and clause-parameter annotations, and `with`-clause state updates, including refinements nested inside type arguments (`Array<{ @Int | P }>`) or function-type components.

**A predicate is defined on its whole base type.** Every §2.6.5 guard evaluates the predicate on the value it is handed (at a boundary no proof reaches, any value of the base type), so each operation in the predicate must be defined for every such value. One that traps for some value of the base type makes an ill-formed type: `{ @Nat | @Nat.0 - string_length("abcde") > 0 || @Nat.0 == 3 }` subtracts one `Nat` from another past zero at `3`, a value its second disjunct admits, so a guard handed `3` traps instead of accepting it. A subtraction with a literal operand is an `Int` subtraction (§4.2, §4.4), defined at every `Nat`, so `{ @Nat | @Nat.0 - 5 > 0 || @Nat.0 == 3 }` is well-formed and its guard accepts `3`. The verifier discharges the predicate's operations once, at the refinement's declaration (§6.4.3), under only the facts its base type carries and the predicate's own control flow, and reports an operation that is not defined there, where it is written, rather than at each use. An `if` guards its branches, and the left operand of `&&`, `||` or `==>` guards the right one, which is evaluated only where the left does not determine the result (§4.6). The ill-formed type's membership is written `{ @Nat | @Nat.0 >= 5 && @Nat.0 - string_length("abcde") > 0 || @Nat.0 == 3 }`, or `{ @Nat | if @Nat.0 >= 5 then { @Nat.0 - string_length("abcde") > 0 } else { @Nat.0 == 3 } }`.

One rule is relaxed inside a refinement predicate over a `@Byte` base: an integer literal compared against a `Byte`-typed operand is typed against `Byte` rather than `Int`, so `{ @Byte | @Byte.0 < 10 }` is well-typed. This is literal-typing-from-context (the same rule by which the literal `7` satisfies a `@Byte` parameter, §4.2), not an implicit numeric coercion (§0.2.2), and the comparison has a defined `i32` runtime-guard lowering (§11). In a general expression a `@Byte`-versus-integer-literal comparison remains `E142`. The allowance is keyed to the predicate's **own base** (resolved through aliases): a `Byte`-typed operand inside an `@Int`-based refinement (for example `{ @Int | b(@Int.0) < 10 }` where `b` returns `@Byte`) is `E142`, and a predicate nested inside another (through a `forall`/`exists` binder type) uses its own base, not the enclosing predicate's. The allowance covers comparison only: `@Byte` arithmetic inside a predicate (`{ @Byte | @Byte.0 + 1 < 10 }`) is rejected with `E140`, exactly as in any other expression, since `Byte` is excluded from arithmetic at type-check time.

### 2.6.1 The Decidable Fragment

Refinement predicates MUST be drawn from the following decidable logic fragment:

**Allowed in predicates:**
- Integer literals and slot references of numeric type
- Arithmetic: `+`, `-`, `*` (where at least one operand of `*` is a literal)
- Comparison: `==`, `!=`, `<`, `>`, `<=`, `>=`
- Boolean connectives: `&&`, `||`, `!`, `==>`  (where `==>` is logical implication)
- Conditional: `if P then { A } else { B }` over allowed sub-expressions, whose condition guards each branch (§2.6)
- Calls to these built-in functions, which the verifier models:
  - `array_length`, `map_size` and `set_size`: a size, known to be non-negative and nothing more
  - `abs`, `min` and `max` over `Int`, and `nat_to_int` and `byte_to_int`, each the identity
  - `string_contains`, `string_starts_with` and `string_ends_with`
  - `float_is_nan`, `float_is_infinite` and `float_clamp`, and the constants `nan()`, `infinity()`, `pi()` and `e()`, each the `Float64` the call returns
  - `eq` and `compare`, as `==` and the `Ordering` comparison (§9.8)
  - `int_to_float` and `float_to_int`, with a constant argument only
- A call to a function the program declares, modelled by its contract alone: its result is a value its `ensures` describes (§6.4.2)
- `true`, `false`
- Parenthesised sub-expressions

**Not allowed in predicates (static verification):**
- Any other function call, bar a built-in's call on known values, whose value the verifier has (§6.4.2): `nat_to_string(42)` is one, and so is `nat_to_string(@Nat.0)` where the value narrowed is known.  `string_length` is not allowed over any argument but a known string: it counts bytes, which the solver's string length does not, so `{ @String | string_length(@String.0) > 0 }` is checked at run time (Tier 3).  `map_contains` and `set_contains` are others
- Non-linear arithmetic (e.g., `@Int.0 * @Int.1`)
- Quantifiers (`forall`, `exists`)
- Array element access
- String content inspection other than the three string calls above

Its integer part is quantifier-free linear integer arithmetic (QF_LIA) extended with uninterpreted size functions, which is decidable, and Z3 handles it efficiently.  The string and `Float64` calls are decided in Z3's string and floating-point theories.

Predicates outside this fragment may appear in contracts (Chapter 6) where they are handled by Tier 2 (guided verification) or Tier 3 (runtime fallback).

### 2.6.2 Refinement Subtyping

A refined type `{ @T | P }` is a subtype of `{ @T | Q }` if and only if the implication `P ==> Q` is valid (holds for all values). This is checked by the SMT solver.

A refined type `{ @T | P }` is always a subtype of the base type `T` (since `P ==> true`).

The base type `T` is equivalent to `{ @T | true }`.

### 2.6.3 Type Aliases with Refinements

Type aliases can capture commonly used refinements:

```vera
type PosInt = { @Int | @Int.0 > 0 };
type NonEmptyArray<T> = { @Array<T> | array_length(@Array<T>.0) > 0 };
type Percentage = { @Int | @Int.0 >= 0 && @Int.0 <= 100 };
type Octet = { @Int | @Int.0 >= 0 && @Int.0 <= 255 };
```

Type aliases are transparent for refinement subtyping: `PosInt` and `{ @Int | @Int.0 > 0 }` are the same type for subtyping purposes.

However, at the **head** of a slot name a type alias creates a distinct namespace for slot references (see §3.8): `@PosInt.0` counts only `PosInt` bindings, not `Int` bindings. Inside a type **argument** the alias resolves instead, so under `type Cnt = Int` a parameter written `@Option<Cnt>` binds `Option<Int>` and is referenced `@Option<Int>.0` (§3.8.1).

A refinement's base MAY itself be refined.  `type Small = { @Pos | @Pos.0 < 10 }` over `type Pos = { @Int | @Int.0 > 0 }` is a **refinement chain**, and membership in it is the **conjunction of every predicate in the chain, applied to the same value**: a `Small` is an `Int` that is both `> 0` and `< 10`.  Each level binds its own name (the inner predicate is written about `@Int`, the outer about `@Pos`), and both denote the one value being narrowed, so the levels are conjoined rather than composed.  The base's intrinsic invariant is contributed **once for the whole chain**, not once per level: a chain bottoming out in `@Nat` carries `>= 0` a single time.

The conjunction is what every rule in §2.6.4 is stated about.  It is the goal discharged at each narrowing site, the predicate an `E505` names, and the fact a refined **return type** publishes to a caller as an implicit postcondition.  Whether the refinement is one the verifier models is decided at the **primitive the chain bottoms out in**, never at an intermediate refinement, so a chain over `@Int` is modelled, a chain over `@Byte` is Tier 3 for cause 2 of §2.6.4, and a **concrete** narrowing into either is decided by substitution exactly as it is for a single refinement.  A chain with one level is that single refinement, so the rule subsumes it.  The base must be one the verifier models, and each level's predicate is **stated** to the solver in its translatable part.  A level that calls something outside the decidable fragment (cause 3 of §2.6.4) is stated with that sub-expression a stand-in for a value the solver may choose, so a refutation that rests on the stand-in is undecided, never a counterexample naming a value the type forbids (cause 4 of §2.6.4).  An obligation the stated part proves is Tier 1; one it cannot decide is Tier 3, and the runtime guard behind it is what holds.

An alias's body may name an alias declared after it: an alias body sees every alias of its namespace, wherever it is declared, except one on a cycle of mentions with it that is declared after it, and a data type is in scope wherever it is declared.  So `type A = B;` above `type B = Int;` makes `A` an `Int`, in a type argument, a constructor field, a function signature and an effect's or an ability's operation signature alike.

A type alias MUST eventually resolve to a concrete type: the chain of alias definitions MUST be acyclic. The requirement is structural over every representation-expanding position of the definition: the target's own name, references nested inside type arguments at any depth (`type F = Future<F>`, `type L = Array<L>`, `type A = Future<Array<B>>`), including arguments the generic alias does not use, and refinement bases. A cyclic alias is rejected with error `E132`. (Recursion *is* permitted where an indirection bounds the expansion: through an `ADT` declared via `data`, which is a heap pointer, and through function-type parameter or return positions, since a function value is a table index, so `type FA = fn(FA -> Int) effects(pure);` is accepted.)

### 2.6.4 Predicate Verification

The type checker treats a refined type as its base for assignability (it permits a base value to flow into a refined slot) and **defers the predicate proof to verification**. The verifier discharges the predicate as a Tier-1 proof obligation at every site where a value narrows into a refined slot:

- let bindings (`let @PosInt = ...`)
- call arguments, where a formal is refined (`f(...)`)
- a refinement written on a **component** of a type (an ADT payload, a tuple component), at every position that gives a value that type: a call argument, a closure argument (`apply_fn`), a `let` binder, a pattern binder (a destructure's, a `match` arm's, a sub-pattern's), a constructor field, a tuple component, an array element, a `Set` element, a `Map` key or value, an effect-operation argument, and the function's return position
- constructor fields, where a field is refined (`Ctor(...)`)
- effect-operation arguments
- match bindings (`match v { @PosInt -> ... }`)
- tuple destructure components
- the function's **return position** when the declared return type is refined

A refined **parameter** is, conversely, *assumed* to satisfy its predicate inside the body, which is sound because every call site discharges the obligation. If the solver finds inputs violating the predicate, verification fails with error `E505` and a counterexample. A discharge proved from the surrounding `requires` clauses, path conditions, or an already-refined source carries no runtime cost.

That assumption extends to refinements written *inside* the parameter's type: a `consume(@Option<PosInt>)` reasons about its payload as `> 0` without re-deriving it, and it is verified once for every caller, so the caller must establish the payload. The obligation is therefore raised at **every position that gives a value a type whose components are refined**: the argument (a closure's as well as a named call's), a `let` binder, a pattern binder (a destructure's, a `match` arm's, a sub-pattern's), a constructor field, a tuple component, an array element, a `Set` element, a `Map` key or value, an effect-operation argument, and the function's own return slot. Covering all of them is what makes the rule closed rather than local: a value cannot acquire the declared type anywhere without being asked for it, so no position can publish a component invariant it did not establish, and a chain of wrappers cannot launder one. The single exclusion is a value **constructed** here, whose own construction site raises the obligation; it holds only when every value-producing leaf constructs, since a branch join with one constructed arm establishes nothing about the other. At a pattern binder the exclusion is narrower: only a construction written as the binder's component itself is taken apart there, so a component that is a join or a block of constructions is obligated at the binder.

A value given a type meets that type at every position, at every depth. A recursive data type writes its refinements at every level of a value of it, so where a value is given such a type at a position whose own type does not state them (a `Chain<Int>` given `Chain<Small>`), the obligation is not only the first level's: the recursive position below it (the tail) is obligated too, held to the data type whole, which stands for every level below it ([#1930](https://github.com/aallan/vera/issues/1930)). A value whose own type states them there (a `Chain<Small>` passed on as a `Chain<Small>`) owes nothing at the position. A value meets a recursive data type exactly when its own level meets what the type states there and each recursive component meets the type. Both directions follow. A component bound out of a value of the type, by a `match` pattern (a sub-pattern's included) or a destructure, carries the level the type states of it, so a function over a `Chain<Pos>` may read of its tail's head that it is `> 0`. A value built by constructors meets the type when every level written meets it, so `Link(1, Link(2, End))`, bound at `Chain<Int>` and then given `Chain<Pos>`, meets it at its tail. A value whose levels are known neither way (a `Chain<Int>` parameter given `Chain<Small>`, or a construction with a level of unknown value) is not known to meet the type there; since no check reads below a value's head (§2.6.5), its narrowing is refused (`E505`) where a level refutes the type, or otherwise disclosed with an unguarded `E506`, never accepted in silence.

A value written in place is decided where it is written, at whatever depth. A literal or expression written as a component of a construction (a tuple component, a constructor field, an array element, a `Set` element, a `Map` key or value, the value `async` is given, nested to any depth) at a position whose type states a refinement or a `Nat` there is an obligation of that component, put to the solver as a value written at the position itself is: what the verifier decides of it does not depend on how many constructions enclose it or on which container stores it. `Tuple(Some(Green), 0)` given `Tuple<Option<NotRed>, Int>` proves its `Green` as `Some(Green)` given `Option<NotRed>` does, and `set_add(set_new(), -1)` given `Set<Nat>` is refused (`E503`) as `let @Nat = -1;` is. Tier 3 applies to such a component only where the solver reaches no verdict on it ([#1943](https://github.com/aallan/vera/issues/1943)).

The discharge is a proof obligation like any other, never a comparison of declared types. A value declared `Option<PosInt>` may be assumed to carry that payload *because* every position above obligates it, so the source's own component invariants are legitimate premises, but the goal is still put to the solver, and a `verified` means it was discharged. Two cases have nothing to grant. A source type that does not carry the refinement at all, such as `Option<Int>` (which the checker accepts for an `Option<PosInt>` parameter, since a refinement is erased for compatibility, §2.6.2), leaves the obligation to be proved or refuted on its merits. A source whose producer this run DISCLOSED (its own obligation for that type resolved neither proved nor guarded) had nothing established either, so the premise is withheld and a goal that holds only from it is reported Tier 3 rather than proved. Nor has a source whose type a narrowing in the same function gave it, where no runtime check covers that narrowing: the narrowing is the position that obligates the payload, and only its own proof would establish the premise, so the premise is withheld there as well.  Where the narrowing is checked, its check runs before any reader of the type and the premise stands; the narrowing's own obligation is offered the premise on no attempt either way (§6.2.5).

An obligation drops to Tier 3, reported as an `E506` warning rather than silently accepted, whenever the verifier reaches no verdict. The warning names which of the following applies, because they call for different responses:

1. **The value being narrowed has no term.** It is of a type the verifier has no sort for (a closure value, `Unit`), or the predicate reads a slot that is not bound where it is evaluated (a closure body is never entered), so no term reaches the predicate. A value of a sort that the verifier cannot otherwise translate (an effect-operation result, a closure applied, a scrutinee or destructure source it cannot project to the field or component the predicate is about) is a stand-in of its type ([#1696](https://github.com/aallan/vera/issues/1696)), and a predicate over it falls under 4.
2. **The refinement's base is one the verifier does not model.** Only `@Int`, `@Nat`, `@Bool`, `@Float64` and `@String` have their binder substituted, so the predicate is never given a value to reason about. This is a property of the *base*, not of the predicate, which may be perfectly decidable: `{ @Array<Int> | array_length(...) > 0 }` is Tier 3 although `array_length(...) > 0` is in the fragment, and so is `{ @Byte | @Byte.0 < 10 }` although `@Byte` is a primitive (§2.2) and the comparison is well-typed by the literal-typing-from-context relaxation §2.6 states for a `@Byte` base (§4.2). Codegen lowers such a predicate regardless, so a boundary narrowing is still checked at run time (§2.6.5). A **concrete** narrowing is decided whatever the base, because a literal needs no model: the value is substituted into the predicate and evaluated, so narrowing `200` into `{ @Byte | @Byte.0 < 10 }` is an `E505` naming the value and narrowing `5` is a Tier-1 proof. Only a narrowing that does not reduce to a truth value falls to Tier 3 here: a symbolic value, or a predicate whose operands the verifier models by something other than evaluation. No proof is told that a value already of such a type meets its predicate, but a refutation MUST give a parameter or a call's result of the type a value that meets what the solver reads of the predicate (§6.4.2): with `{ @Byte | @Byte.0 < 10 }`, the claim that a value of the type is below 10 is Tier 3, and the claim that it is below 5 is refuted.
3. **The predicate uses a construct outside the decidable fragment** (§2.6.1), over a base that is modelled.
4. **The solver returns no verdict.** It declines to decide, or its only countermodel ranges over a stand-in for a value the verifier cannot translate (an effect operation's result, a closure applied, a generic call) while the predicate holds for some value of it, so it refutes nothing the program produces ([#1696](https://github.com/aallan/vera/issues/1696)). Neither is a refutation, so neither reports `E505`.

### 2.6.5 Runtime Guards

A refinement predicate is also guarded at **runtime**: the compiler emits a predicate check at every function boundary (a refined parameter is checked at entry and a refined return at exit) that traps (via the contract-failure channel) if the value violates the predicate. So even a program compiled *without* `vera verify` rejects a refinement-violating value rather than silently accepting it; for example, calling `clamp_percent(@Int)` whose body returns a value outside `0..100` traps with a refinement-violation diagnostic. This holds at a `public`/FFI entry point too, where an untrusted caller cannot bypass the callee's entry guard. A call argument is covered by that guard, so the boundary checks compose to cover every narrowing whose result is consumed across a boundary. An internal narrowing (a `let`, match bind, destructure, ADT sub-pattern bind, constructor field, tuple component, array element, `Set` element, or `Map` key or value) is guarded where it happens, at its head. Five narrowings get no runtime guard and, where the solver neither proves nor refutes them (§2.6.4), are reported as an unguarded `E506` warning, counted in no tier: a *user-declared* effect operation's argument; a narrowing into a refinement whose base is itself a refinement; a refinement a generic alias writes over its own type parameter (`type Wrapped<T> = { @T | … }` at `Wrapped<Int>`) at a `Set` element, a `Map` key or an argument applied to a function value, since those checks bind the refinement as written and no binder names `T` there, though the resolved base is a scalar; a refinement over a non-scalar base (an `Array`, a `String`, a `Set`) stored as a constructor field, tuple component, array element, `Set` element, `Map` key or `Map` value, since a store checks only a scalar; and a refined tuple component at a position where code generation does not take the tuple apart. A refined tuple component is checked only at a function's or a closure's entry, a return and an argument applied to a function value; at every other position (a `let`, a pattern binder, a branch join, a store, a `State` write or `get` resume, a `throw` payload, a handle's value) no check can be emitted, so the narrowing is disclosed where the solver neither proves nor refutes it (§2.6.4), and a store in particular checks a component's own refinement and not the components below it (§6.4.3).

The boundary guard decomposes the parameter's own refinement and its **tuple** components, and stops there. So a refinement written on a tuple component (`@Tuple<PosInt, Int>`) is checked at entry like any other boundary predicate, while one written on an **ADT payload** (`@Option<PosInt>`) or an **array element** (`@Array<PosInt>`) is checked at no boundary at all. An undischarged §2.6.4 component obligation is therefore reported against what the guard actually covers: a guarded Tier 3 for a tuple component at a boundary, and an unguarded `E506`, counted in no tier, for the payload and element positions.

The built-in `Exn` effect's `throw` payload is guarded, not internal. `throw(v)` narrows `v` into the `Exn<E>` payload and the value leaves the throwing function, but it crosses no *function* boundary on the way, so none of the composing checks above reaches it: the compiler emits the predicate check at the `throw` itself, and a violating payload traps there rather than arriving in a handler clause that has already assumed the predicate.

This covers refinements over **a base the verifier does not model** too, such as `{ @Array<Int> | array_length(@Array<Int>.0) > 0 }` and `{ @Byte | @Byte.0 < 10 }`. The predicate translator does not substitute such a binder, so a *symbolic* narrowing is Tier 3 *statically* (§2.6.4, cause 2) even where the predicate is itself in the decidable fragment; codegen compiles it directly to WebAssembly regardless, so an empty array passed into a `@NonEmptyArray` parameter (or a `@Byte` computed at run time and passed into a `@SmallByte` one) traps at run time. A literal argument does not reach the guard: it is decided statically (§2.6.4, cause 2), so `small(200)` is rejected before it can run.

The guard is *defence in depth* for the unverified path: where `vera verify` proves a predicate statically (Tier 1), its runtime guard is still compiled and still evaluated, and the proof says it cannot fail. A program that passes `vera verify` can still hold Tier 3 predicates, whose guards are the check.

## 2.7 Parametric Polymorphism

Functions and data types may be parameterised by type variables:

```vera
private forall<A, B> fn swap(@Tuple<A, B> -> @Tuple<B, A>)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Tuple<A, B>.0 {
    Tuple(@A, @B) -> Tuple(@B.0, @A.0)
  }
}
```

Type variables:
- MUST be uppercase single letters or short uppercase identifiers: `A`, `B`, `T`, `Key`, `Val`
- Are introduced by `forall<...>` before the function keyword or in a data type declaration
- Are scoped to the declaration in which they appear
- Are universally quantified: the function must work for all types

### 2.7.1 Type Constraints

Type variables may be constrained using ability constraints:

<!-- vera:skip-parse category="FRAGMENT" reason="a signature with no contracts or body" -->
```vera
private forall<T where Ord<T>> fn sort(@Array<T> -> @Array<T>)
```

Constraints are declared in the `forall` clause using `where`. Each constraint binds a type variable to an ability, requiring that any concrete type substituted for that variable satisfies the ability. See Section 9.8 for ability declarations and built-in abilities.

## 2.8 Subtyping Rules

Vera has minimal subtyping, and the complete subtyping relation is:

1. **Reflexivity**: `T <: T` for all types `T`.
2. **Refinement subtyping**: `{ @T | P } <: { @T | Q }` if `P ==> Q` is valid.
3. **Refinement to base**: `{ @T | P } <: T`.
4. **Never subtyping**: `Never <: T` for all types `T`.
5. **No other subtyping**, beyond the variance of compound types: a data type, built-in (`Array`, `Map`, `Set`, `Tuple`, `Option`, `Result`) or declared with `data`, is compared by what it holds (`C<S> <: C<T>` if the type of each constructor field of `C<S>` is a subtype of the type of that field of `C<T>`, and `S <: T` where no field holds the parameter; a built-in with no declared fields holds a value of each argument, so `Array<PosInt> <: Array<Int>`), and a function type is contravariant in its parameters and covariant in its result and its effect row (`fn(A1 -> B1) effects(E1) <: fn(A2 -> B2) effects(E2)` if `A2 <: A1`, `B1 <: B2` and `E1 <: E2`, Chapter 7, Section 7.8), except that a function type whose result is `Never` is no subtype of one whose result has a value. There is no structural subtyping between different types and no implicit numeric conversion.

> **Implementation note:** The type checker additionally permits `Int <: Nat` (the reverse of the `Nat <: Int` relationship in Section 2.2.1) to allow functions that compute a natural number from integer inputs without explicit conversion. Non-negativity is not enforced by the type checker alone; the contract verifier enforces the `>= 0` constraint via Z3. Code that passes `vera check` but fails `vera verify` on a `Nat` return type indicates that the verifier could not prove the result is non-negative. Rule 5 carries the relaxation to a value a data type holds: an `Array<Int>` where an `Array<Nat>` is expected is a narrowing of its elements, obligated, and checked at run time where the verifier cannot discharge it.

The exception in rule 5 is about calls. A function type's result is part of how a function value is called, and a function that never returns cannot stand where one that returns a value is called: a `fn(@Int -> @Never)` closure where `fn(Int -> Int)` is expected is refused (**E193**), by itself, inside a data type's argument, or in a constructor's field. `Unit` has a value, and so does a type variable, which some instance gives one; a `Future<Never>` has none, as `Never` has none. Rule 4 is unchanged for an expression, so a body that never returns fits any declared result. Declare the closure's result as the position states it:

```vera
type Report = fn(Int -> Int) effects(<IO>);

private fn leave(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Report = fn(@Int -> @Int) effects(<IO>) { IO.exit(@Int.0) };
  apply_fn(@Report.0, @Int.0)
}
```

Rule 5 compares a data type by its fields because a field may hold a function over the type parameter. `data Box<T> { Box(fn(Int -> T) effects(pure)) }` hands out the function it holds, so a `Box<Never>` where a `Box<Int>` is expected is the function pair again, and is refused with it (**E193**). `data Sink<T> { Sink(fn(T -> Int) effects(pure)) }` applies its function to a `T`, so a `Sink<PosInt>` is no `Sink<Int>`: its function takes only a positive `Int`, and the wider type hands it any (**E190**). The other way round it fits: a `Sink<Int>` is a `Sink<PosInt>`, since a function that takes any `Int` takes a positive one. `data Feed<T> { Feed(fn(Sink<T> -> Int) effects(pure)) }` turns round twice, so a `Feed<PosInt>` is a `Feed<Int>`. A type parameter that no field holds is compared by its argument, so with `data Tag<T> { Tag(Int) }` a `Tag<String>` is no `Tag<Int>`. The two arguments compare there as two values do, so a `Tag<Int>` is accepted where a `Tag<Nat>` is expected; no field holds a value of the argument, so that narrowing owes no obligation and no check. A parameter that only the type's own recursion passes along, or that is handed only to a type that holds it nowhere, is one that no field holds. A field's function type is compared with its effect row, so with `data Cell<T> { Cell(fn(Unit -> Unit) effects(<State<T>>)) }` a `Cell<Nat>` is no `Cell<Int>`: the two rows name two effects. A field whose type is the data type itself, or one that reaches it, asks nothing new, since recursion is regular (Section 2.4).

The narrowing the checker permits for a value, an `Int` where a `Nat` or a refinement of `Int` is expected, obligated and checked where the value is, does not reach inside a function type. An argument is the caller's to check, at the call, and a result is the function's own guarantee, checked on its return; a function type's parameter and result hold no value. So inside a function type the parameters compare contravariantly and the result covariantly, with no narrowing of a value. Rule 2's implication is the verifier's to decide, of a value at a flow, and a function type's positions hold none: inside a function type two refinements of one base fit only where they state the same predicate, a comparison the checker makes of the predicates' structure, with no solver call. `Nat` is the refinement `{ @Int | @Int.0 >= 0 }` (§2.2.1), so a refinement written exactly so is `Nat` there too, in both directions; any other spelling of the predicate (`0 <= @Int.0`, `@Int.0 > -1`) is another refinement. Neither `fn(@Pos -> @Int)` nor `fn(@Nat -> @Int)` fits `fn(Int -> Int)`, `fn(@Pos -> @Int)` does not fit `fn(Big -> Int)` either, though `Big` implies `Pos`, and `fn(@Int -> @Int)` fits neither `fn(Int -> Nat)` nor `fn(Int -> Pos)`, since a closure declared `-> @Int` guarantees neither (**E190**, by a `let`, an argument, a constructor field, a join, a return, an element or a generic instance alike). Declare the closure's result as the position states (`fn(@Int -> @Pos)`), and its own return is proved or checked where the value is. Declare its parameter at the type the position gives it and narrow inside, where there is a value to check:

<!-- vera:run fn="halve_positives" args="9" stdout="4" -->
```vera
type Pos = { @Int | @Int.0 > 0 };
type IntToInt = fn(Int -> Int) effects(pure);

private fn half_of_positive(@Pos -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Pos.0 / 2
}

public fn halve_positives(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @IntToInt = fn(@Int -> @Int) effects(pure) {
    if @Int.0 > 0 then { half_of_positive(@Int.0) } else { 0 }
  };
  apply_fn(@IntToInt.0, @Int.0)
}
```

![The complete subtyping relation: Never below everything, refinement subtyping when one predicate implies the other, refinement-to-base and reflexivity; a data type is a subtype where the types of its constructor fields are, and a function type is contravariant in its parameters and covariant in its result and effect row, except that a function type whose result is Never fits none whose result has a value. The checker additionally permits Int where Nat is expected; the verifier enforces the non-negativity proof.](../assets/diagrams/subtyping-lattice.svg)

## 2.9 Type Equality

Two types are equal if and only if they have the same structure after resolving type aliases. Refinement type equality uses logical equivalence: `{ @T | P }` equals `{ @T | Q }` if and only if `P <==> Q` is valid.

## 2.10 Type Names

A type name, wherever a type is written (a parameter or result type, a constructor field, an alias body, an effect or ability operation signature, a `let` or pattern binder, a slot or result reference's type arguments, a handler's state, clause parameters and `with` update, a quantifier's binder or predicate), must resolve where it is written, to one of:

- a type parameter in scope;
- a primitive type (§2.2);
- a type alias declared in the same module;
- a `data` declaration of the same module, a built-in or prelude data type (`Option`, `Result`, `Ordering`, `Future`, …), or a public data type the module imports (§8.3);
- one of the built-in types `Array`, `Map`, `Set` and `Tuple`.

A declaration further down the same file is in scope: a signature may name a type declared after it. Here `area` names `Shape`, which is declared below it:

<!-- vera:no-run category="non-scalar-entry" reason="its exported function takes a Shape parameter" -->
```vera
public fn area(@Shape -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Shape.0 {
    Square(@Int) -> @Int.0 * @Int.0,
    Rect(@Int, @Int) -> @Int.1 * @Int.0
  }
}

public data Shape {
  Square(Int),
  Rect(Int, Int)
}
```

Any other name is a compile error (`E136`), reported at each place it is written. That includes a data type another module declares but this module does not import: a value of the type can reach a module through a function it imports and be passed along, but the type's name is in scope only where an import admits it (§8.6.4).

A type is written with the number of type arguments it takes: a data type and an alias as many as its declaration has type parameters, `Option`, `Future`, `Array` and `Set` one, `Result` and `Map` two, and `Tuple` one for each component, at least one. A type parameter and a primitive type take none. Any other number is a compile error where the type is written (**E133**), whether or not anything uses the declaration that writes it; type arguments given to a data type declared with no type parameters (**E135**) are refused there too. `@Array`, `@Array<Int, Int>` and `@Result<Int>` name no type.
