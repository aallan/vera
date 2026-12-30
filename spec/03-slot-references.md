# Chapter 3: Slot References

> This chapter is the formal specification for slot reference syntax and resolution. For conceptual background (the academic origins of De Bruijn indices, Vera's typed variant, the commutative-operations trap, and connections to proof assistants and LLM code generation research), see [`DE_BRUIJN.md`](../DE_BRUIJN.md).

## 3.1 Overview

Vera does not have variable names. Instead, every binding is referenced by its **type** and a **positional index** that counts bindings of the same type, from the innermost (most recent) binding outward. This system is called **typed slot references**.

The syntax for a slot reference is:

<!-- vera:skip-parse category="ILLUSTRATIVE" code="E005" reason="the form of a slot reference, with placeholder names" -->
```vera
@T.n
```

Where:
- `@` is the slot reference prefix
- `T` is the exact type of the binding (including type parameters)
- `.n` is the zero-based De Bruijn index, counting only bindings of type `T`

`@Int.0` refers to the nearest (most recently bound) `Int` value. `@Int.1` refers to the next nearest, and so on.

## 3.2 Rationale

Traditional variable names serve two purposes:
1. **Binding**: associating a value with a location in the environment
2. **Reference**: retrieving a value from the environment

For human programmers, meaningful names ("width", "height") aid comprehension. For LLMs, arbitrary names introduce a coherence burden: the model must consistently use the same name across an entire scope, and must choose names that do not collide. Naming errors are among the most common LLM code generation failures.

Typed slot references eliminate this burden. The model needs only to know:
- What type of value it wants
- How many bindings of that type exist between here and the target

Both pieces of information are locally determinable, so the model does not need to maintain global naming consistency.

## 3.3 Binding Sites

A binding is introduced at each of the following positions:

1. **Function parameters**: each parameter introduces a binding of its declared type.
2. **Let expressions**: `let @T = expr;` introduces a binding of type `T`.
3. **Match arms**: pattern variables in match arms introduce bindings.
4. **Effect handler parameters**: each operation in a handler introduces bindings for its parameters.
5. **Tuple destructuring**: `let Tuple<@T1, @T2> = expr;` introduces one binding per component.
6. **Anonymous function parameters**: each parameter of a closure, `fn(@T -> @U) effects(...) { ... }`, introduces a binding of its declared type, in scope in the closure's body (Chapter 5, Section 5.7).
7. **Handler state**: a handler's state declaration, `handle[State<T>](@T = expr)`, introduces a binding of type `T`, in scope only in the handler's operation clauses (Chapter 7, Section 7.5.1).

Binding sites are ordered by textual position. Within a single scope, earlier bindings have higher indices (they are farther away):

<!-- vera:template name="evaluated" sample="0"
public fn example(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="evaluated" -->
<!-- vera:run fn="example" stdout="30" -->
```vera
let @Int = 10;    -- within subsequent code: @Int.1
let @Int = 20;    -- within subsequent code: @Int.0
@Int.0 + @Int.1   -- evaluates to 20 + 10 = 30
```

## 3.4 Reference Resolution

To resolve `@T.n`, the compiler:

1. Starting from the reference site, walks outward through enclosing scopes.
2. Counts each binding whose type is exactly `T` (after alias resolution for subtyping, but exact match for reference resolution; see Section 3.8).
3. The `n`th such binding (zero-indexed) is the referent.
4. If fewer than `n + 1` bindings of type `T` are in scope, the reference is a compile error.

### 3.4.1 Scope Ordering

Scopes are nested, and inner scopes are searched before outer scopes:

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(@Int.result > 0)
  effects(pure)
{
  let @Int = @Int.0 + 1;   -- @Int.0 on the RHS refers to the parameter
  @Int.0                    -- this @Int.0 refers to the let binding (value: param + 1)
}
```

In this example:
- The function parameter is an `Int` binding.
- On the RHS of the `let`, `@Int.0` refers to the parameter (the only `Int` in scope).
- After the `let`, there are two `Int` bindings: the `let` binding (`@Int.0`) and the parameter (`@Int.1`).
- The final `@Int.0` evaluates to the `let` binding.

### 3.4.2 Development Aid: `vera check --explain-slots`

The `vera check --explain-slots` flag prints a slot resolution table for each function after a
successful type-check, showing which parameter position each `@T.n` index refers to. This is
a development and debugging aid, equivalent to manually applying the resolution algorithm
to the function's parameter list.

Example output for `fn divide(@Int, @Int -> @Int)`:

```text
  fn divide(@Int, @Int -> @Int)
    @Int.0  parameter 2 (last @Int)
    @Int.1  parameter 1 (first @Int)
```

The `--json` flag extends the output with a `slot_environments` array for programmatic use.

## 3.5 Worked Examples

### Example 1: Simple Function

```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.1)
  effects(pure)
{
  @Int.0 + @Int.1
}
```

Bindings in scope within the body:
- `@Int.0` = second parameter (nearer, introduced second in parameter list)
- `@Int.1` = first parameter (farther, introduced first)

Function parameters are ordered such that the **last** parameter is `@T.0` and the **first** parameter is `@T.{n-1}`. This matches De Bruijn convention: the most recently bound variable has index 0.

**Convention**: Parameters are bound left-to-right. The leftmost parameter is bound first (outermost). The rightmost parameter is bound last (innermost). Therefore, in a function `fn(@Int, @Int, @String -> ...)`:
- The rightmost `@Int` (second parameter) is `@Int.0`
- The leftmost `@Int` (first parameter) is `@Int.1`
- The `@String` (third parameter) is `@String.0`

This follows standard De Bruijn indexing where the most recently introduced binding has index 0.

### Example 2: Mixed Types

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int, @String, @Int -> @String)
  requires(@Int.0 > @Int.1)
  ensures(string_length(@String.result) > 0)
  effects(pure)
{
  string_concat(string_concat(int_to_string(@Int.1), @String.0), int_to_string(@Int.0))
}
```

Bindings (innermost first):
- `@Int.0` = third parameter (the rightmost `Int`)
- `@String.0` = second parameter
- `@Int.1` = first parameter

In `requires(@Int.0 > @Int.1)`: the third parameter must be greater than the first parameter.

### Example 3: Nested Let Bindings

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int -> @Int)
  requires(@Int.0 >= 0)
  ensures(@Int.result >= 0)
  effects(pure)
{
  let @Int = @Int.0 * 2;
  let @Int = @Int.0 + 1;
  let @String = int_to_string(@Int.0);
  @Int.0
}
```

Trace:
1. Function body entered. `@Int.0` = parameter.
2. `let @Int = @Int.0 * 2;`: on the RHS, `@Int.0` = parameter. Now in scope: `@Int.0` = this let (param * 2), `@Int.1` = parameter.
3. `let @Int = @Int.0 + 1;`: on the RHS, `@Int.0` = previous let (param * 2). Now in scope: `@Int.0` = this let (param * 2 + 1), `@Int.1` = previous let (param * 2), `@Int.2` = parameter.
4. `let @String = int_to_string(@Int.0);`: `@Int.0` = most recent Int let (param * 2 + 1). `@String` binding added.
5. `@Int.0` = most recent Int let = param * 2 + 1. This is the return value.

### Example 4: Pattern Matching

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Option<Int> -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  match @Option<Int>.0 {
    Some(@Int) -> @Int.0,
    None -> 0
  }
}
```

In the `Some` arm:
- `@Int.0` = the unwrapped integer from the `Some` variant.
- The function parameter `@Option<Int>` is still accessible as `@Option<Int>.0`.

In the `None` arm:
- No new bindings are introduced.

### Example 5: Nested Functions (Closures)

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int -> @fn(Int -> Int) effects(pure))
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Int) effects(pure) {
    @Int.0 + @Int.1
  }
}
```

In the inner function body:
- `@Int.0` = inner function's parameter
- `@Int.1` = outer function's parameter (captured from enclosing scope)

### Example 6: Tuple Destructuring

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Tuple<Int, String, Bool> -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  let Tuple<@Int, @String, @Bool> = @Tuple<Int, String, Bool>.0;
  if @Bool.0 then {
    @Int.0 + string_length(@String.0)
  } else {
    0
  }
}
```

After destructuring:
- `@Int.0` = first component of the tuple
- `@String.0` = second component
- `@Bool.0` = third component

### Example 7: Recursive Function with Decreases

```vera
private fn factorial(@Nat -> @Nat)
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

In the else branch after the let:
- `@Nat.0` = the let binding (parameter - 1)
- `@Nat.1` = the function parameter

### Example 8: Higher-Order Functions

```vera
private forall<A, B> fn map_array(@Array<A>, @fn(A -> B) effects(pure) -> @Array<B>)
  requires(true)
  ensures(array_length(@Array<B>.result) == array_length(@Array<A>.0))
  effects(pure)
{
  -- implementation uses built-in array mapping primitive
  array_map(@Array<A>.0, @Fn.0)
}
```

Here `@Array<A>.0` refers to the first argument and `@Fn.0` to the function argument (see Section 3.7).

### Example 9: ADT Construction and Matching

```vera
private data List<T> {
  Cons(T, List<T>),
  Nil
}

private forall<T> fn list_head(@List<T> -> @Option<T>)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @List<T>.0 {
    Cons(@T, @List<T>) -> Some(@T.0),
    Nil -> None
  }
}
```

In the `Cons` arm:
- `@T.0` = the head element
- `@List<T>.0` = the tail (innermost `List<T>`, from the pattern). The pattern binding **pushes** onto the slot stack rather than replacing the scrutinee; the function-parameter `List<T>` is still accessible at `@List<T>.1` (one deeper in De Bruijn ordering).  This is the same push-on-binding rule that `let` uses (Section 3.4).  If the same pattern binding shape repeats (for example `match @Term.0 { App(@Term, @Term) -> ... }`), the rightmost field binding is `@Term.0`, the leftmost is `@Term.1`, and the scrutinee is one deeper at `@Term.2`.  Non-commutative operations inside arms (subtraction, comparison, recursive calls) must respect this ordering; commutative ones happen to read the same either way and so do not expose the rule.

### Example 10: Multiple Return-Type References in Contracts

```vera
private fn clamp_between(@Int, @Int, @Int -> @Int)
  requires(@Int.2 <= @Int.1)
  ensures(@Int.result >= @Int.2 && @Int.result <= @Int.1)
  effects(pure)
{
  if @Int.0 < @Int.2 then {
    @Int.2
  } else {
    if @Int.0 > @Int.1 then {
      @Int.1
    } else {
      @Int.0
    }
  }
}
```

Parameters (rightmost = index 0):
- `@Int.0` = third parameter (the value to clamp)
- `@Int.1` = second parameter (maximum)
- `@Int.2` = first parameter (minimum)

The contract says: minimum <= maximum (precondition), and the result is between minimum and maximum (postcondition).

## 3.6 The `@result` Reference

In postcondition (`ensures`) clauses, the special reference `@T.result` refers to the function's return value, where `T` is the return type.

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int -> @Int)
  ensures(@Int.result > @Int.0)
  effects(pure)
```

`@Int.result` is only valid in `ensures` clauses. It is a compile error to use it elsewhere.

If the return type is a compound type:

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int -> @Tuple<Int, String>)
  ensures(match @Tuple<Int, String>.result { Tuple(@Int, @String) -> @Int.0 > @Int.1 })
```

Here `@Tuple<Int, String>.result` refers to the entire return tuple. A slot reference has no component access (`@Tuple<Int, String>.result.0` and `@Int.result.0` do not parse), so a contract on one component matches on the tuple: inside the arm, `@Int.0` is the first component and `@Int.1` the parameter.

## 3.7 Function Type References

Function-type parameters use the same `@T.n` system. A binding whose type is written as a function type, `fn(...) effects(...)`, has the type name `Fn`, whatever its parameter, result and effect types, so every such binding is in the one namespace `@Fn.n`: in `fn(@fn(Int -> Int) effects(pure), @fn(Int -> Bool) effects(pure) -> @Bool)`, `@Fn.0` is the second parameter and `@Fn.1` the first. A binding whose type is an alias of a function type takes the alias's name (Section 3.8). A type alias is recommended: it shortens a long function type and gives the parameter a namespace of its own:

```vera
type IntTransform = fn(Int -> Int) effects(pure);

private fn apply_to_array(@Array<Int>, @IntTransform -> @Array<Int>)
  requires(array_length(@Array<Int>.0) > 0)
  ensures(array_length(@Array<Int>.result) == array_length(@Array<Int>.0))
  effects(pure)
{
  array_map(@Array<Int>.0, @IntTransform.0)
}
```

## 3.8 Type Alias and Reference Resolution

At the **head** of a slot name, type aliases are **not transparent** for reference resolution (§3.8.1 gives the complementary rule for type *arguments*, which do resolve):

<!-- vera:skip-parse category="FRAGMENT" reason="fn(@PosInt, @Int -> @Int) — no name" -->
```vera
type PosInt = { @Int | @Int.0 > 0 };

fn(@PosInt, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @PosInt.0 + @Int.0
}
```

Here `@PosInt.0` refers to the first parameter and `@Int.0` refers to the second parameter. They are in separate reference namespaces despite `PosInt` being a refinement of `Int`.

Rationale: If heads were transparent, adding a type alias to a library could silently change the meaning of `@Int.0` in user code by splitting the `Int` namespace. An opaque head prevents this class of errors.

### 3.8.1 Head versus arguments

Opacity applies to the **head** of a slot name only. A slot name's type **arguments** are fully resolved through aliases, so two spellings of the same argument name one namespace. A parameter written `@Option<Cnt>` under `type Cnt = Int` binds the name `Option<Int>`, and `@Option<Int>.0` is how it is referenced; a parameter written `@Cnt` binds `Cnt`, and only `@Cnt.0` reaches it.

The two rules have different jobs. The head is the name the programmer chose for the binding, so leaving it opaque is what keeps a library's new alias from splitting a caller's namespace. An argument is a *component* of a structural type, so resolving it is what keeps `Option<Cnt>` and `Option<Int>`, which are one type, from becoming two namespaces.

```vera
type Cnt = Int;

private fn unwrap(@Option<Cnt>, @Cnt -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  -- The first parameter binds `Option<Int>`: the argument `Cnt` resolves.
  -- The second binds `Cnt`: the head stays opaque, so `@Int.0` would not
  -- reach it.
  match @Option<Int>.0 {
    Some(@Int) -> @Int.0,
    None -> @Cnt.0
  }
}
```

An argument that resolves to a refinement type is written with its predicate, in canonical form: under `@Array<{ @Int | @Int.0 > 0 }>` and `@Array<{ @Int | @Int.0 < 0 }>` two parameters bind two names, each its own stack counted from `.0`, and a reference writes the predicate as its binding's type does (`@Array<{ @Int | @Int.0 > 0 }>.0`).  An argument's refinement is part of the type it names, so two predicates are two namespaces as two element types are.

`vera check --explain-slots` prints the resolved name of every parameter, for `where`-block helpers as well as top-level functions.

## 3.9 Index Elision

The index is never elided, even when exactly one binding of a given type is in scope. The elided form below is rejected:

<!-- vera:skip-parse category="FRAGMENT" reason="an unnamed signature with its contracts, not a declaration" -->
```vera
fn(@Int, @String -> @String)
  requires(string_length(@String) > 0)    -- invalid: the index is missing
  ensures(string_length(@String.result) > @Int)  -- invalid: the index is missing
  effects(pure)
```

In keeping with the "one canonical form" principle, the index MUST always be present. `@String.0` is the only valid form, never `@String`. This eliminates any ambiguity and maintains the invariant that all slot references have the same syntactic structure.

## 3.10 Scope Summary

| Construct | Bindings introduced | Scope of bindings |
|-----------|--------------------|--------------------|
| Function parameter | One per parameter | Function body and contract clauses |
| `let @T = expr;` | One of type `T` | Subsequent statements in the same block |
| `match` arm pattern | One per pattern variable | The arm's body expression |
| Tuple destructuring | One per component | Subsequent statements in the same block |
| Effect handler op | One per operation parameter | The operation's handler body |
| Anonymous function parameter | One per parameter | The closure's body |
| Handler state | One of the state's type | The handler's operation clauses |
| `forall<A>` | Type variable `A` | The entire declaration |

## 3.11 Error Cases

The compiler MUST reject the following:

1. **Unresolvable reference**: `@Int.2` when fewer than 3 `Int` bindings are in scope.
2. **Type mismatch**: `@String.0` used where an `Int` is expected.
3. **`@result` outside `ensures`**: using `@T.result` anywhere other than a postcondition clause.
4. **Ambiguous compound reference**: a slot reference to a type that does not exist in scope.

Each error MUST include:
- The source location of the reference
- The type and index referenced
- The bindings actually in scope (listed with their types and indices)
