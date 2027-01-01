# Chapter 4: Expressions and Statements

## 4.1 Overview

Vera is expression-oriented: nearly every construct produces a value. Blocks are expressions whose value is the last expression in the block. There are no void statements; even effectful operations return `Unit`.

The one exception is `let` bindings, which are statements (they introduce a binding but do not themselves have a value). Statements appear only within blocks.

Evaluation is strict and in written order. A binary operator evaluates its left operand, then its right one (except that `&&`, `||` and `==>` skip a right operand the left one decides, Section 4.6). A call evaluates its arguments left to right before the callee runs (Section 4.11), a constructor its arguments left to right (Section 4.11.1), an array literal its elements first to last (Section 4.12.1), and an interpolated string its parts first to last (Section 4.13.1). A block runs its statements in order, a conditional evaluates its condition before the branch it takes, and a `match` evaluates its scrutinee before the arm it takes. The verifier reads a fact only at the points this order puts after it (Section 6.4.3).

## 4.2 Literals

Literal expressions produce values of the corresponding primitive type:

| Literal | Type | Examples |
|---------|------|----------|
| Integer | `Int` (`Byte` in a `@Byte` context; below) | `0`, `42`, `17` |
| Floating-point | `Float64` | `3.14`, `0.5`, `100.0` |
| String | `String` | `"hello"`, `""`, `"line\nbreak"` |
| Boolean | `Bool` | `true`, `false` |
| Unit | `Unit` | `()` |

An integer literal in a context expecting `Nat` is a narrowing, checked for non-negativity at compile time.  A leading `-` is negation, not part of a literal (below).

**Every integer literal is an `Int`.** Where the context names a type (a `let` binding, a parameter, a return, a constructor field), the literal is checked at that type: in a `@Nat` or a refined context it is a narrowing (§2.2.1, §6.4.3), discharged at compile time for a literal that satisfies the type and refuted for one that does not, so `let @Nat = 5` verifies and `let @Nat = 0 - 3` is refused (**E503**).  In a `@Byte` context a literal in `0 .. 255` is a `Byte` (§2.6).  Where nothing names a type the literal is an `Int`, and so is every expression built from integer literals alone with `+`, `-`, `*`, `/` and negation: `5 - 2`, `0 - 3` and `(1 - 4) * 2` are all `Int`.  A remainder is the exception, as it is for every operand (§4.4): `(0 - 7) % 2` is a `Nat`, so `let @Nat = (0 - 7) % 2` binds `1` with no narrowing, and `1 % 3 - 2 % 3` is a `Nat` subtraction, refused (**E502**) and a trap at run time.  As a generic call's argument, a literal-only remainder is read by its value like any expression of literals (below), so where nothing else fixes the type argument it is `Int`: with `forall<T> fn id(@T -> @T)`, `id(1 % 3) - id(2 % 3)` is an `Int` subtraction and is `-1`.  A remainder with a slot among its operands makes the type argument `Nat`: `id(@Int.0 % 3) - id((@Int.0 + 1) % 3)` is a `Nat` subtraction, checked at run time, and stops there when `@Int.0` is `1`.  A literal's value decides one thing: which integer types a type argument inferred from it may take (below).

A literal can also fix a type argument that is being inferred: a generic function's (§5.9) or a generic constructor's, directly or from inside an argument (an array literal's elements, a tuple's or a constructor's fields, a branch of an `if` or `match`, or a nested generic call whose own literals decided it). Its context there is, in order:

1. the other arguments. In `array_fold(@Array<Int>.0, 0, fn(@Int, @Int -> @Int) effects(pure) { @Int.1 + @Int.0 })` the closure's declared parameters fix the accumulator type at `Int`, so the literal `0` is an `Int`, and in `array_fold(@Array<Nat>.0, 0, fn(@Nat, @Nat -> @Nat) effects(pure) { @Nat.1 + @Nat.0 })` they fix it at `Nat`, where the `0` is a narrowing like any literal in a `@Nat` position;
2. the type the result is expected at, which completes what the arguments leave open: with `forall<T> fn id(@T -> @T)`, `let @Int = id(5)` instantiates `id` at `Int` and `let @Nat = id(5)` instantiates it at `Nat`.  A literal leaves open every integer type that holds its value, and no other.  A literal written alone whose value is in `0 .. 255` leaves `Byte`, `Nat` and `Int` open, so `let @Byte = id(5)` instantiates `id` at `Byte`; any other non-negative value leaves `Nat` and `Int`; a negative value leaves `Int` alone.  An expression built from integer literals alone is read by its value, computed as the run time computes it (`/` and `%` are Euclidean, §4.4): `8 - 5` and `(1 - 4) * -2` leave `Nat` and `Int` open, `5 - 8` leaves `Int` alone, and so does an expression the run time computes no value for (a division by zero, or a result outside `Int`).  Such an expression is never a `Byte`, whatever its value: `let @Byte = id(200 + 55)` is refused (**E170**), as `let @Byte = 200 + 55` is.  So the expected type never gives a literal a type that does not hold its value: with `forall<T> fn second(@T, @T -> @T)`, `let @Nat = second(-3, 5)` instantiates `second` at `Int`, and the `Int` result bound into the `Nat` is the binding's narrowing (§2.2.1), obligated and checked where the value binds: the call returns 5, and the binding holds it.  A collection's element type is fixed the same way, by every element together: `let @Array<Nat> = array_slice([-3, 5], 1, 2)` instantiates `array_slice` at `Int` and binds `[5]`, and `let @Array<Nat> = array_reverse([0 - 1, 5])` instantiates `array_reverse` at `Int` and stops at run time where the array binds (`Negative value bound into a @Nat slot`).  The checker cannot tell a call that returns every element it was given from one that returns some of them, so the check belongs where the value binds.  The expected type also fixes a type argument no argument gives a type (§5.9): with `forall<T> fn head_plain(@Array<T> -> @T)`, `let @String = head_plain([])` instantiates `head_plain` at `String`.  It overrides nothing an argument fixed: `let @Nat = id(@Int.0)` instantiates `id` at `Int`, and the `Int` result bound into the `Nat` is the narrowing.  Nor does it choose between arguments that give the variable different types, which give it the type they share (§5.9): `let @Nat = second(@Nat.0, @Int.0)` instantiates `second` at `Int`, and the narrowing is the binding's.

Where neither fixes it the type argument is `Int`, the literals' own type: `id(5)` and `id(0 - 3)` instantiate `id` at `Int`, and so does `array_reverse([5, 0 - 1])`.

A function-typed argument fixes a type argument by the polarity of the position the variable holds in its declared type, whatever the rules above give.  At a position whose values the generic receives (the argument's return, or a parameter of one of its parameters) a declared `Int`, or a type over `Int`, makes the variable `Int`; at a position the generic fills (a parameter) a declared `Nat`, or a type over `Nat`, makes it `Nat`.  Where every position the variable holds in one argument's declared type states one refinement (`fn(@Pos -> @Pos)` at `fn(T -> T)`), that argument pins nothing: the polarity chooses between `Int` and `Nat` only where the positions differ, and never widens a type all of them state to its base.  The variable is then `Pos` unless another argument gives it a different type: an `Int` value beside the closure makes it `Int`, where the closure does not fit (**E190**).  With `type Endo<T> = fn(T -> T) effects(pure);` and `forall<T> fn apply2(@T, @Endo<T> -> @T)`, `apply2(@Nat.0, fn(@Int -> @Int) effects(pure) { @Int.0 - 100 })` instantiates `apply2` at `Int`, so `let @Nat = apply2(...)` is a narrowing, obligated and guarded where it is bound, and `apply2(@Int.0, fn(@Nat -> @Nat) effects(pure) { @Nat.0 })` instantiates it at `Nat`, so the `@Int.0` argument is a narrowing where it enters, as an `Int` argument at a `Nat` parameter is.  An argument that declares the variable `Int` at a positive position and `Nat` at a negative one fixes it both ways, and the call is refused at that argument (**E202**).  The `Int`-to-`Nat` relaxation (§2.2.1) is a narrowing where a value flows into the narrower type and is checked there; a function value admitted at a narrower type would carry its values past every check.

A literal at a position whose type is `Nat` is checked for non-negativity like any other, and an argument can make a position `Nat`. With `forall<T> fn pick(@T, @T -> @T)`, `pick(@Nat.0, 0 - 1)` has `T` fixed at `Nat` by the `@Nat` argument, and `0 - 1` is a narrowing the verifier refutes (**E503**). The expected type cannot: -3 is no `Nat`, so `let @Nat = id(0 - 3)` instantiates `id` at `Int`, and the narrowing is the binding's, of the call's result. The verifier has only a stand-in for what a generic call returns (§2.6.4), so the narrowing is Tier 3, and the run stops where the value binds (`Negative value bound into a @Nat slot`). A destructuring `let` gives its source the tuple of its bindings' types, so `let Tuple<@Nat, @Nat> = id(Tuple(1, 0 - 3))` instantiates `id` at `Tuple<Nat, Int>`, and the second component is narrowed where it binds. The type a context expects reaches the call through whatever form the call is written in: the branches of an `if` or a `match` and the result of a block; a tuple's component and an array literal's element (in `let @Tuple<Nat, Nat> = Tuple(1, id(0 - 3))` the call is expected at `Nat` and is `id` at `Int`, narrowed into the component); a pipe, which is the call it desugars to (`let @Nat = (0 - 3) |> id()` is `let @Nat = id(0 - 3)`); and an element read from an array, whose array is expected at the element's type (`let @Nat = array_reverse([0 - 3])[0]` and `let @Nat = array_reverse([0 - 3, 5])[0]` both instantiate `array_reverse` at `Int`: the first stops where the -3 binds, and the second binds 5). A refinement of `Nat` gives its base: with `type Small = { @Nat | @Nat.0 < 100 }`, `let @Small = id(5)` instantiates `id` at `Nat` and `let @Small = id(0 - 3)` at `Int`, and either result is narrowed into `Small` where it binds. Where a binding narrows below its head (`let @Option<Small> = id(Some(255))`, which instantiates `id` at `Option<Nat>`), the narrowing is disclosed and not checked (**E506**, §2.6.5), as it is for any other `Option<Nat>` bound there. An arithmetic operand is given no expected type (§4.4), so in `let @Nat = id(0 - 3) + 1` the call is `id` at `Int` and the sum an `Int`, narrowed into the `@Nat` binding: obligated, and guarded at run time where the verifier cannot discharge it.

Integer literals are also range-checked against their target machine type at compile time ([#812](https://github.com/aallan/vera/issues/812)): `Int` is a signed 64-bit integer (range `-2^63 .. 2^63 - 1`), `Nat` holds its non-negative half (`0 .. 2^63 - 1`), and a `Byte` holds `0 .. 255`.  A literal above `2^63 - 1` is a compile error (**E149**) in every context, a literal pattern included, as is one above `255` in a `@Byte` context or as a pattern over a `@Byte` scrutinee, rather than an opaque codegen failure or a silent reinterpretation of its bit pattern. For example, `18446744073709551615` is valid nowhere, and `999` is valid as `Int` or `Nat` but not as `Byte`.  A negative value in a `@Nat` context is not an E149: it is the narrowing above, which the verifier refutes (**E503**).

An integer *literal* is always non-negative: a leading `-` is negation applied to the literal's magnitude, not part of it.  So the two ends of `Int`'s range are checked in different places.  The upper end is checked on the literal, against the bound its target implies (`2^63 - 1` for `Int` and `Nat`, `255` for `Byte`).  The lower end is checked on the negation, whose operand may reach the magnitude `2^63` (that is `Int`'s minimum `-9223372036854775808`, valid only in negated position) and no further: `-9223372036854775809` is **E149** at the negation, because the magnitude that would represent it exceeds what an `i64` can hold.  Either way the diagnostic names the value the program wrote.  The check reads the target's base type, so a refinement over one (`{ @Byte | @Byte.0 < 10 }`) is range-checked as its base and the predicate is left to verification.

A float literal is range-checked too ([#2021](https://github.com/aallan/vera/issues/2021)): it is the `Float64` nearest the decimal it writes (Chapter 1, Section 1.6), and a literal whose nearest `Float64` is not finite, from `2^1024 - 2^970` up, is a compile error (**E041**) in every context, rather than a silent infinity.  It is refused where the syntax tree is built, before the type check, so every command that builds one refuses it at the literal; `vera parse` prints the parse tree and builds none.  Under a leading `-` it is the same literal, refused the same way.  Infinity is written `infinity()` and negative infinity `0.0 - infinity()`.  A non-zero literal too small for `Float64` is not an error: it is the `Float64` it rounds to, `0.0` below half the smallest subnormal, as `parse_float64` reads the same decimal (Chapter 9, Section 9.6.15).

## 4.3 Slot References

Slot references (Chapter 3) are expressions:

<!-- vera:template name="listed-values" sample="0"
private fn example(@Option<String>, @Array<Int>, @String, @Int -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="listed-values" -->
```vera
@Int.0          -- type Int
@String.0       -- type String
@Array<Int>.0   -- type Array<Int>
@Option<String>.0  -- type Option<String>
```

The type of a slot reference `@T.n` is `T`.

## 4.4 Arithmetic Expressions

Arithmetic operators work on numeric types (`Int`, `Nat`, `Float64`):

<!-- vera:template name="listed-operations" sample="0"
private fn example(@Bool, @Bool, @Int, @Int -> @Unit)
  requires(@Int.1 != 0)
  ensures(true)
  effects(pure)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="listed-operations" -->
```vera
@Int.0 + @Int.1        -- addition
@Int.0 - @Int.1        -- subtraction
@Int.0 * @Int.1        -- multiplication
@Int.0 / @Int.1        -- integer division (Euclidean)
@Int.0 % @Int.1        -- modulo (Euclidean: never negative, a Nat)
```

**Integer division is Euclidean.** For `b != 0`, `a / b` and `a % b` are the integers `q` and `r` with `a == q * b + r` and `0 <= r < |b|`. The remainder is never negative, whatever the operands' signs, so `x % 2 == 1` holds for every odd `x`, and the quotient rounds toward negative infinity for a positive divisor and toward positive infinity for a negative one:

| `a` | `b` | `a / b` | `a % b` |
|----:|----:|--------:|--------:|
| `7` | `2` | `3` | `1` |
| `-7` | `2` | `-4` | `1` |
| `7` | `-2` | `-3` | `1` |
| `-7` | `-2` | `4` | `1` |

**An integer remainder is a `Nat`**, whatever the types of its operands: `a % b` on `Int` or `Nat` operands, in either mix, has type `Nat`, because its value is never negative. So `let @Nat = @Int.0 % @Int.1` binds with no narrowing obligation and no run-time check. The verifier's fact for the result is `0 <= a % b`, which SMT-LIB's `mod` gives for a non-zero divisor, and no second fact is added; division by zero keeps its own obligation and trap (below), so no run reaches the value where the divisor is zero. An index by a remainder, `@Array<T>.0[@Int.0 % array_length(@Array<T>.0)]`, is in range by its divisor, as it was when the remainder was an `Int`: `mod` gives `0 <= a % b < |b|` whatever the result's type. A `Nat` is an `Int` wherever an `Int` is expected (§2.2.1), so `let @Int = a % b` binds the value it did. What reads the remainder's type is whatever is built from it. A subtraction of two remainders, `a % b - c % d`, is a `Nat` subtraction, with the underflow obligation and check below, so where it would be negative it is refused, and traps at run time; bind one operand at `@Int` (`let @Int = a % b;`), or, where no `let` can be written (a contract, a refinement predicate), convert one with `nat_to_int(a % b) - c % d`. An array literal takes its first element's type (a limitation, [#1952](https://github.com/aallan/vera/issues/1952)), so `[@Int.0 % 2, 0 - 27]` is an `Array<Nat>` whose second element is a narrowing, refused and a trap, and a remainder argument fixes a generic's type argument at `Nat` (`array_append([@Int.0 % 3], 0 - 5)` is the same); write the element as `nat_to_int(@Int.0 % 2)`, or put an `Int` element first.

On two `Nat` operands Euclidean division is the ordinary quotient and remainder. The rule is the integer division of SMT-LIB's `div` and `mod`, so the verifier reasons about `/` and `%` with the solver's own operators. Division by `-1` of `INT_MIN` (`-2^63`) leaves `Int`'s range, and carries the overflow obligation and trap of §6.4.3; `INT_MIN % -1` is `0`. A divisor of `INT_MIN` has no representable absolute value, and the result is still the one the rule gives: for a negative `a` other than `INT_MIN`, `a / INT_MIN` is `1` and `a % INT_MIN` is `a + 2^63`.

`Float64` `%` takes the same rule: `a % b` is the exact `r` with `a == q * b + r` for an integer `q` and `0 <= r < |b|`, rounded once to the nearest `Float64`. So `-7.5 % 2.0` is `0.5`. That rounding can reach `|b|` itself, for a negative `a` whose remainder lies within `|b|`'s rounding interval: an exact remainder above the midpoint between `|b|` and the `Float64` below it rounds to `|b|`, one at the midpoint rounds to whichever of the two has an even significand, and one below it rounds down. So `-1e-20 % 1.0` is `1.0`, and so is `-2^-54 % 1.0`, whose exact remainder `1 - 2^-54` is the midpoint between `1.0` and `1 - 2^-53`; `-(3 * 2^-55) % 1.0` is `1 - 2^-53`. A zero result takes the dividend's sign, whatever the divisor's: `-4.0 % 2.0`, `-0.0 % 2.0` and `-0.0 % -2.0` are `-0.0`, which `==` holds equal to `0.0`, and `4.0 % -2.0` is `0.0`. A NaN operand, an infinite dividend and a zero divisor give NaN, and an infinite divisor gives the dividend, as IEEE 754's remainder does.

Division by zero is undefined behaviour in Vera. The compiler SHOULD verify that the divisor is non-zero via contracts or refinement types. If it cannot, it MUST insert a runtime check.

**Result type of mixed `Int`/`Nat` arithmetic.** The type of a binary arithmetic expression is the least upper bound of its operand types under the *formal* subtyping lattice, in which the only relation among the numeric primitives is `Nat <: Int` (§2.2.1). So `Nat <op> Nat` is `Nat`, `Int <op> Int` is `Int`, and any mix of `Int` and `Nat` (in either operand order) is `Int`, for every operator but `%`, whose integer result is a `Nat` (above); the `@Nat` operand is read as the `@Int` it already is, and nothing is checked where it is (§2.2.1). A literal is an `Int` (§4.2), so `@Nat.0 + 1` and `@Nat.0 - 1` are `Int` too: the subtraction may go below zero, and is obligated only where its value is bound into a `@Nat` position. The result is **not** `Nat`: the checker does not treat the verifier-mediated `Int -> Nat` narrowing relaxation (§2.8 rule 5) as a widening, because doing so would silently assert non-negativity of a possibly-negative result (e.g. `@Int.0 - 2`) with no verification obligation, contrary to §0.2.2. A mixed result flowing into a `@Nat` position is then a `@Nat`-narrowing binding site, obligated and guarded like any other (§6.4.3, §11.2.1). `Int` and `Float64` never mix (see below).

Subtraction on `Nat` is undefined behaviour when it would underflow (`lhs < rhs` produces a negative value below `Nat`'s `>= 0` range). The compiler SHOULD verify `lhs >= rhs` via contracts or refinement types. If it cannot, it MUST insert a runtime check that traps on underflow. `Byte` arithmetic is not supported by the type checker (`Byte` is excluded from the numeric-types set in `vera/types.py`); user code that needs byte-level arithmetic uses `byte_to_int` to convert before arithmetic and `int_to_byte` to convert back. Allowing `Byte` arithmetic with both underflow and overflow guards is tracked speculatively as [#564](https://github.com/aallan/vera/issues/564).

Unary negation:

<!-- vera:in template="listed-operations" -->
```vera
-@Int.0                -- negation
```

The negation of an `Int` is `0 - x`, with that subtraction's overflow obligation and trap at `x = -2^63` (§6.4.3); a negated literal is that literal's value (§4.2), and the negation of a `Nat` cannot leave the range.

**No implicit conversions.** `Int` and `Float64` cannot be mixed in arithmetic. Use explicit conversion functions:

<!-- vera:template name="float-sum" sample="0.5"
private fn example(@Int, @Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="float-sum" -->
```vera
int_to_float(@Int.0) + @Float64.0
```

**No operator overloading.** Arithmetic operators work only on built-in numeric types.

## 4.5 Comparison Expressions

Comparison operators produce `Bool`:

<!-- vera:in template="listed-operations" -->
```vera
@Int.0 == @Int.1       -- equality
@Int.0 != @Int.1       -- inequality
@Int.0 < @Int.1        -- less than
@Int.0 > @Int.1        -- greater than
@Int.0 <= @Int.1       -- less or equal
@Int.0 >= @Int.1       -- greater or equal
```

Equality (`==`, `!=`) is defined on the types that support `Eq` (Chapter 9, Section 9.8): the primitives, `String`, and ADTs whose fields all support `Eq`. It is structural equality:
- Primitives: value equality
- ADTs: same constructor and recursively equal fields
- Strings: content equality

Arrays, tuples, maps, sets and functions do not support `Eq`; comparing them with `==` or `!=` is a compile error (E243).

Ordering (`<`, `>`, `<=`, `>=`) is defined only on `Int`, `Nat`, `Float64`, `Byte`, and `String` (lexicographic).

On `Float64` the six operators are IEEE 754's comparisons: `-0.0 == 0.0` is `true`, and a NaN operand makes each of them `false` but `!=`, which is `true`, so `nan() == nan()` is `false`. The operators therefore do not order a NaN. `compare` (Chapter 9, Section 9.8.1) does: it is a total order in which every NaN is one value after every number.

## 4.6 Logical Expressions

Logical operators work on `Bool`:

<!-- vera:in template="listed-operations" -->
```vera
!@Bool.0               -- NOT
@Bool.0 && @Bool.1     -- AND (short-circuiting)
@Bool.0 || @Bool.1     -- OR (short-circuiting)
@Bool.0 ==> @Bool.1    -- IMPLIES (short-circuiting)
```

`&&`, `||` and `==>` are short-circuiting: the right operand is not evaluated if the left operand determines the result.

## 4.7 Let Bindings

A let binding introduces a new slot reference:

<!-- vera:template name="statements" sample="let @Int = 0;"
private fn example(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
  ()
}
-->

<!-- vera:in template="statements" -->
```vera
let @Int = 42;
let @String = "hello";
let @Bool = @Int.0 > 0;
```

The type on the left is mandatory; there is no type inference for let bindings. This ensures that the slot reference type is always explicit and locally determinable.

The declared type must have a runtime representation: a `let` of a zero-size type (`let @Unit = put(5);`) is a checker error (**E183**, §2.2.2), since the binding could never be read; evaluate the expression as a statement instead (`put(5);`).

Let bindings are immutable, and there is no reassignment. To "update" a value, bind a new slot:

<!-- vera:in template="statements" -->
```vera
let @Int = 10;
let @Int = @Int.0 + 1;   -- @Int.0 is now 11, @Int.1 is 10
```

### 4.7.1 Tuple Destructuring

Let bindings can destructure tuples:

<!-- vera:template name="after-some-function" sample="let @Int = 0;"
private fn some_function(-> @Tuple<Int, String>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(1, "one")
}

private fn example(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
  ()
}
-->

<!-- vera:in template="after-some-function" -->
```vera
let Tuple<@Int, @String> = some_function();
```

This introduces two bindings: one `Int` and one `String`.

A destructuring `let` names its value's type, by the type's name or an alias of it, or one of the type's constructors, which must be the value's (**E314**, **E320**) and the type's only constructor (**E311**); it writes one binding per component or field (**E314** for a tuple, **E321** for a data constructor), and each binding is checked against its component of the value as a `let` binding is checked against its value (**E170**).  The bindings are also fitted to the value together: a type variable the value's type leaves open stands for one type across its components (Section 5.9), so `let Tuple<@Option<Int>, @Option<String>> = dup(None);`, with `forall<T> fn dup(@T -> @Tuple<T, T>)`, is refused (**E170**) at the binding where the variable meets its second type.

### 4.7.2 Let with Type Alias

<!-- vera:skip-parse category="FRAGMENT" reason="type alias + let @PosInt = 42" -->
```vera
type PosInt = { @Int | @Int.0 > 0 };
let @PosInt = 42;
```

The compiler verifies that `42` satisfies the refinement `@Int.0 > 0`.

## 4.8 Conditional Expressions

Conditional expressions use `if`/`then`/`else` and MUST always include both branches:

<!-- vera:template name="chosen-int" sample="0"
private fn example(@Option<Int>, @Bool, @Int, @Int -> @Int)
  requires(match @Option<Int>.0 { Some(@Int) -> @Int.0 < 100, None -> true })
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="chosen-int" -->
```vera
if @Bool.0 then {
  @Int.0
} else {
  @Int.1
}
```

Both branches MUST have compatible types, and the type of the `if` expression is their join: their common type, stating at each position only what both branches state there, whichever order they come in.  A refinement both branches state at a position is kept; where one states a refinement the other does not, or the two state different predicates, the join has the base type there, so `if @Bool.0 then { @Int.0 } else { @PosInt.0 }` is an `Int`, as is an `Option<Int>` beside an `Option<PosInt>` at its payload.  Binding such an `if` where the refinement is expected is the narrowing of Section 2.6.4, obligated where it is bound.  A branch that does not complete (a `throw`, of type `Never`) takes no part, and a position one branch leaves open (`None`'s payload) has the other's type.  Where one branch is an `Int` and the other a `Nat` or a refinement of `Nat`, at any position that holds a value, the join is an `Int` there, as an arithmetic expression over the two is (Section 4.4), unless the position is the `if`'s own type and every `Int` branch is made only of non-negative literals and `@Nat` slot references with no subtraction among them (`3`, `@Nat.0 + 1`); such an `if` is a `Nat` and needs no narrowing where it is bound into a `Nat` position.  A call's result does not count, whatever its type: an `Int` branch `nat_to_int(n(())) + 1` beside a `@Nat` makes the `if` an `Int`, obligated where it is bound into a `Nat` position.  A subtraction among such values, such as `0 - 1` or `@Nat.0 - 1`, can be negative, so its `if` is an `Int`, obligated where it is bound into a `Nat` position, as Section 4.4 states, and refused (**E503**) where it can be negative.  Binding an `Int`-typed `if` into a `Nat` position is the narrowing of Section 2.2.1, obligated where it is bound and refused (**E503**) where a branch can be negative, whichever branch the `Int` is.  A function type's parameter is a position that accepts a value: the joined function is applied to one argument, which must suit whichever branch it is, so where one branch's parameter is an `Int` and the other's a `Nat`, the join's parameter is a `Nat` (`fn(Int -> Int)` beside `fn(Nat -> Int)` is `fn(Nat -> Int)`), and binding an `Int` argument into it is the narrowing of Section 2.2.1.  By the same rule, where one branch's parameter refines the other's over the same base (each refinement chain a prefix of the longer), the join's parameter is the more refined one (with `Small` defined as `{ @Int | @Int.0 < 10 }`, `fn(Int -> Int)` beside `fn(Small -> Int)` is `fn(Small -> Int)`), and binding an argument into it is the narrowing of Section 2.6.4.  A refinement is never moved onto another base: a `Nat` parameter beside a `Small` one is a `Nat`.  Where the two state different predicates, the join's parameter has the refinements they share.  In both cases a branch whose function states more at that parameter than the join keeps accepts less than the join's type admits, and is refused there (**E190**, Section 2.8), as at any other flow into that type.  A function type at such a position has the effect row every branch's function accepts there: the effects every row names, with a row variable only where every row ends in that same variable, so a parameter that takes a `pure` callback beside one that takes an `<IO>` callback takes a `pure` one, and passing an `<IO>` callback to the joined function is refused as it is passed to either.  A parameter of that parameter holds a value again, and a return type is read as the position it sits in.  So is a data type's argument, unless the type's fields hold it as a function type holds its parameter (Section 2.8, rule 5): with `data Sink<T> { Sink(fn(T -> Int) effects(pure)) }`, a `Sink<Int>` beside a `Sink<Nat>` is a `Sink<Nat>`.  Where the data type holds a value of its argument and a function that takes one, no join holds a branch at `Int` and a branch at `Nat`, and the second is refused (**E190**); but where the `if` is expected at a type, a branch that fits that type is not refused for not fitting the join, which is then narrowed to the expected type where it is bound.

The condition MUST have type `Bool`. There are no truthy/falsy conversions.

The braces around branch bodies are mandatory, even for single expressions. This is the one canonical form:

<!-- vera:in template="chosen-int" -->
```vera
if @Bool.0 then {
  1
} else {
  0
}
```

Branches without braces do not parse (**E005**):

<!-- vera:skip-parse category="WRONG" code="E005" reason="branches without braces" -->
<!-- vera:in template="chosen-int" -->
```vera
if @Bool.0 then 1 else 0
```

## 4.9 Match Expressions

Match expressions perform exhaustive pattern matching on algebraic data types:

<!-- vera:in template="chosen-int" -->
```vera
match @Option<Int>.0 {
  Some(@Int) -> @Int.0 + 1,
  None -> 0
}
```

Every arm MUST have a type compatible with the others', and the type of the `match` is their join, stating at each position only what every arm that completes states there, as the branches of an `if` do (Section 4.8): a refinement one arm lacks is dropped to its base, and an `Int` arm and a `Nat` arm meet as the two branches of an `if` do, whatever order the arms come in.

### 4.9.1 Patterns

| Pattern | Matches | Bindings introduced |
|---------|---------|---------------------|
| `ConstructorName(@T1, @T2, ...)` | ADT variant with fields | One per field |
| `ConstructorName` | ADT variant with no fields | None |
| `Tuple(@T1, @T2, ...)` | A tuple of exactly that many components | One per component |
| `_` | Anything (wildcard) | None |
| Literal (`42`, `"hi"`, `true`) | Exact value | None |

Patterns are matched top-to-bottom, and the first matching arm is taken.

Every arm's pattern MUST be one the scrutinee's type can take: a constructor pattern names a constructor of that type, and a literal pattern has that type (an integer literal matches `Int`, `Nat` or `Byte`, and is range-checked against it as §4.2 says). A `Tuple` pattern supplies exactly one sub-pattern per component of the scrutinee's tuple type, and matches no other type. A pattern that can never match is rejected (**E314**). A `Map<K, V>` has no constructors, so `Some(...)` over one is not an unreachable arm but a type error, and an `Int` can equal no `Bool`. A constructor or literal pattern over a value whose type is a type parameter of the enclosing function is rejected too (**E314**): the parameter stands for every type its calls give it, so nothing says a `T` is an `Option`, and an instance at which the pattern matched would read its fields at whatever type that instance gives them. The rule does not apply to a type variable a call leaves open (`match None { ... }`), which the context fixes, nor to a named type the module does not declare.

A binding pattern `@T` matches every value. It binds the value at the type it writes, and the value is held to that type as a `let` binding's is (Section 4.7): the scrutinee's type, or the type of the field the sub-pattern takes, MUST be a subtype of `T` (Chapter 2, Section 2.8), each type variable a call leaves open read as unknown and each of the enclosing function's own as itself. A variable inside a function type is not open, nor one at a data type's parameter that a constructor field holds inside a function type (`Callback<X>` for `data Callback<A> { MkCb(fn(A -> Int) effects(pure)) }`): the function was compiled at a type of its own, which a binder fixes only where it binds the whole scrutinee, whose type it then names as a `let` at that type does (§5.9): `match mk(()) { @fn(Int -> Int) -> 0 }` instantiates `mk` at the binder's type, and `Some(@fn(Int -> Int))` over `Some(mk(()))`, with `mk`'s `fn(X -> Int)` leaving `X` open, is refused; a `let` at the type wanted, before the `match`, instantiates the call there. So `@Int` over a `Nat` widens, and `@Nat` or a refinement over an `Int` narrows, obligated by the verifier where it binds (Chapter 6). A binding pattern at a type the value's is not a subtype of is rejected (**E314**): a function type that takes other parameters, returns another type, or declares an effect row narrower than the value's, of which no check at run time could tell, and a concrete type over a value typed by the enclosing function's own type parameter (`@Option<Int>` over an `Option<T>`). A function type the value's fits only by a narrowing is **E190** (Section 2.8).

### 4.9.2 Exhaustiveness

The compiler MUST verify that the match is exhaustive: every possible value of the scrutinee type is covered by at least one arm. If the match is not exhaustive, the program is rejected. Exhaustiveness is judged to the full depth of every pattern, so `W(Red)` alone does not cover a `data Wrap { W(Colour) }` whose `Colour` has another constructor, and the error (**E311**) names the cases missing at the first position that leaves one, `W(Green)`. A position whose type is a type parameter of the enclosing function holds the values of every type the parameter may be, so only a wildcard or a binding pattern can stand there: a constructor or literal pattern at such a position is refused (**E314**, above), `Some(None)` over an `Option<T>` among them, and `Some(@T)` beside `None` covers it. A `match` whose scrutinee has no type is not judged for exhaustiveness once an error has been reported, since there is no type for its arms to cover; its arms are still checked. The same holds inside the scrutinee: a position whose type an earlier error left unknown is not judged, and a sub-pattern rejected because it cannot match its position's type (**E314**) or names no constructor in scope is read as matching every value, so neither draws an **E311** beside that error. The compiler leaves an expression it has rejected with no type unless the type is still known: a call with the wrong number of arguments has its declared result type, and a `match` over it is judged as any other.

Wildcard `_` matches everything and makes any match exhaustive if it is the last arm.

### 4.9.3 Redundancy

The compiler SHOULD warn (but not reject) if a match arm is unreachable because previous arms already cover all its cases.

### 4.9.4 Nested Patterns

Patterns can be nested:

<!-- vera:template name="list-of-options" sample="0"
private data List<T> {
  Nil,
  Cons(T, List<T>)
}

private fn example(@List<Option<Int>> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="list-of-options" -->
```vera
match @List<Option<Int>>.0 {
  Cons(Some(@Int), @List<Option<Int>>) -> @Int.0,
  Cons(None, @List<Option<Int>>) -> 0,
  Nil -> -1
}
```

Each level of nesting introduces bindings from the inner patterns.

## 4.10 Block Expressions

A block is a sequence of statements followed by a final expression, enclosed in braces:

<!-- vera:template name="two-computations" sample="0"
private fn compute_x(-> @Int)
  requires(true)
  ensures(@Int.result == 3)
  effects(pure)
{
  3
}

private fn compute_y(-> @Int)
  requires(true)
  ensures(@Int.result == 4)
  effects(pure)
{
  4
}

private fn example(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="two-computations" -->
```vera
{
  let @Int = compute_x();
  let @Int = compute_y();
  @Int.0 + @Int.1
}
```

The value of a block is the value of its final expression. The type of a block is the type of its final expression.

All let bindings in a block are scoped to the block; they are not visible outside.

An empty block is not valid. A block must contain at least one expression.

## 4.11 Function Application

Functions are applied by name with parenthesised arguments:

<!-- vera:template name="calls" sample="0"
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.1 + @Int.0)
  effects(pure)
{
  @Int.1 + @Int.0
}

private fn factorial(@Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    1
  } else {
    nat_to_int(@Nat.0) * factorial(@Nat.0 - 1)
  }
}

private fn example(@Nat, @String, @Int, @Int -> @Unit)
  requires(@Int.0 >= -100 && @Int.0 <= 100 && @Int.1 >= -100 && @Int.1 <= 100)
  ensures(true)
  effects(pure)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="calls" -->
```vera
add(@Int.0, @Int.1)
string_length(@String.0)
factorial(@Nat.0)
```

Arguments are evaluated left-to-right before the function is called (strict evaluation).

### 4.11.1 Constructor Application

ADT constructors are applied like functions, their arguments evaluated left to right:

<!-- vera:template name="constructions" sample="Cons(1, Nil)"
private data List<T> {
  Nil,
  Cons(T, List<T>)
}

private fn example(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="constructions" -->
```vera
Some(42)
Cons(1, Nil)
Tuple(1, "hello", true)
```

Where the context expects a tuple type with as many components as the `Tuple` has arguments, each argument is checked against its component as a call's argument is checked against its parameter (§5.2), and takes the component's type where it fits it: `let @Tuple<Byte, Int> = Tuple(7, 2)` is a `Tuple<Byte, Int>`, its `7` a `Byte` (§4.2).  The tuple's type is its arguments' types, and the context holds it to its own as it holds any value, so an argument that is not of its component's type is refused where the tuple meets the context (**E170** at a `let`).  Where nothing expects a tuple type, each argument's own type is its component.

### 4.11.2 Pipe Operator

The pipe operator `|>` writes a call with its first argument in front: `a |> f(b, c)` is the call `f(a, b, c)`. The right operand is a call written with its argument list, to a function, built-in or effect operation (`f(...)`, `E.op(...)`), a constructor (`C(...)`) or a module-qualified function (`m::f(...)`), and the left operand becomes its first argument:

<!-- vera:template name="two-ints" sample="0"
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.1 + @Int.0)
  effects(pure)
{
  @Int.1 + @Int.0
}

private fn example(@Int, @Int -> @Int)
  requires(@Int.0 >= -100 && @Int.0 <= 100 && @Int.1 >= -100 && @Int.1 <= 100)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="two-ints" -->
```vera
@Int.0 |> abs() |> add(@Int.1)
```

is the call

<!-- vera:in template="two-ints" -->
```vera
add(abs(@Int.0), @Int.1)
```

A pipe is that call in every respect: it is typed, verified, compiled and evaluated as the call written out, its arguments left to right with the piped value first. Pipes are left-associative, so `a |> f() |> g()` is `g(f(a))`, and `|>` binds more loosely than every other operator: `a |> f() + 1` pipes into `f() + 1`, which is not a call, while `(a |> f()) + 1` adds 1 to the call's result.

A right operand that is not a call (a literal, a slot reference, an operator expression, a block, a constructor written without an argument list, or a pipe in parentheses) has no argument list for the piped value to join, and the program is rejected (**E040**).

## 4.12 Array Expressions

### 4.12.1 Array Literals

<!-- vera:in template="listed-values" -->
```vera
[1, 2, 3, 4, 5]
["hello", "world"]
[]
```

The elements are evaluated first to last.  All elements have one type, the element type, and the type of the literal is `Array<T>` where `T` is the element type.  The element type never depends on which element comes first.  Where the literal's context expects an array type, `Array<T>` or a refinement of one (a `let` at its declared type, a function's result, the argument of a function with no type parameters, a tuple's component, an element of an enclosing array literal, a branch of an `if` or a `match` whose type is expected), the element type is `T`, and each element is checked against `T` as a call's argument is checked against its parameter (§5.2).  An integer literal takes `T` where `T` holds its value (§4.2), so `let @Array<Byte> = [1, 200]` is an `Array<Byte>`.  An element whose type is a subtype of `T` is a `T`: `let @Array<Int> = [@Nat.0, -27]` is an `Array<Int>`, as is `let @Array<Int> = [-27, @Nat.0]`.  An element that narrows into `T` is that narrowing, obligated at the element (`let @Array<Nat> = [@Nat.0, @Int.0]` obligates the `@Int.0`, §2.2.1), and an element that is not a `T` is refused at the element (**E162**), except a function value that `T`'s function type fits only by a narrowing, one whose parameter states more than `T`'s does, which is refused at the element as at any other flow into `T` (**E190**, §2.8): with `F` defined as `fn(Int -> Int) effects(pure)`, a `fn(@Nat -> @Int)` element of a `let @Array<F>` is **E190**.  Where nothing expects an array type of the literal (the argument of a generic function, an operand, an indexed literal, a discarded statement), the element type is the join of the elements' types, the join the branches of an `if` and the arms of a `match` take (§4.8), whatever order the elements come in, and every element must have it.  An element a literal types takes its type from the others, as a literal argument takes its parameter's type at a generic call (§4.2): at each position, component by component, where an integer literal decides the type in one element and another element's type is declared there (a slot, a call's result), the position takes the join of the declared types, and the literal is checked against it where it stands, in either order.  So `[@Nat.0, -1]` and `[-1, @Nat.0]` are each an `Array<Nat>` whose `-1` is refused (**E503**), as `second(@Nat.0, -1)` and `second(-1, @Nat.0)` refuse it; `[Tuple(1, @Nat.0), Tuple(1, -1)]` is an `Array<Tuple<Int, Nat>>` whose `-1` is refused; and `[@Byte.0, 300]` refuses the `300` (**E149**).  This is not the join of an `if`'s branches, which is a value of one branch or the other: an `if` whose branches are `@Nat.0` and `-1` is an `Int`.  A position only literals decide is the literals' own type, as it is wherever nothing names their type (§4.2): `[1, -2]` is an `Array<Int>`.  `[@Nat.0, 3]` and `[3, @Nat.0]` are each an `Array<Nat>`.  `[@PosInt.0, @Int.0]` and `[@Int.0, @PosInt.0]` are each an `Array<Int>`, and so is `[@Nat.0, @Int.0]` indexed where a `Nat` is expected, the narrowing being the indexed value's.  Elements with no join, such as `[1, "a"]`, are refused (**E162**).  Where the elements leave a part open, as `None` leaves `Option`'s type argument and `[]` its element type, the element type takes that part from the elements that fix it, and every element must have the resulting type: `[None, Some(1)]` is an `Array<Option<Int>>` (the `1` an `Int`, nothing naming a type, §4.2), and `[None, Some(1), Some("a")]` is refused (**E162**).  With a context, every part is the context's: `let @Array<Option<Nat>> = [None, None]` is an `Array<Option<Nat>>`.  An empty literal takes its element type from the array type its context expects (`let @Array<Int> = [];`), and an index expected at a type reads an array of that type, so in `let @Int = [][0];` the literal is an `Array<Int>`.  An element that leaves a part open takes it from the element type: in `let @Array<Int> = [[][0]];` the index reads an `Array<Int>`, and in `let @Array<Option<Nat>> = [None];` the `None` is an `Option<Nat>` (§5.9).  An empty literal with no type around it has an element type nothing fixes.

### 4.12.2 Array Indexing

<!-- vera:template name="fourth-element" sample="0"
private fn example(@Array<Int> -> @Int)
  requires(array_length(@Array<Int>.0) > 3)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="fourth-element" -->
```vera
@Array<Int>.0[3]
```

Indexing uses square brackets with an `Int` or `Nat` index. The index has the array's element type, so that type must be fixed: by the array's elements, by the array's own declared type, or by a type the index is expected at, which the index hands to the array (§4.12.1). The type a context names reaches an index wherever it reaches a value (§5.9): a `let` binding's value at its declared type, a function's result, a branch of an `if` or a `match`, an array literal's element and a tuple's component (`let @Array<Int> = [[][0]];`), the argument of a function, a data type's constructor, an ability operation or `apply_fn` once the parameter it is passed at is fixed (`let @Int = identity([][0]);`, with `identity` a `forall<T>` function from `T` to `T`, and `MkP([][0], 1)`, with `data P<T> { MkP(T, T) }`, whose `1` fixes `T`), and a `match` scrutinee whose binding pattern names its type (`match [][0] { @Int -> 0 }`).  No type reaches an operand, an interpolated value, a discarded statement, a scrutinee no binding pattern names, or an argument at a parameter nothing fixes.  An index into an array whose element type nothing fixes, such as `match [][0] { _ -> 1 }` or `array_length([identity([][0])])`, has no type and is refused (**E164**). Bind the array at its type first and index the binding: `let @Array<Int> = [];` then `identity(@Array<Int>.0[0])`. The result of a generic call whose type variable no argument fixes is not such an array: the variable is instantiated at the phantom type (§11.4.1), so `empty(())[0]`, with `empty` a `forall<T>` function from `Unit` to `Array<T>`, is an index into an array that holds nothing, and traps where it is evaluated.

Array indexing is bounds-checked:
- Statically: if the index is a literal or can be proven in-bounds by the contract system
- At runtime: otherwise (generates a trap on out-of-bounds)

### 4.12.3 Array Operations

The built-in `array_length` function returns the number of elements in an array (see Chapter 9, Section 9.6.1):

<!-- vera:template name="array-operation" sample="0"
private fn example(@Array<Int>, @Array<Int>, @Int, @Int -> @Unit)
  requires(@Int.0 >= -100 && @Int.0 <= 100 && @Int.1 >= -100 && @Int.1 <= 100)
  ensures(true)
  effects(pure)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="array-operation" -->
```vera
array_length(@Array<Int>.0)                -- returns Int (>= 0)
```

The built-in `array_append` function returns a new array with an element appended (see Chapter 9, Section 9.6.2):

<!-- vera:in template="array-operation" -->
```vera
array_append(@Array<Int>.0, @Int.0)    -- returns Array<Int>
```

The built-in `array_range` function produces an array of integers over a half-open interval (see Chapter 9, Section 9.6.3):

<!-- vera:in template="array-operation" -->
```vera
array_range(@Int.0, @Int.1)            -- returns Array<Int> ([start, end))
```

The built-in `array_concat` function merges two arrays (see Chapter 9, Section 9.6.4):

<!-- vera:in template="array-operation" -->
```vera
array_concat(@Array<Int>.0, @Array<Int>.1)  -- returns Array<Int>
```

Higher-order array operations (`array_map`, `array_filter`, `array_fold`, `array_slice`) are built-in functions documented in Chapter 9, Sections 9.6.5–9.6.8.

## 4.13 String Operations

String operations are provided as built-in functions:

<!-- vera:template name="string-operations" sample="0"
type T = Int;

private fn example(@Array<Byte>, @UrlParts, @Future<T>, @T, @Byte, @Float64, @Bool, @Nat, @Nat, @Int, @String, @String -> @Unit)
  requires(@Int.0 >= 0 && @Int.0 < string_length(@String.0))
  ensures(true)
  effects(<Async>)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="string-operations" -->
```vera
string_length(@String.0)                -- returns Nat
string_concat(@String.0, @String.1)     -- returns String
string_slice(@String.0, @Nat.0, @Nat.1) -- returns String (positions on character boundaries, §9.6.13)
string_char_code(@String.0, @Int.0)     -- returns Nat (ASCII code at index)
parse_nat(@String.0)                    -- returns Result<Nat, String>
parse_int(@String.0)                    -- returns Result<Int, String>
parse_float64(@String.0)                -- returns Result<Float64, String>
parse_bool(@String.0)                   -- returns Result<Bool, String>
                                        -- strict: only "true" and "false" are valid
base64_encode(@String.0)                -- returns String (RFC 4648)
base64_decode(@String.0)                -- returns Result<String, String> (Err unless the bytes are UTF-8)
base64_encode_bytes(@Array<Byte>.0)     -- returns String (RFC 4648, over bytes)
base64_decode_bytes(@String.0)          -- returns Result<Array<Byte>, String>
string_to_bytes(@String.0)              -- returns Array<Byte> (the string's UTF-8 bytes)
bytes_to_string(@Array<Byte>.0)         -- returns Result<String, String> (UTF-8 decode)
url_encode(@String.0)                   -- returns String (RFC 3986 percent-encoding)
url_decode(@String.0)                   -- returns Result<String, String> (Err unless the bytes are UTF-8)
url_parse(@String.0)                    -- returns Result<UrlParts, String>
url_join(@UrlParts.0)                   -- returns String
async(@T.0)                            -- returns Future<T> (effects(<Async>))
await(@Future<T>.0)                    -- returns T (effects(<Async>))
int_to_string(@Int.0)                   -- returns String
bool_to_string(@Bool.0)                 -- returns String ("true" or "false")
nat_to_string(@Nat.0)                   -- returns String
byte_to_string(@Byte.0)                 -- returns String (the value in decimal, "0" to "255")
float_to_string(@Float64.0)             -- returns String
string_strip(@String.0)                 -- returns String (trim whitespace)
```

String concatenation uses a function, not an operator. There is no `+` on strings.

String memory is managed by the conservative mark-sweep garbage collector. See Chapter 11, Section 11.5 for the string pool implementation.

### 4.13.1 String Interpolation

String interpolation provides ergonomic syntax for building strings from mixed types. The syntax uses `\(expr)` inside double-quoted strings, and the interpolated expressions are evaluated first to last:

<!-- vera:template name="interpolations" sample="0"
private fn example(@String, @Int, @Int -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
Tuple(
()
, $line
);
  ()
}
-->

<!-- vera:in template="interpolations" -->
```vera
"hello \(@String.0)"               -- embeds a String value
"x = \(@Int.0)"                    -- auto-converts Int to String
"a=\(@Int.1), b=\(@Int.0)"        -- multiple interpolations
"\(@String.0)"                     -- interpolation-only (no literal text)
"len=\(string_length(@String.0))"  -- function call inside interpolation
```

**Type rules.** An interpolated string is an expression of type String. Each interpolated expression is type-checked independently:

- If the expression has type String, it is used directly.
- If the expression has type Int, Nat, Bool, Byte, or Float64, it is automatically converted using the appropriate built-in (`int_to_string`, `nat_to_string`, `bool_to_string`, `byte_to_string`, `float_to_string`). A `Byte` prints as its value in decimal, as an `Int` does: `"\(@Byte.0)"` is `"65"` for the byte 65, not `"A"`; `string_from_char_code` makes the one-character string of an ASCII code.
- All other types produce error E148.

Membership is decided on the expression's **resolved** type, not on how that type is spelled: a type alias and a refinement type both interpolate exactly as the primitive they resolve to (`type Warm = { @Float64 | @Float64.0 > 0.0 };` renders as a `Float64`). A refinement predicate constrains which values exist; it does not change how one of them prints.

**Canonical form.** `InterpolatedString` is a first-class AST node and the canonical representation for strings with embedded expressions. The formatter preserves interpolation syntax; it does not desugar to `string_concat`/`*_to_string` chains.

**Compilation.** At the WASM level, interpolation desugars to a chain of `string_concat` and `*_to_string` calls. For example, `"a=\(@Int.0), b=\(@Bool.0)"` becomes `string_concat(string_concat(string_concat("a=", int_to_string(@Int.0)), ", b="), bool_to_string(@Bool.0))`.

**Limitation.** Expressions inside `\(...)` cannot contain string literals (nested `"` terminates the outer string in the regex lexer). Use `let` bindings for expressions that require string arguments:

<!-- vera:template name="built-string" sample="\"a\""
public fn example(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="built-string" -->
<!-- vera:run fn="example" stdout="result: ab" -->
```vera
let @String = string_concat("a", "b");
"result: \(@String.0)"
```

## 4.14 Expression Precedence (Complete)

From highest to lowest precedence:

| Level | Operators | Associativity |
|-------|-----------|---------------|
| 10 | Function application `f(...)`, array index `a[i]` | Left |
| 9 | Unary `-`, `!` | Prefix |
| 7 | `*`, `/`, `%` | Left |
| 6 | `+`, `-` | Left |
| 5 | `<`, `>`, `<=`, `>=` | None |
| 4 | `==`, `!=` | None |
| 3 | `&&` | Left |
| 2 | `\|\|` | Left |
| 1.5 | `==>` | Right |
| 1 | `\|>` | Left |

Parentheses can override precedence: `(@Int.0 + @Int.1) * @Int.2`.

## 4.15 No Loops

Vera has no loop constructs (`for`, `while`, `loop`). All iteration is expressed as recursion. Recursive functions must declare a `decreases` clause for termination checking (see Chapter 6), unless their effect row names `Diverge` (Chapter 7, Section 7.7.3).

This is deliberate: loops require reasoning about mutable state across iterations, which is a weakness of LLMs. Recursion with explicit base cases and structural decomposition is a more pattern-matchable structure.

## 4.16 No Mutation

There are no assignment statements, and all `let` bindings are immutable. State changes are handled through the effect system (Chapter 7).

The only way to "modify" data is to construct a new value. This is the standard functional programming approach, and Vera's garbage collector handles the allocation overhead.

## 4.17 Typed Holes

A **typed hole** is written `?` and stands in for an expression the author has
not yet written. Its type is inferred from the position it occupies, so a
partial program still type-checks and the surrounding slot, contract, and
effect machinery can be explored before every expression is filled in.

A hole is a development aid, not a runtime value:

- `vera check` reports each hole as a **warning** (`W001`): a partial program
  type-checks, but every unfinished spot is surfaced.
- `vera compile` / `vera run` **reject** a program that still contains a hole
  (`E614`), since a hole has no runtime behaviour and can never be executed.

For example, a hole can stand in for an unwritten sub-expression:

<!-- vera:no-run category="typed-hole" reason="it holds a typed hole, which vera run refuses (E614)" -->
```vera
public fn scale(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + ?
}
```

Here `?` is the second operand of `+`, so it is inferred to have type `@Int`.
`vera check` accepts this function (reporting `W001`); `vera compile` rejects it
(`E614`) until the hole is filled in.

Replace each `?` with a concrete expression of the inferred type before
compiling.
