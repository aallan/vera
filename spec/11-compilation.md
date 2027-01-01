# Chapter 11: Compilation Model

## 11.1 Overview

Vera programs compile to WebAssembly (WASM). The source is parsed and transformed into an AST; the resolver gathers the module closure and binds every name to the declaration it denotes; the type checker checks the program; and the typed program (`vera/typed.py`) is then built once, holding every generic instance and clone. The code generator translates that typed program into a WASM module. `vera compile` and `vera run` do not run the contract verifier. `vera verify` runs it over the same typed program and then, unless `--no-reconcile` is given, compiles the program in process and matches each runtime-check claim against the checks the compiled module holds: a claim no check answers is an error (`E541`), a check no claim accounts for is a warning (`W004`), and a program holding typed holes skips the match with a warning (`W005`).

![The compilation pipeline: parse to a Lark tree, transform to a typed AST, resolve the module closure and bind every call, type-check into diagnostics and build one typed program; verification classifies each obligation as Tier 1 or Tier 3, and compilation emits WAT plus a WASM binary, contract guards included, without reading the verifier's result.](../assets/diagrams/pipeline.svg)

<details>
<summary>Text version</summary>

```text
Source (.vera)
  │
  ├── Parse          → Lark parse tree
  ├── Transform      → Typed AST
  ├── Resolve        → module closure, every call bound to its declaration
  ├── Type Check     → Diagnostics
  ├── Typed program  → instances, clones and obligation sites, each built once
  │     │
  │     └── Verify   → VerifyResult (Tier 1/3 classification); vera verify
  │                    then compiles and matches each Tier 3 claim to a check
  └── Compile        → CompileResult (WAT text + WASM binary); vera compile
                       and vera run do not run Verify
```

</details>

The compilation target is a standalone WASM module containing:
- Exported functions (callable from the host or other modules)
- A linear memory segment (for string constants and heap-allocated ADTs)
- Imported host functions (for IO and the other host-backed effects)
- One exported mutable global for each `State<T>` cell the program uses (Section 11.7.2)
- An optional data section (for string literals)

This core module is the canonical compilation target and the default
(`--target wasm`). Two alternative targets package it for other hosts
without changing its emission: `--target browser` wraps it in a
self-contained JS bundle (Section 12.9), and
`--target wasi-p2` wraps it in a WebAssembly component whose host
imports are implemented over WASI 0.2 interfaces, covering the IO and
Random host families (Chapter 13).

Every module the compiler writes is valid WebAssembly, checked before it is written: the core module is validated where it is assembled and a `--target wasi-p2` component where it is built, and one that does not validate is a compiler defect reported as `E699`, with no file written, because a program is written to be mechanically checked (DESIGN.md, "Checkability over correctness") and a module no loader accepts is a failure the compiler can find itself.

## 11.2 Type Mapping

Vera types map to WASM value types as follows:

| Vera Type | WASM Type | Notes |
|-----------|-----------|-------|
| `Int` | `i64` | 64-bit signed integer |
| `Nat` | `i64` | Non-negativity enforced by contracts, not by WASM type |
| `Bool` | `i32` | `0` = `false`, `1` = `true` |
| `Byte` | `i32` | Unsigned 0-255; uses unsigned comparison ops (`i32.lt_u`, etc.) |
| `Float64` | `f64` | 64-bit IEEE 754 floating point |
| `Unit` | *(none)* | Functions returning `Unit` have no WASM result type |
| `String` | `i32, i32` | Pointer and length pair (UTF-8 bytes in linear memory) |
| `Array<T>` | `i32, i32` | Pointer and length pair (elements in linear memory); see Section 11.12 |
| ADTs | `i32` | Heap pointer to tagged union (see Section 11.6) |
| Function types | `i32` | Heap pointer to closure struct (see Section 11.10) |

Generic type variables are resolved via monomorphization: each concrete instantiation of a `forall<T>` function produces a specialised copy with type variables replaced by concrete types (e.g. `identity$Int`). Type aliases are resolved through their definitions: function type aliases (e.g. `type IntToInt = fn(Int -> Int) effects(pure)`) resolve to `i32` closure pointers, and refinement type aliases (e.g. `type PosInt = { @Int | @Int.0 > 0 }`) resolve to their base WASM type (see Section 11.15). String and Array types compile to `(i32, i32)` pairs in function signatures; each Vera parameter expands to two WASM parameters (pointer and length), and String/Array return types use WASM multi-value return `(result i32 i32)`. Functions using non-compilable types in their signatures are skipped with a warning.

### 11.2.1 Nat as i64

`Nat` and `Int` share the same WASM representation (`i64`). The non-negativity invariant of `Nat` is enforced by the contract system (preconditions, postconditions), not by the WASM type. This avoids the overhead of runtime range checks on every arithmetic operation while maintaining the correctness guarantee through verification.  A `@Nat` holds `0 .. 2^63 - 1` (Section 2.2), the non-negative half of the `i64`, so every operation reads it as the `@Int` operation reads the same `i64`: comparison, `/`, `%` and rendering take it as the non-negative number it is, and reading a `@Nat` as an `@Int` (at a return, a `let`, a call argument, a field, a component, an arm of a join or an operand) is the identity, with no obligation and no guard.

The one operation that can violate the non-negativity invariant despite well-typed operands is `@Nat` subtraction (`@Nat - @Nat`).  At every site whose operands are both `@Nat` the compiler emits a Tier-1 proof obligation `lhs >= rhs`, discharged at Tier 1 when a precondition or path condition proves it, refused with `E502` and a counterexample when the solver refutes it (`@Nat.1 - @Nat.0` under `requires(true)`), and otherwise dropped to Tier 3 behind the guard below.  A literal is an `Int` (Section 4.2), so `@Nat.0 - 1` and `0 - 1` are `@Int` subtractions, with the overflow obligation below; bound into a `@Nat` slot, their value is the narrowing that slot obligates (`E503`).  The codegen is type-driven, not tier-driven: it emits the guarded subtraction at *every* such site regardless of the verifier's tier (a Tier-1 discharge means the guard provably never fires, but it is still emitted).  Both operands are non-negative `i64`s, so the signed comparison orders them as the values they are:

```wat
(if (i64.lt_s lhs rhs)
  (then
    (call $vera.trap (i32.const 4) (i32.const <msg>) (i32.const <len>))
    unreachable))       ;; traps with WasmTrapError(kind="nat_underflow")
(i64.sub lhs rhs)
```

The trap names itself ([#1479](https://github.com/aallan/vera/issues/1479)): before its `unreachable` the guard signals `nat_underflow` through the `vera.trap` host import (Section 11.8.5), with a message quoting the two operands and the `requires(lhs >= rhs)` that discharges the site's obligation (`` @Nat subtraction `@Nat.1 - @Nat.0` would be negative (line 4): ... Add `requires(@Nat.1 >= @Nat.0)` ... ``), so a dynamic underflow reports its own kind and Fix paragraph rather than the generic `unreachable`.

Arithmetic **overflow** of `@Int`/`@Nat` addition, subtraction, and multiplication (`+`/`-`/`*`) is handled the same way ([#798](https://github.com/aallan/vera/issues/798)). Because `Int` and `Nat` share the `i64` representation, the machine's instructions for these operations wrap under two's-complement arithmetic, and Vera's operations do not, so each such site has a Tier-1 proof obligation that the `result` stays in the signed 64-bit range (for a `@Nat` operation as for an `@Int` one, since a `@Nat` is the non-negative half of the same `i64`), classified at the operands' **common arithmetic type** (`@Int` if either operand is `@Int`, else `@Nat`), with `@Nat` subtraction excluded, being the underflow obligation above.  `abs` has the same obligation at its call: its result for `-2^63` is `2^63`, which no `@Nat` holds, so the call traps there with the same `overflow` kind.  The negation of an `@Int` that is not a literal is the subtraction `0 - x`, with that subtraction's obligation and guarded lowering; a negated literal is a constant, and the negation of a `@Nat` is the bare `i64.sub` from zero. The verifier discharges it three ways: result provably in range → **Tier 1**; provably out of range → a compile error (**E528**) raised *before* codegen; otherwise (dynamic operands) **Tier 3**. As with `@Nat` subtraction, the codegen is type-driven, not tier-driven: it emits the guarded op at every such site regardless of the verifier's tier (a Tier-1 discharge means the guard provably never fires, but it is still emitted). The overflow trap is classified `kind="overflow"`: the guard signals `overflow` through the `vera.trap` host import (Section 11.8.5) immediately before its `unreachable` ([#808](https://github.com/aallan/vera/issues/808), [#1479](https://github.com/aallan/vera/issues/1479)), so a dynamic overflow surfaces the dedicated overflow diagnostic and its Fix paragraph rather than the generic `unreachable` kind. The obligation stays sound because the function traps on overflow before it can return a wrapped value.

Authors lift Tier-3 functions back to Tier 1 by adding `requires lhs >= rhs` clauses. Subtraction sites that do not produce a `Nat`-typed result (e.g., `@Int - @Int`) have no *underflow* obligation; they may produce negative values, which is well-defined for `Int` (they remain subject to the overflow obligation described above). `@Byte` arithmetic is not permitted by the type checker (`Byte` is excluded from `NUMERIC_TYPES` in `vera/types.py`), so the underflow obligation needs no `Byte` extension; allowing `@Byte` arithmetic with both underflow and overflow guards is tracked speculatively as [#564](https://github.com/aallan/vera/issues/564). The verifier checks the `@Nat >= 0` invariant at subtraction sites (in any position, including a function's return expression) and wherever an `@Int` value narrows into a `@Nat` slot. That covers the binding sites (`let` bindings, call arguments, constructor fields, top-level match binds, and literal-tuple destructures, plus the pure-literal `let @Nat = 0 - 1` case the subtraction obligation defers, [#552](https://github.com/aallan/vera/issues/552)); the projection and instantiation sites (ADT sub-pattern binds such as `match opt { Some(@Nat) -> }` on `Option<Int>`, non-literal tuple destructures, generic constructor / effect-operation / function formals instantiated to `@Nat`, and imported ADT constructors, [#747](https://github.com/aallan/vera/issues/747)), so every narrowing **binding site** is statically obligated; and the function **return** position ([#758](https://github.com/aallan/vera/issues/758)): a bare `@Int`→`@Nat` narrowing at a return slot (including an `if`/`match` tail) is obligated `result >= 0` under the body's path conditions, and codegen emits the mirroring return guard so an unverified compile traps rather than returning a negative through the `@Nat` slot. The Tier-3 runtime guard backs every **pattern-bind** and return site, the tuple component at construction included ([#1416](https://github.com/aallan/vera/issues/1416)), with the exceptions §11.17 states: one ARGUMENT site (`string_slice`'s clamped index; a user-declared effect operation's argument is never reached, its row refused at check with `E340`). Every construction position (a constructor field, a tuple component, an array element, a `Map` value) takes the §2.6.5 predicate ([#1426](https://github.com/aallan/vera/issues/1426)) and the sign ([#1440](https://github.com/aallan/vera/issues/1440)).  What stays unguarded is a refinement whose base no guard can be emitted for: one that is itself a refinement (refused `E618` at a function boundary, disclosed `E506` at an internal bind) or one that erases at run time.  A tripped guard reports `kind="nat_guard"` with the `requires(... >= 0)` fix rather than the generic `unreachable` paragraph ([#754](https://github.com/aallan/vera/issues/754)).  A generic-instantiated constructor field is guarded from the argument's own recorded target rather than from the per-ADT layout bitmap, which describes the DECLARED field types and is False at every instantiation ([#757](https://github.com/aallan/vera/issues/757)), and so is a generic function's argument at a formal instantiated to `@Nat`, the callee a user, prelude or built-in generic alike: the specialisation is named from the arguments' own types (§11.4.1), so `pick(-3, 5)` returned into a `@Nat` calls `pick` at `Int`, whose formals do not carry the instantiation the expected type fixed (§4.2). Every BUILT-IN effect operation's argument is guarded from its declared formals, read from the registry the checker typed the call against (a user-declared effect's is not; see §11.17), the `State` write boundaries and the `Exn` `throw` payload included ([#1203](https://github.com/aallan/vera/issues/1203), [#1268](https://github.com/aallan/vera/issues/1268)).

### 11.2.2 Unit as Void

Functions with return type `Unit` compile to WASM functions with no result type. The caller does not receive a return value. This matches WASM's native support for void functions and avoids allocating a dummy return value.

### 11.2.3 String Representation

String values are pairs `(ptr: i32, len: i32)` where `ptr` is a byte offset into linear memory and `len` is the length in bytes. String constants are stored in the WASM data section (see Section 11.5).

## 11.3 Expression Compilation

Each AST expression node compiles to a sequence of WASM instructions that leaves the result on the operand stack.

### 11.3.1 Literals

| Expression | WASM Output |
|------------|-------------|
| `IntLit(42)` | `i64.const 42` |
| `FloatLit(3.14)` | `f64.const 3.14` |
| `BoolLit(true)` | `i32.const 1` |
| `BoolLit(false)` | `i32.const 0` |
| `UnitLit` | *(nothing)* |
| `StringLit("hello")` | `i32.const <offset>  i32.const <length>` |

### 11.3.2 Slot References

`SlotRef(@T.n)` compiles to `local.get $N`, where `$N` is the WASM local index corresponding to the De Bruijn reference. The code generator maintains a `WasmSlotEnv` that maps typed De Bruijn indices to WASM local indices, mirroring the `SlotEnv` used by the SMT translation layer.

### 11.3.3 Arithmetic and Comparison

Binary operators compile to their WASM equivalents.  The left operand's code is emitted before the right operand's, so the left operand is evaluated first, a trap or an effect in it happening before any in the right one (Section 4.1):

| Operator | Int/Nat (i64) | Float64 (f64) | Bool (i32) |
|----------|---------------|---------------|------------|
| `+` | `i64.add` | `f64.add` | n/a |
| `-` | `i64.sub` | `f64.sub` | n/a |
| `*` | `i64.mul` | `f64.mul` | n/a |
| `/` | `i64.div_s`, then a Euclidean adjustment | `f64.div` | n/a |
| `%` | `i64.rem_s`, then a Euclidean adjustment | `$vera_f64_rem`, then a Euclidean adjustment | n/a |
| `==` | `i64.eq` | `f64.eq` | `i32.eq` |
| `!=` | `i64.ne` | `f64.ne` | `i32.ne` |
| `<` | `i64.lt_s` | `f64.lt` | `i32.lt_s` |
| `>` | `i64.gt_s` | `f64.gt` | `i32.gt_s` |
| `<=` | `i64.le_s` | `f64.le` | `i32.le_s` |
| `>=` | `i64.ge_s` | `f64.ge` | `i32.ge_s` |
| `&&` | n/a | n/a | an `if`, below |
| `\|\|` | n/a | n/a | an `if`, below |

Integer `/` and `%` are Euclidean (Section 4.4), and WASM's `i64.div_s` and `i64.rem_s` truncate toward zero, so each is followed by an adjustment where the truncated remainder `r` is negative: the quotient moves one step away from zero, down for a positive divisor and up for a negative one, and the remainder gains `|b|`. The adjustment is computed with wrapping `i64` arithmetic, which gives the exact result for a divisor of `INT_MIN` (`r + |INT_MIN|` is `r - INT_MIN`, in range). `i64.div_s` keeps its traps: a zero divisor, and `INT_MIN / -1`. A quotient's adjustment reads the remainder with a second `i64.rem_s` of the same operands, which the `i64.div_s` before it has already shown cannot trap.

WASM has no `f64` remainder instruction, so Float64 `%` calls `$vera_f64_rem`, a module helper that computes C's `fmod` exactly by integer long division on the operands' significands (no rounding: the truncated remainder of two `Float64` values is itself a `Float64`), and then adds `|b|` where that remainder is negative and `b` is finite. That addition is the one rounding Section 4.4 states.

`-` on `@Nat` operands compiles to the bare `i64.sub` shown above only at sites exempt from the underflow guard (e.g. pure-literal subtractions). Where the guard applies (a statically-`@Nat` result with `@Nat` operand provenance, §11.2.1), it is emitted regardless of the verifier's tier: the codegen is type-driven, not tier-driven, so a Tier-1 discharge of `lhs >= rhs` means the guard provably never fires, not that the bare `i64.sub` is emitted instead.

Float64 comparisons return `i32` (0 or 1), matching WASM's native comparison semantics.

Unary operators:

| Operator | WASM Output |
|----------|-------------|
| `-` (Int negation) | `i64.const 0  [expr]  i64.sub` |
| `-` (Float64 negation) | `f64.neg` |
| `!` (Boolean not) | `[expr]  i32.eqz` |

`&&`, `||` and `==>` evaluate their right operand only where the left operand does not determine the result (§4.6), so each compiles to a structured `if` (Section 11.3.5) over the left operand, and a trap or an effect in the right operand happens only where the right operand is evaluated:

| Operator | WASM Output |
|----------|-------------|
| `a && b` | `[a]  if (result i32)  [b]  else  i32.const 0  end` |
| `a \|\| b` | `[a]  if (result i32)  i32.const 1  else  [b]  end` |
| `a ==> b` | `[a]  if (result i32)  [b]  else  i32.const 1  end` |

### 11.3.4 Comparison Type Awareness

When both operands of a comparison are `Bool` (i32), the compiler uses `i32` comparison instructions instead of `i64`. The operand type is inferred from the AST node type (literals, slot reference type names, result references). This avoids type mismatches in WASM validation.

### 11.3.5 Control Flow

`IfExpr` compiles to a WASM structured `if/else`:

```wat
[condition]
if (result <type>)
  [then_branch]
else
  [else_branch]
end
```

If both branches have type `Unit`, the `(result ...)` annotation is omitted.

### 11.3.6 Let Bindings and Blocks

`LetStmt` evaluates the initialiser and stores it in a WASM local:

```wat
[initialiser]
local.set $N
```

The local is registered in the `WasmSlotEnv` so subsequent `SlotRef` nodes resolve to the correct local index.

Translation gives each value, a `let`'s or a temporary's, a number of its own. When the text of a declaration, a lifted closure or a derived `show` or `hash` is complete, the compiler renumbers its locals by where each value is live, so two values of one WASM type share a local when neither is live while the other is. The number of locals such a function declares therefore follows the number of values it holds at once, not the number it computes. A parameter keeps its index and its local. The renumbering changes the operand of `local.get`, `local.set` and `local.tee` and nothing else.

The compiler then checks every function it renumbered: on every path, each `local.get` reads a value that some instruction wrote, and the value it read under the original numbers. A function that fails the check is a compiler defect reported as `E699`, and no module is produced.

`Block` compiles each statement sequentially, then compiles the final expression. `ExprStmt` (side-effect statements like `IO.print(...)`) compile the expression and add `drop` if it produces a value.

### 11.3.7 Function Calls

`FnCall(name, args)` compiles to:

```wat
[arg0] [arg1] ... [argN]
call $:name
```

Arguments are evaluated left to right onto the stack, then the function is called. Recursive calls work naturally since WASM supports calling functions by name within the same module.

A declaration's function is named `$:` followed by its link name: the declared name for an entry-file or prelude function, `mod$<path>$<name>` for a module's (`mod$util$helper` for `helper` in `module util;`), and `<parent>$where$<name>` for a `where` helper, a monomorphized clone appending its type arguments (`$:identity$Int`).  No function code generation writes for itself (the allocator `$alloc`, the collector `$gc_collect`, a lifted closure `$anon_0`, a derived `$eq_Shape`) has a `:` in its name, and no Vera identifier can, so a declaration and a generated function never share a symbol.

`QualifiedCall(IO, print, args)` compiles to a call to the corresponding host import:

```wat
[args]
call $vera.print
```

## 11.4 Function Compilation

### 11.4.1 Compilable Subset

A function is compilable if:

1. All parameter and return types map to WASM types (Section 11.2): primitives, ADTs, or monomorphized generics
2. The function body uses only supported expression types
3. Effects are `pure` or built-in: every built-in effect (`IO`, `State<T>`, `Exn<E>`, `Http`, `Async`, `HttpServer`, `Inference`, `DB`, `Random`, `Diverge`) compiles, with `T` and `E` compilable types; a row naming a user-declared effect, `State` or `Exn` without its type argument, or, in the function's own row, a row variable, is refused at check (`E340`, Sections 7.2 and 7.6), and so is a call of a user-declared effect's operation
4. Every `handle` expression handles `State<T>` or `Exn<E>`; a handler for any other effect is refused at check (`E340`)

Generic (`forall<T>`) functions are compiled via monomorphization: for each instantiation a program needs, a specialised copy is produced with type variables replaced by concrete types. The instantiations are derived once, after the check: each generic call in a body that is not generic is instantiated at the type arguments the checker inferred there, and each generic call in an instance's own body at its inferred type arguments read under that instance's, transitively. Each copy is built once, named by its generic and its type arguments (`identity$Int`, `gid$Box_LInt_R` for `Box<Int>`), and the verifier and code generation read the same copies; each generic call names the instance it calls, so the call site and the specialisation are named the same way wherever the call is written. A judgment that depends on what a generic is instantiated at (an ability constraint, a `State<T>` cell, an `Exn<E>` payload, a handler's declared state, a `Map` or `Set` component) is made there too, at the call that chooses the type arguments, so a program the check accepts is a program code generation builds.

A call's type arguments are what its arguments' types fix.  A position an argument's type leaves open fixes nothing and is nobody's: an empty array literal's element type, and a type variable a nested call left unresolved, which leaves that call as a fresh variable, under no name a caller can share.  The arguments beside it fill the position (`pick_first([], 5000000000)` is `pick_first$Int`), and a type variable no argument fixes, and that the type the call's result is expected at gives no type (Section 5.9), is instantiated at a phantom type, `Bool`, which no value of the call's arguments holds: `same(empty(()), empty(()))` is `same` at `Option<Bool>`, in any function, however its type variables are named.  Every other type variable in an argument's type is the enclosing function's own, whatever its name: in `forall<T> fn wrapped(@T -> @Bool)`, the call `same(Some(@T.0), Some(@T.0))` instantiates `same`'s `T` at the caller's `Option<T>`.

A program whose instances would never end is refused at check (`E139`).  Each generic call in a generic's body instantiates its callee's type parameters at types over the caller's.  Where one of those types is larger than the caller's parameter it holds (`Option<T>` for `T`), and the calls lead back to the caller, every instance needs one at a larger type.  For `f<T>` calling `g` at `Option<T>` and `g<U>` calling `f` at `Option<U>`, `f<Int>` needs `g<Option<Int>>`, which needs `f<Option<Option<Int>>>`, and so on.  A type parameter reaches a cell where its generic names a `State<T>` or `Exn<T>` of it, or calls a generic whose own parameter reaches one at a type that holds it.  Such a parameter has an instance for each whole type, since a refinement is part of a cell's type (Section 7.5.1), so a refinement of it is a larger type too: `{ @T | true }` for `T`.  Any other parameter has one instance for a type and its refinements.  Each call that grows such a cycle is refused at the call, whether or not anything instantiates the cycle, as a data declaration whose recursion is not regular is (Section 2.4, `E129`).

A function that passes the check and fails any of these criteria is skipped with a diagnostic warning; the check refuses the rows, operations and handlers items 3 and 4 name (`E340`), so they never reach the skip. This is analogous to the verifier's Tier 3 classification: the compiler degrades gracefully rather than failing.

A skip propagates to callers: every function that calls a skipped function (directly, transitively, or from a lifted closure body) is itself dropped from the emitted module with an `[E620]` warning naming the root skipped function and its skip location, so the module always assembles (a call to an absent function can never reach WebAssembly validation) and exported functions outside the dropped call subgraph are unaffected.

Indirect calls propagate on the same rule. A closure is applied through the module's function table, which exists only while at least one closure compiles; if every closure in a program is dropped, or the program applies a closure-typed parameter while writing no closure literal at all so no table is populated, a function that applies one, through `apply_fn` on a closure-typed parameter or through a monomorphized combinator, has no reachable target and is dropped with its own `[E620]`. A module therefore never contains an indirect call without a function table to dispatch on: the refusal names the construct to fix rather than deferring to a WebAssembly error at load time.

### 11.4.2 Registration Before Compilation

The code generator registers every function before it compiles any body, so all function names are available for forward references and mutual recursion.

**Registration:** Hoist each `where` helper to a top-level declaration named after its parent, then register the declarations of imported modules, the program's own function signatures (which shadow imports), and the prelude's data types and the library functions the program reaches (Chapter 9, Section 9.1.2); a library function the program does not reach is neither registered nor compiled. Then emit a concrete clone of each generic function for each instantiation the checker recorded (Section 11.4.1), and rewrite each ability operation call to the concrete expression for its type.

**Compilation:** For each registered function, compile the body to WASM instructions. Allocate locals, translate the body, and emit the function definition. The bodies of imported functions are compiled after the program's own (Section 11.16), and the module is assembled from the compiled functions.

### 11.4.3 Where-Block Functions

Functions declared in `where` blocks are compiled as module-level WASM functions alongside the parent function. They are visible to the parent function and to each other (supporting mutual recursion within the where block).

### 11.4.4 Exported Functions

All compiled `public` top-level functions are exported from the WASM module, except one that leaves `State<T>` unhandled or takes a `Never` (Chapter 12, Section 12.3.3). `private` functions and where-block functions are internal (not exported).

## 11.5 String Pool

String literals are stored in the WASM data section. A `StringPool` tracks all string constants encountered during compilation and assigns each a unique `(offset, length)` pair.

Identical strings are deduplicated: if the same string literal appears multiple times, it is stored once in the data section and both references share the same offset.

The data section is emitted as:

```wat
(data (i32.const 0) "Hello, World!Goodbye")
```

All strings are concatenated into a single data segment starting at offset 0. Each `StringLit` compiles to `i32.const <offset>  i32.const <length>`, pushing the pointer and length onto the stack.

## 11.6 Linear Memory

The WASM module exports its linear memory as `"vera.memory"`, declared at the number of 64 KiB pages that holds the string constants and the GC regions, at least one (Chapter 12, Section 12.2.3). This memory holds:

- **String constants** (data section, starting at offset 0)
- **GC regions**: the shadow stack, the mark worklist and, for a program holding host-backed values, the wrapper table
- **Heap data**: ADTs, closures, arrays and strings built at run time, above the GC regions

A bump allocator with a free-list overlay manages heap allocation, and a conservative mark-sweep collector reclaims unreachable blocks. A mutable global `$heap_ptr` tracks the next free byte. The `$alloc` internal function allocates with 8-byte alignment and returns a pointer to the allocated block. The allocator, collector and heap global are emitted when the program needs them: it declares a `data` type or allocates, among other triggers. Chapter 12, Section 12.5 gives the layout, the allocator and the collector.

ADT constructors allocate heap blocks containing a tag (i32) followed by field values at computed offsets. Match expressions dispatch on the tag and extract fields at the corresponding offsets.

The memory is exported so the host runtime can read string data for IO operations.

## 11.7 Host Bindings

### 11.7.1 IO

The `IO` effect is implemented via host imports. Each IO operation the program uses generates a corresponding import, except `read_file`, `write_file`, `read_line` and `read_char`, which the standard library defines over `read_bytes`, `write_bytes`, `read_stdin_byte` and `read_key_byte` (Chapter 9, Section 9.5.1): a program that uses one is compiled with its library definition, which imports the byte operation. The WASM import signatures:

| Operation | Import signature |
|-----------|-----------------|
| `print` | `(import "vera" "print" (func $vera.print (param i32 i32)))` |
| `read_stdin_byte` | `(import "vera" "read_stdin_byte" (func $vera.read_stdin_byte (result i32)))` |
| `read_bytes` | `(import "vera" "read_bytes" (func $vera.read_bytes (param i32 i32) (result i32)))` |
| `write_bytes` | `(import "vera" "write_bytes" (func $vera.write_bytes (param i32 i32 i32 i32) (result i32)))` |
| `args` | `(import "vera" "args" (func $vera.args (result i32 i32)))` |
| `exit` | `(import "vera" "exit" (func $vera.exit (param i64)))` |
| `get_env` | `(import "vera" "get_env" (func $vera.get_env (param i32 i32) (result i32)))` |
| `read_key_byte` | `(import "vera" "read_key_byte" (func $vera.read_key_byte (result i32)))` |
| `sleep` | `(import "vera" "sleep" (func $vera.sleep (param i64)))` |
| `time` | `(import "vera" "time" (func $vera.time (result i64)))` |
| `stderr` | `(import "vera" "stderr" (func $vera.stderr (param i32 i32)))` |

`read_stdin_byte` and `read_key_byte` return one `i32`, a byte or an error: `0` to `255` is the byte, `-1` is the end of input, and any other value is the address of an `Err` holding the host's sentence, which the host allocates on that path alone (a heap address is never below 256). The module turns the number into the operation's `Result<Byte, String>` in one function, `$host_byte_result`, which every such import's call is followed by. For a failure it replaces the `Err`'s sentence with `stdin: ` followed by the host's sentence, so no host's failure reads as the end of input (Chapter 9, Section 9.5.1).

Only the operations the program uses are imported. Operations that return host-allocated data (`read_stdin_byte`, `read_key_byte`, `read_bytes`, `write_bytes`, `args`, `get_env`) cause the module to export its `$alloc` function, as `"vera.alloc"`, so the host can allocate WASM memory.  A module that exports `"vera.alloc"` also exports `$alloc_n`, the function every built-in sizes its result through, as `"vera.alloc_n"` (Chapter 12, Section 12.2.3).  Every name the module exports its runtime under starts with `vera.`, which no Vera identifier can spell, so a program's public function named `alloc` is exported beside the allocator.

`IO.exit` emits `unreachable` after the call: the import records the exit code and returns, and the `unreachable` ends the program (Section 11.8.5). Operations returning `Result` or `Option` return an `i32` heap pointer to the ADT; operations returning `String` or `Array<String>` return an `(i32, i32)` pair.

### 11.7.2 State\<T\>

A `State<T>` cell is a mutable global of the module, one for each cell type the program uses, and its value is held nowhere else. `State<T>` imports nothing: `get` reads the global and `put` writes it.

```wat
(global $state_Int (export "vera.state.Int") (mut i64) (i64.const 0))

global.get $state_Int   ;; get(())
global.set $state_Int   ;; put(x), with x on the stack
```

The global holds the current cell, the innermost handler's. A handler keeps the value it replaces in a local of its own function and puts it back when it ends (Section 11.11.1). A function that declares `State<T>` in its effect row reads and writes the same global, whichever function's handler set it.

A scalar cell (`State<Int>`, `State<Nat>`, `State<Bool>`, `State<Byte>`, `State<Float64>`) has its own WASM type, and a compound, `data`, `Map` or function-valued cell (`State<Option<Int>>`, `State<Map<String, Int>>`) is an `i32`, a heap pointer, whose global is a root of the garbage collector (Chapter 12, Section 12.5.4). WebAssembly requires an initialiser on a global, and the `const 0` there is no value of the cell, which has none until a handler sets it (Chapter 7, Section 7.5.1). Its export is named `vera.state.` and the name of the cell's type, and Chapter 12, Section 12.4.2 states that name. A row with several effects (`effects(<State<Int>, IO>)`) uses the globals of its cells beside the imports of its other effects.

## 11.8 Runtime Contract Insertion

Every **non-trivial** contract that code generation can express is compiled as a runtime check, regardless of the verifier's tier.  A contract it cannot express is skipped with no check.  A non-trivial `ensures` on a function that returns a `String` or an `Array` is such a contract and is not compiled into a check, including a clause that reads only the parameters.  Where the verifier does not prove such a contract either, it discloses it as neither proved nor checked (`tier3_unguarded`, `E543`) rather than count it as a Tier 3 runtime check. Code generation is tier-agnostic: it never consults the `VerifyResult`, and `vera/codegen/contracts.py` has no notion of tiers, exactly as the arithmetic-safety guards of §11.2 are type-driven, not tier-driven. Only *trivial* contracts are eliminated (§11.8.1).

The verifier's **Tier 1 / Tier 3** classification records whether Z3 discharged an obligation *statically*, not whether a runtime check is emitted. A **Tier 1** contract is one the verifier proved holds for all inputs, so its compiled check provably never fires, but it is emitted anyway, as a defensive backstop; a **Tier 3** contract is one the solver could not decide, and its check is the primary line of defence. Because the guard is present either way, a site where the verifier is unsound (a *false* Tier 1) surfaces as a loud runtime trap rather than a silent wrong answer: the runtime check is the backstop the static proof is not trusted to replace.  A contract code generation cannot express has no such backstop: a false Tier 1 of an `ensures` on a function that returns a `String` or an `Array` is checked by nothing.

### 11.8.1 Trivial Contract Elimination

Contracts of the form `requires(true)` and `ensures(true)` are detected syntactically and produce no runtime code. These are the most common contracts (used when the programmer has no meaningful precondition or postcondition to state).

### 11.8.2 Precondition Checks

Non-trivial `requires` clauses compile to checks at function entry:

```wat
;; requires(@Int.0 > 0)
local.get $param0
i64.const 0
i64.gt_s
i32.eqz
if
  i32.const <ptr>             ;; the contract's message, interned
  i32.const <len>
  call $vera.contract_fail    ;; report which contract failed
  unreachable                 ;; trap: precondition violated
end
```

The precondition expression is compiled to a Boolean value. If it is false (`i32.eqz`), the function reports the contract through `vera.contract_fail` (its message names the function, the clause and its text) and traps via `unreachable` (Section 11.8.5).

### 11.8.3 Postcondition Checks

Non-trivial `ensures` clauses compile to checks after the function body, except one on a function that returns a `String` or an `Array`, which code generation does not compile into a check (Section 11.8):

```wat
;; body computes result
[body]
local.set $result    ;; store result in temp local
;; ensures(@Int.result > 0)
local.get $result
i64.const 0
i64.gt_s
i32.eqz
if
  i32.const <ptr>             ;; the contract's message, interned
  i32.const <len>
  call $vera.contract_fail    ;; report which contract failed
  unreachable                 ;; trap: postcondition violated
end
local.get $result    ;; push result back for return
```

The body's return value is stored in a temporary local. The `@T.result` reference in the ensures clause resolves to this local. After the check passes, the result is pushed back onto the stack for return; a failed check reports through `vera.contract_fail` and traps, as a precondition does.

The same holds for every check that runs after the body: a non-trivial `ensures`, the guard of a refined return type, and the guards of a returned tuple's components and a returned collection's elements. A call in tail position compiles to `return_call` only where no check runs after it, so a function with such a check that calls itself in tail position is compiled as two functions:

- the **entry**, under the function's own name and export, which calls the body once with the arguments its caller passed and runs the checks on what the body returns. It holds no `return_call`.
- the **body**, which holds everything that runs before the body on each call (the refined parameters' guards, the preconditions, the `decreases` check) and the body itself. It keeps its tail calls: a self call in tail position transfers to the body by `return_call`, and a tail call of another function transfers to that function's entry.

```wat
(func $count (export "count") (param i64 i64) (result i64)
  local.get 0
  local.get 1
  call $count_body     ;; the loop, whose self tail calls transfer
  [postcondition checks, as above]
)
(func $count_body (param i64 i64) (result i64)
  [precondition checks]
  [body: ... return_call $count_body ...]
)
```

Every value a caller receives has passed the checks at the arguments that caller passed (Chapter 6, Section 6.2.2); a contract code generation does not compile into a check, such as a non-trivial `ensures` on a function that returns a `String` or an `Array` (Section 11.8), makes no check after the body, so such a function is not split for it. Each check is the one the function's `ensures` clause or return type obligates; the entry holds it once. A self call that is not in tail position calls the entry, so its value is checked. Any other function, one with no check after its body or with no self call in tail position, compiles as one function, as above.

### 11.8.4 State Expressions in Postconditions

Postconditions may reference `old(State<T>)` (the state value before the function body) and `new(State<T>)` (the state value after). The compiler handles these by snapshotting state at function entry.

For a function with `ensures(new(State<Int>) == old(State<Int>) + 1)`:

```wat
;; Snapshot old state at function entry (after preconditions)
global.get $state_Int
local.set $old_state    ;; save pre-execution value

;; [function body — may read and write the cell]

;; Postcondition check
global.get $state_Int      ;; new(State<Int>) — reads current value
local.get $old_state       ;; old(State<Int>) — reads snapshot
i64.const 1
i64.add
i64.eq
i32.eqz
if
  i32.const <ptr>            ;; the contract's message, interned
  i32.const <len>
  call $vera.contract_fail   ;; report which contract failed
  unreachable                ;; trap: postcondition violated
end
```

`old(State<T>)` resolves to a `local.get` of the saved snapshot. `new(State<T>)` resolves to a fresh `global.get` of the cell, which reads the current value. The snapshot local is allocated only when the function's ensures clauses reference `old()`. The snapshot of a cell that holds a heap pointer is also pushed onto the shadow stack where it is taken (Chapter 12, Section 12.5.4): a `put` in the body replaces the cell's own reference to that value, and a local is not a root. In a function compiled as an entry and a body (Section 11.8.3), the entry takes the snapshot before it calls the body and reads `new(State<T>)` after the body returns, so `old` is the state when the caller called and `new` the state when the function returns to it.

### 11.8.5 Trap Handling

A failed runtime check ends in the WASM `unreachable` instruction, and the instruction alone says nothing about which check failed.  So every check first signals its own cause through one of two host imports, and the host reports the trap as a `trap_kind`, a message and, where the kind defines one, its Fix paragraph (none for `contract_violation` and `host_error`, whose message already says what to do, or for `unknown`, where there is nothing general to suggest) ([#1479](https://github.com/aallan/vera/issues/1479)):

- **`vera.contract_fail(ptr, len)`**: a `requires`, `ensures`, `decreases` or refinement check, carrying the contract's own text, and the check a call makes of a built-in's declared precondition (`clamp` and `float_clamp`'s `lo <= hi`, Chapter 9, Section 9.6.10; the size bounds of `string_repeat`, `string_pad_start`, `string_pad_end` and `array_range`, Chapter 9, Sections 9.6.14, 9.6.22 and 9.6.3, the clause compiled at the call over the evaluated arguments before the size is narrowed to the 32 bits an allocation takes, Chapter 6, Section 6.4.3), carrying the built-in's signature, its `requires` and the call.  The kind is `contract_violation`.
- **`vera.trap(kind, ptr, len)`**: every other check, its kind as a code and, where the check carries one, its own message as an interned `(ptr, len)` (zero for a kind whose sites carry none): `overflow`, `nat_guard`, `nat_underflow` (Section 11.2.1), `assertion_failed` (Section 11.14.1), `index_out_of_bounds` (Section 11.12.3), `string_index_out_of_bounds` (`string_char_code`), `float_conversion` (`float_to_int`, `floor`, `ceil`, `round`), `heap_exhausted` (the allocator), and `uncaught_exception` (below).  One import carries every kind, so naming a new check costs a row in the kind table rather than an import of its own.

An exception can leave an entry point: a function whose effect row declares `Exn<T>` lets a `throw` no `handle[Exn<T>]` catches escape it, and the engine alone reports only that an exception was thrown.  So every such function is exported through a **boundary** (a function of the same signature, exported under its name, that calls it inside a `try_table` catching each tag the row declares, and no other exception), and the boundary signals `uncaught_exception` with a message naming the exception's type and, for an `Int`, `Nat`, `Byte`, `Bool` or `String` payload, the value thrown: "An `Exn<Int>` escaped `main`: no `handle[Exn<Int>]` caught it before the call returned, and the value thrown was 5".  The message is built in static scratch that belongs to no heap object, so nothing allocates on the way to the trap.  Every entry point is covered: `main`, a `vera run --fn` target, a `vera serve` handler, the function a `vera test` trial calls; and calls inside the module reach the function itself, so a `handle[Exn<T>]` anywhere below an entry point catches as it would without the boundary.

**How a program ends, and what a clause may intercept.**  The module decides both, and every host follows it ([#2099](https://github.com/aallan/vera/issues/2099)).  A program that does not return from its entry point is ended by a trap.  An import that ends a program (`vera.exit`, `vera.contract_fail`, `vera.trap`) records what the host will report and returns, and the module's own `unreachable` after the call stops the program.  No clause of a `try_table` catches a trap, on any host.  A host does not end a program by throwing an exception through the module: an engine may present one to the module's clauses, as a JavaScript engine does, and then a clause decides whether the program ends.

A clause of a `try_table` keeps only an exception it names by its tag.  A `catch_all` clause drops the exception it catches, so none is emitted.  A clause that must run on every exception is `catch_all_ref`: it runs its clean-up and throws the same exception on with `throw_ref`.  An exception the module does not name therefore always reaches the host, which reports it as it would with no clause in the way: a host binding's own error as `host_error`, and an exception no clause names as `uncaught_exception`.

A check inside a library function's body (Chapter 9, Section 9.1.2) never cites a line of the library's source, which is not a line of the program's file (Section 0.5.1).  A contract check already names its function by signature and the clause that failed; every other check names the library function where a program's own check names its line: "Array index out of bounds (in library function json_array_get)".  A check in a function in the library's reserved namespace is the exception, and Chapter 9, Section 9.1.2 gives its message.  The message is interned when the module is compiled, so every host prints the same text, and a host that places a trap in the program's source (`vera run`'s `E800`) places it at the nearest function on the call stack that is the program's own: the one whose call reached the library, or, where that call was in tail position (Section 11.3.7) and so left no frame of its caller, the nearest function that still has one.

An instruction that traps by itself names its cause through what the engine says about it: `i64.div_s` / `i64.rem_s` by zero as `divide_by_zero`, `INT_MIN / -1` as `overflow`, a float-to-integer truncation of NaN, an infinity or a value past its target range as `float_conversion`, a memory access outside linear memory as `out_of_bounds`, call-stack exhaustion as `stack_exhausted`, and an exception leaving an export no boundary wraps as `uncaught_exception`.  A host reads only the engine's own statement, never a name the program chose: wasmtime's structured trap code where it has one, otherwise only its reason after `Caused by:` (the backtrace above it names the program's functions), and under WASI 0.2 only the innermost frame's whole name, and only in the adapter module.  wasmtime gives a truncation past its range the reason it gives `INT_MIN / -1`, "integer overflow", so the wasmtime and WASI 0.2 hosts also read which instruction trapped, from the trapping frame's offset into the module or component; V8's messages already tell the two apart.  An `unreachable` that no signal precedes is one of the runtime's own internal traps (a WASI host I/O failure, a runtime tripwire such as the collector's, or a point the compiler emits as unreachable by construction), and reports the generic `unreachable` kind, whose Fix paragraph names exactly those causes and no check on a value the program computed.  `vera/trap_registry.py` holds the kind table, the code-generation emitters with the verifier obligation each is the runtime half of, and the roster of internal traps; the native (wasmtime), browser and WASI 0.2 hosts all read it, so one kind has one description and one remedy on every host.

## 11.9 CLI Commands

### 11.9.1 `vera compile`

```bash
vera compile <file.vera>
```

Parses, type-checks and compiles the program, and writes a `.wasm` binary file. It does not run the verifier: a program whose contract `vera verify` refutes still compiles, and the contract is checked at run time (Section 11.8). Run `vera verify` for the static result.

Flags:
- `--wat`: print WAT text to stdout instead of writing binary
- `--json`: JSON output with diagnostics and compilation summary
- `-o <path>`: specify output file path (default: same name with `.wasm` extension; a directory for `--target browser`)
- `--target <t>`: `wasm` (default), `browser` (a bundle of WASM, JavaScript runtime and HTML; Chapter 12, Section 12.9.5) or `wasi-p2` (a WASI Preview 2 component; Chapter 13)
- `--world <w>`: with `--target wasi-p2`: `cli` (default) or `server` (a `wasi:http` component)

### 11.9.2 `vera run`

```bash
vera run <file.vera>
```

Parses, type-checks and compiles the program, instantiates it with wasmtime, and calls the entry function. Like `vera compile`, it does not run the verifier.

Flags:
- `--fn <name>`: function to call (default: `main`, else the first exported function)
- `--target wasi-p2`: execute under the built-in WASI 0.2 host (Chapter 13)
- `--json`: JSON output with result, stdout capture, and diagnostics
- Arguments after `--` are passed to the function (typed: `Int`→integer, `Float64`→decimal, `Bool`→`true`/`false`, `String`→text, `Byte`→integer 0–255)

## 11.10 Closures and Anonymous Functions

Anonymous functions (`AnonFn`) compile to closure values: heap-allocated structs containing a function table index and captured variables.

![Closures at runtime: a heap struct with the function-table index at offset zero and the captures after it, invoked by apply_fn through the funcref table with call_indirect to the lifted module-level function, which loads its captures from the environment.](../assets/diagrams/closure-layout.svg)

### 11.10.1 Closure Representation

A closure is an `i32` heap pointer to a struct:

```text
offset 0:   func_table_idx (i32) — index into the WASM function table
offset 4+:  capture_0 (type varies, 8-byte aligned)
offset N:   capture_1 ...
```

This follows the same bump-allocation pattern as ADTs (Section 11.6). The single `i32` pointer representation means closures flow through let bindings, function parameters, match arms, and return values without breaking the one-value-per-expression invariant.

### 11.10.2 Function Tables

The WASM module includes a `funcref` table for indirect function calls:

```wat
(type $closure_sig_0 (func (param i32) (param i64) (result i64)))
(table N funcref)
(elem (i32.const 0) func $anon_0 $anon_1 ...)
```

Each closure signature (unique combination of parameter and return types) gets a `$closure_sig_N` type declaration. The table is sized to hold all lifted functions, and the element section maps table indices to function names. A module defines at most one table. In a `--target wasi-p2` component the table also holds the host operations, after the closures (Section 13.2).

### 11.10.3 Closure Lifting

Anonymous functions are compiled as module-level WASM functions (not nested). Each lifted function has:

- `$env` (i32) as the first parameter: the closure environment pointer
- The original function parameters after `$env`
- Load instructions at the function entry to extract captured values from the environment

```wat
(func $anon_0 (param $env i32) (param $p0 i64) (result i64)
    (local $l2 i64)
    local.get 0          ;; env pointer
    i64.load offset=8    ;; load captured value
    local.set 2          ;; store in capture local
    local.get 1          ;; function parameter
    local.get 2          ;; captured value
    i64.add
)
```

### 11.10.4 Free Variable Capture

The compiler walks the `AnonFn` body to find `SlotRef` nodes that reference outer-scope bindings. A `SlotRef(@T.n)` is a capture if its De Bruijn index `n` is greater than or equal to the number of parameters of that type within the anonymous function.

Captured values are evaluated at closure creation time and stored in the heap environment. Each capture occupies 4 bytes (i32) or 8 bytes (i64, f64), with appropriate alignment.

### 11.10.5 Closure Invocation (apply_fn)

The built-in `apply_fn(closure, args...)` invokes a closure via `call_indirect`:

```wat
local.get <closure>                    ;; save closure pointer
local.set <tmp>
local.get <tmp>                        ;; push env as first arg
[args...]                              ;; push remaining arguments
local.get <tmp>
i32.load offset=0                      ;; load func_table_idx
call_indirect (type $closure_sig_N)    ;; indirect call
```

`apply_fn` is a compiler built-in, not a user-defined function. The checker types it as a special form: the first argument must be function-typed, which a value whose type is a bare type variable is not (E202), the remaining arguments are checked against that function type's parameters (E201/E202), the result is the function type's return type, and the applied function's effect row is checked against the caller's declared effects (E122/E125). The code generator recognises it and emits the appropriate `call_indirect` sequence; redefining `apply_fn` is rejected like any built-in (E151).

## 11.11 Effect Handler Compilation

The `handle[Effect<T>]` expression compiles effect handlers to WASM. `State<T>` handlers save, set and restore the cell's global (Section 11.7.2), with WASM exception handling around the handled body (Section 11.11.1), and `Exn<E>` handlers use WASM exception handling (Section 11.11.4). A handler for any other effect is refused at check (`E340`).

### 11.11.1 State Handler Compilation

A `handle[State<T>](@T = init) { clauses } in { body }` expression compiles to:

1. **Save the enclosing cell**: compile the `init` expression, which belongs to the enclosing scope, then read the cell's global into a local, the enclosing handler's value. Where the cell holds a heap pointer, push the local onto the shadow stack (Chapter 12, Section 12.5.4)
2. **Initialise state**: set the global to the `init` value
3. **Compile body**: with `get`/`put` mapped to `global.get`/`global.set` of the cell, and each operation's clause inlined at its call (Section 11.11.2)
4. **Restore the enclosing cell**: set the global back to the saved local on each way out of the body. At the body's end, the handle expression evaluates to the body's final expression. An exception that leaves the body is caught by a `try_table` around it, whose one clause is `catch_all_ref`: the handler restores the cell and throws the same exception on with `throw_ref`

Nested handlers of one cell type therefore have separate cells, and the stack of them is the WebAssembly call stack: each handler's frame holds the one value it replaced. The handler alone restores its cell, so an `Exn<E>` handler that catches the exception further out does nothing for it, and neither does the host. The body is always wrapped, whether or not it can throw. A trap and `IO.exit` are not ways out of the body: they end the program, and the global keeps the innermost cell's value.

```wat
;; handle[State<Int>](@Int = 42) { ... } in { put(get(()) + 1); get(()) }
;; (the overflow check on + is omitted)
i64.const 42                ;; init expr
global.get $state_Int
local.set $saved            ;; the enclosing cell's value
global.set $state_Int       ;; this handler's cell
block $done (result i64)
  block $unwind (result exnref)
    try_table (result i64) (catch_all_ref $unwind)
      global.get $state_Int       ;; get(())
      i64.const 1
      i64.add
      global.set $state_Int       ;; put(get(()) + 1)
      global.get $state_Int       ;; get(()) — body result
    end
    local.get $saved              ;; the body ended: restore the enclosing cell
    global.set $state_Int
    br $done
  end
  local.get $saved                ;; an exception left the body: restore it too
  global.set $state_Int
  throw_ref                       ;; and throw the exception on
end
```

### 11.11.2 Handler Clause Compilation

Code generation compiles a `State<T>` handler's clauses by inlining each at every `get` or `put` the handled body performs. The operation acts on the cell first (`put(x)` stores `x`, `get` reads it), and the clause's state slot holds the cell's value as it was before that store. The clause body then runs with the operation's parameters bound before the state, and its one `resume(v)`, in tail position, gives the operation's result at that site. A clause's `with @T = expr` stores `expr` in the cell after the body, in place of the operation's own store. The value a `get` clause resumed with is the operation's result, so where the cell holds a heap pointer it is pushed onto the shadow stack before `expr` runs, as the operation's argument and the state slot's value are before the clause body runs (Chapter 12, Section 12.5.4). So in `handle[State<Int>](@Int = 2) { get(@Unit) -> { resume(@Int.0 * 3) }, put(@Int) -> { resume(()) } with @Int = @Int.1 + 100 } in { put(5); get(()) }` the `put` leaves 105 in the cell and the `get` returns 315. A `State` clause whose body does not end in exactly one `resume(...)` is refused at check (`E340`). An `Exn<E>` handler's clause is compiled as the body of its `catch` (Section 11.11.4).

### 11.11.3 Effect Discharge

A `handle[State<T>]` expression discharges the `State<T>` effect. This means a function can be declared `effects(pure)` and still use `get`/`put` operations within a handler body. The module declares the global of each cell its emitted code uses, whether a handler or a declared effect row names it.

### 11.11.4 Exn\<E\> Exception Handlers

`Exn<E>` handlers compile to WASM using the exception handling proposal (`try_table`/`catch`/`throw`). The compiler generates:

1. A `tag` declaration for each unique `Exn<E>` type parameter (e.g. `(tag $exn_Int (param i64))`)
2. `throw` instructions where `throw(value)` is called
3. `try_table`/`catch` blocks wrapping the handler body, with the caught value bound to a local for the handler clause

Cross-function throws work via WASM stack unwinding; no additional codegen is needed for functions that declare `effects(<Exn<E>>)` and call `throw`.

Custom effect handlers (general continuations) are not compilable, and the checker refuses a handler for any effect but `State<T>` and `Exn<E>` (`E340`).

## 11.12 Array Compilation

### 11.12.1 Array Representation

Array values, like strings, are `(ptr: i32, len: i32)` pairs. The pointer references a contiguous block of elements in linear memory. The length is the number of elements (not bytes). Empty arrays are represented as `(0, 0)` with no allocation.

Element sizes in linear memory:

| Element Type | Byte Size | Load Op | Store Op |
|-------------|-----------|---------|----------|
| `Byte` | 1 | `i32.load8_u` | `i32.store8` |
| `Bool` | 1 | `i32.load8_u` | `i32.store8` |
| `Int` / `Nat` | 8 | `i64.load` | `i64.store` |
| `Float64` | 8 | `f64.load` | `f64.store` |
| `String` / `Array<T>` | 8 | two `i32.load` | two `i32.store` |
| any other type | 4 | `i32.load` | `i32.store` |

A `String` or an array element is its `(ptr, len)` pair, and any other element (a data type, a tuple, a `Map`, a `Set`, a closure) is a pointer to its heap block. A `Future<T>` element is laid out as its `T`. `vera/heap_layout.py` holds these sizes (`element_bytes`), and the compiler and the verifier read them from there.

### 11.12.2 Array Literal Allocation

An array literal `[a, b, c]` compiles to:

1. Compute `total_bytes = n * element_size`
2. `call $alloc` to allocate contiguous memory
3. Store each element at `ptr + i * element_size`
4. Push `(ptr, n)` on the WASM stack

### 11.12.3 Array Indexing

Array indexing `arr[i]` compiles to a bounds-checked element load:

1. Evaluate the array expression to `(ptr, len)`
2. Evaluate the index expression to `i64`
3. Bounds check, in `i64`: `if (u64)idx >= (u64)len` then signal `index_out_of_bounds` through `vera.trap` (Section 11.8.5) and trap
4. Wrap the index to `i32` and compute the address: `ptr + idx * element_size`
5. Load the element with the type-appropriate instruction

The unsigned comparison `i64.ge_u` handles negative indices, which read as large unsigned values and always fail the bounds check.  It runs before the index is narrowed to the `i32` the address arithmetic uses, so an index of `2^32 + 1` is refused rather than wrapped to `1`.  The trap's message quotes the access and names its bound (the index must satisfy `0 <= i` and `i < array_length(a)`, written over the program's own index and array expressions), and the kind's Fix names the `requires` that discharges the site's `index_bounds` obligation.

### 11.12.4 Length

The built-in `array_length(array)` function extracts the length component from the `(ptr, len)` pair and extends it to `i64` (since `array_length` returns `Int`).

### 11.12.5 Array Let Bindings

A `let @Array<T> = expr` binding allocates two WASM locals (ptr and len) and stores both components. The slot environment maps the type name to the ptr local index; the len local is always at `ptr_index + 1`.

### 11.12.6 Scope

Array and String types are compilable both within function bodies (as let bindings, literals, indexing, and `length` calls) and as function parameters and return types. Each Array or String parameter expands to two WASM parameters `(i32, i32)` for the pointer and length, and Array/String return types use WASM multi-value return `(result i32 i32)`.

## 11.13 Quantifier Compilation

Bounded quantifiers (`forall` and `exists`) are compiled as runtime loops that iterate over a finite domain.

### 11.13.1 Loop Structure

`forall(@T, domain, predicate)` compiles to a counted loop over `[0, domain)`:

1. Evaluate `domain` to an `i64` value and save to a limit local
2. Initialise a counter local (`i64`) to 0 and a result local (`i32`) to 1 (true)
3. Emit a WASM `block`/`loop` pair:
   - If `counter >= limit` (`i64.ge_s`), break out of the loop
   - Evaluate the predicate body inline with the counter as the `@T` binding
   - If the predicate returns false, set result to 0 and break (short-circuit)
   - Increment the counter and branch back to loop start
4. Push the result local onto the stack

`exists` uses the same structure but initialises result to 0 (false) and short-circuits on the first true result (setting result to 1).

### 11.13.2 Predicate Inlining

The predicate is always a syntactic anonymous function (`fn(@T -> @Bool) effects(pure) { ... }`). Rather than lifting it as a closure and using `call_indirect`, the compiler inlines the predicate body directly into the loop. The predicate's parameter is pushed into the slot environment as a local bound to the loop counter. This avoids heap allocation and indirect call overhead.

### 11.13.3 Short-Circuit Evaluation

Both quantifiers short-circuit: `forall` exits on the first false result, `exists` exits on the first true result. This matches the logical semantics and avoids unnecessary iterations.

## 11.14 Assert and Assume Compilation

### 11.14.1 Assert

`assert(expr)` compiles to a conditional trap: evaluate the expression, and if it is false (`i32.eqz`), signal `assertion_failed` through `vera.trap` (Section 11.8.5) with the assertion's own text (`Assertion failed (line 7): assert(@Int.0 > 0)`), and execute `unreachable`. Assert produces no value on the stack (Unit).

### 11.14.2 Assume

`assume(expr)` is a no-op at runtime. The verifier uses assumptions as axioms during contract verification, but at runtime the assumption is not checked. The compiler emits no instructions for `assume`.

## 11.15 Refinement Type Alias Compilation

Refinement type aliases (e.g. `type PosInt = { @Int | @Int.0 > 0 }`) are compiled by resolving through the alias and refinement to the underlying base type. The predicate does not change the representation, but it does produce runtime code: where a value is narrowed into the refined type (a `let` binding, a parameter, a return), code generation lowers the predicate to a guard that traps when it is false. A predicate the backend cannot lower at a function boundary is refused (`E617`, `E618`); Section 11.17 lists the narrowings that take no guard.

When the compiler encounters a type alias in a function signature or slot reference, it resolves the alias chain: if the alias target is a `RefinementType`, the compiler recurses into its base type. This continues until a concrete primitive or ADT type is reached. For example:

- `PosInt` → `{ @Int | @Int.0 > 0 }` → `Int` → `i64`
- `Percentage` → `{ @Int | @Int.0 >= 0 && @Int.0 <= 100 }` → `Int` → `i64`
- `NonEmptyArray` → `{ @Array<Int> | array_length(...) > 0 }` → `Array<Int>` → `(i32, i32)` pair

This resolution applies uniformly to parameter types, return types, let bindings, and slot references within function bodies.

## 11.16 Cross-Module Compilation

When a program imports functions from other modules (see Chapter 8 for the module system), the compiler uses a **flattening** strategy: imported function bodies are compiled into the same WASM module as the importing program. This produces a single self-contained `.wasm` binary with no external dependencies beyond host imports (IO and the other host-backed effects).

The compilation process:

1. **Linking**: the resolver pass (`vera/binding.py`) binds every call, type name and constructor of every file to the declaration it denotes in that file's namespace (Chapter 8), and names each declaration by its **link name**, unique across the program: an entry-file or prelude declaration keeps its name; a module's function, data type or alias is `mod$<path>$<name>`; a `where` helper is `<parent's link name>$where$<name>`; a user constructor is `<its type's link name>$<Name>`. Every bound occurrence is rewritten to its target's link name, so `math::magnitude(x)` becomes the plain call `mod$math$magnitude(x)`. Each declaration's WASM function is `$:` followed by its link name, and no function the compiler generates for itself has a `:` in its name.
2. **Registration**: For each resolved module, register all function signatures, ADT layouts, and type aliases, under their link names.
3. **Compilation**: After compiling local functions, compile all imported function bodies (including private helpers) as internal (non-exported) WASM functions.

**Cross-module generics** ([#774](https://github.com/aallan/vera/issues/774)): an imported `public forall<…>` function is *not* compiled verbatim (a generic body has no single WASM representation). Instead the **importer monomorphizes it** at its own call sites (the instances are derived from the checker's instantiations as for its local generics, §11.4.1) and emits the concrete clones into its own flat module. A clone whose contract is not statically discharged at its instantiation carries the usual Tier-3 runtime guard, so it is sound at run. This holds for both the bare call form and the module-qualified form (`m::gid(...)`). When a local *non-generic* function shadows the imported generic's bare name (§8.5.2), the bare name keeps resolving to the local; only the module-qualified call reaches the module's generic (its clone is emitted under a distinct `mod$…` name). Code generation and the verifier read one instance set, derived once from the checker's instantiations, so a cross-module clone is never emitted un-verified, including one an imported module's own body instantiates, through a call qualified in that module's source. A clone is measured and compiled in the namespace that declared its generic (the prelude's for a prelude combinator, the defining module's for a module's generic), so the names its own source writes mean what they mean there; its type arguments come from the namespace that instantiated it, and are spelled there before they name the clone: an alias resolved to its target, a refinement reduced to its base, a data type by its name. The data types they name are members of the clone's namespace while it is measured, so a generic instantiated at a type its declaring namespace neither declares nor imports has the same representation as at the call.

Imported functions are **not** exported from the WASM module; only the importing program's `public` functions are exports, except one that leaves `State<T>` unhandled or takes a `Never` (Chapter 12, Section 12.3.3).

**Same-named declarations**: two declarations of one name in different namespaces have two link names, so they never contend for a symbol or a layout, whatever they are and whatever each namespace can name: two modules' functions are `mod$liba$pick` and `mod$libb$pick`, and two modules' `data Shape` are `mod$liba$Shape` and `mod$libb$Shape`, each with its own layout and its own constructors, with the entry file's `Shape` beside them a third. What the language refuses is refused at check, in the namespace that holds it: a name two imports supply (§8.5.2.2, E155/E156/E157), and a value of one declaration's type that reaches code expecting another's, an ordinary type mismatch whose message names both owners (§8.5.4). The prelude's names are reserved (§8.4.1, E151/E158), so no declaration shares one. A diagnostic, a runtime message and a trap frame show a declaration by the name it is declared under, and a type qualified by its module (`liba.Shape`) where two would read alike.

A constructor name a **local declaration** and an **imported** type both declare is not a collision (§8.5.2 makes the local declaration shadow the imported one), and each namespace resolves it against its own declarations first, then the types it imports, so the shadow does not change what that name means inside the module that exports it.

## 11.17 Limitations

The Tier-3 runtime guard for the `@Nat >= 0` narrowing invariant covers every concrete binding site, the function **return** position ([#758](https://github.com/aallan/vera/issues/758)), and generic function-formal calls, guarded from the argument's recorded target (§11.2.1).  Every `@Nat` PATTERN-BIND site is guarded in the sign direction, the handler-clause binder included ([#1445](https://github.com/aallan/vera/issues/1445)), where a refined binder also takes its §2.6.5 predicate ([#1448](https://github.com/aallan/vera/issues/1448)).  So are two construction positions: the constructor field, and the tuple component, whose built-in `Tuple` carrier has no per-field `@Nat` metadata and reads its target from the threaded table like every other component ([#1416](https://github.com/aallan/vera/issues/1416)).  The array element and the `Map` value are guarded as well ([#1440](https://github.com/aallan/vera/issues/1440)), so all four construction positions are guarded, with the §2.6.5 PREDICATE at each ([#1426](https://github.com/aallan/vera/issues/1426)) for the refinement bases the lowering can compare.  A clause binder is guarded exactly when it NARROWS what the operation delivers: `throw(@Nat)` on an `Exn<Int>` handler and `put(@Pos)` on a `State<Int>` one are guarded, and a binder at the payload's own type is not, because the value already satisfies it.  That question is one derivation over the conjoined refinement chains (a declared type narrows when it bottoms out in a different base, or adds a predicate the payload does not already have), and the obligation and the guard both read it, so neither can claim a check the other does not make.  A base that is itself a refinement, or one that erases at run time, takes no guard at any site.  At an internal bind that is disclosed `E506`; at a function BOUNDARY the compiler refuses it outright with `E618`, because there the verifier would otherwise promise a runtime check it cannot deliver (§11.2).  One ARGUMENT site stays unguarded and is disclosed rather than closed: `string_slice`, whose `@Nat` index arguments code generation does not guard because the builtin CLAMPS them to `[0, len]` (#475), so a negative becomes a valid `0` and no invalid `@Nat` propagates.  An index the verifier refutes, a negative literal among them, is `E503` as at every narrowing; one it can neither prove nor refute is disclosed `E504`, and the roster is `_NAT_ARG_UNGUARDED_BUILTINS`.  A user-declared effect operation's argument is never reached: a row naming the effect, and a call of the operation where no row names it, are refused at check (`E340`).  Every BUILT-IN effect operation's argument is guarded at its op-call site, from the declared formals the checker typed the call against: the `State` write boundaries ([#1203](https://github.com/aallan/vera/issues/1203)), the `Exn` `throw` payload, which takes the §2.6.5 refinement-predicate guard beside the sign guard ([#1268](https://github.com/aallan/vera/issues/1268)), and every other built-in operation ([#754](https://github.com/aallan/vera/issues/754)).  A tripped sign guard reports `kind="nat_guard"`, whose Fix paragraph names the `requires(... >= 0)` that would discharge it.
