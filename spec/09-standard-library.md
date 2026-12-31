# Chapter 9: Standard Library

## 9.1 Overview

Vera's standard library provides built-in types, effects, and functions that are available in every Vera program without explicit import. The library is small. It includes only the types and operations that are universally needed and cannot be expressed purely in user code.

The standard library comprises:

- **Built-in ADTs**: `Option<T>` and `Result<T, E>` for representing partiality and fallibility.
- **Built-in collections**: `Array<T>` for fixed-size homogeneous sequences, `Set<T>` for unique elements, and `Map<K, V>` for key-value mappings, each of the two enumerated in insertion order.
- **Built-in effects**: `IO` for output, `State<T>` for mutable state, `Http` for network I/O (`get` and `post`), `Async` for concurrency, `Inference` for LLM calls, `HttpServer` for verified HTTP handling, and `DB` for SQL database access (see §9.5 for each).
- **Built-in functions**: `array_length`, `array_append`, `array_range`, and `array_concat` for arrays, numeric operations (`abs`, `min`, `max`, `floor`, `ceil`, `round`, `sqrt`, `pow`), type conversions (`int_to_float`, `float_to_int`, `nat_to_int`, `int_to_nat`, `byte_to_int`, `int_to_byte`), Float64 predicates (`float_is_nan`, `float_is_infinite`, `nan`, `infinity`), string search (`string_contains`, `string_starts_with`, `string_ends_with`, `string_index_of`), string transformation (`string_strip`, `string_upper`, `string_lower`, `string_replace`, `string_split`, `string_join`, `string_char_code`, `string_from_char_code`), regular expressions (`regex_match`, `regex_find`, `regex_find_all`, `regex_replace`), plus functions for vector similarity, which are specified but not implemented (§9.6.19).
- **Decimal type**: `Decimal` for exact decimal arithmetic, a data type and functions written in the standard library's Vera source (see §9.7.2).
- **Json type**: `Json` ADT for structured data interchange: parse, query, and serialize JSON via the built-in functions §9.7.1 lists.
- **Markdown type**: `MdBlock` and `MdInline` ADTs for agent-oriented document structure: parse, render, and query Markdown with pure functions written in the standard library's Vera source (see §9.7.3).
- **Html type**: `HtmlNode` ADT for parsing and querying HTML documents: parse, serialize, query, and extract text via the built-in functions §9.7.4 lists.
- **Built-in abilities**: `Eq`, `Ord`, `Hash` and `Show`, the type constraints for generic programming. The `Ordering` ADT (`Less`, `Equal`, `Greater`) supports `Ord`'s `compare` operation.

All built-in types participate fully in the type system: they can appear in contracts, be verified by the SMT solver, and be used with refinement types and pattern matching. Built-in effects follow the same algebraic effect semantics as user-defined effects (see Chapter 7).

### 9.1.1 Naming Convention

Built-in function names follow a consistent `domain_verb` convention to make names predictable and reduce LLM hallucination errors:

| Pattern | When to use | Examples |
|---------|-------------|----------|
| `domain_verb` | Most functions; the domain prefix identifies the type or module | `string_length`, `array_append`, `regex_match`, `md_parse` |
| `source_to_target` | Type conversions; source and target types in the name | `int_to_float`, `float_to_int`, `nat_to_int`, `int_to_byte` |
| `domain_is_predicate` | Boolean predicates: domain prefix + `is_` + property | `float_is_nan`, `string_is_digit` |
| Prefix-less | Math universals only, names understood across all languages | `abs`, `min`, `max`, `floor`, `ceil`, `round`, `sqrt`, `pow` |
| `parse_type` | The parsers of rule 8: a `String` read as a value of the named type | `parse_int`, `parse_nat` |
| `async`, `await` | The two functions of the `Async` effect (rule 9) | `async`, `await` |

**Key rules:**

1. **String operations always use `string_` prefix**: `string_contains`, `string_starts_with`, `string_split`, `string_join`, `string_strip`, `string_upper`, `string_lower`, `string_capitalize`, `string_replace`, `string_index_of`, `string_char_code`, `string_from_char_code`, and the predicates `string_is_digit`, `string_is_alpha`, `string_is_alphanumeric`, `string_is_whitespace`, `string_is_upper`, `string_is_lower`.
2. **Predicates use `domain_is_`**: `float_is_nan`, `float_is_infinite`, `string_is_digit`.
3. **Type conversions use `source_to_target`**: `int_to_float` (not `to_float`), `float_to_int`, `int_to_nat`, `int_to_string` (not `to_string`). Each side of `_to_` is a domain of rule 6.
4. **Math functions and float constants need no domain prefix**: <!-- builtin-names:prefix-less -->`abs`, `min`, `max`, `floor`, `ceil`, `round`, `sqrt`, `pow`, `sign`, `clamp`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `log`, `log2`, `log10`, `pi`, `e`, `nan`, and `infinity`<!-- /builtin-names:prefix-less -->, because they are universally understood mathematical names.
5. **New functions MUST follow these patterns.** When adding a function, choose the pattern that matches its category. If uncertain, use `domain_verb`.
6. **The domains** a name begins with are <!-- builtin-names:domains -->`array`, `base64`, `bool`, `byte`, `bytes`, `decimal`, `float`, `html`, `int`, `json`, `map`, `md`, `nat`, `option`, `regex`, `result`, `set`, `string` and `url`<!-- /builtin-names:domains -->. `bytes` is an `Array<Byte>` and `float` a `Float64`.
7. **Names use American spelling** (`string_capitalize`, not `string_capitalise`), as Python and every mainstream standard library do, because a name exists to be predictable to a model.
8. **The parsers are `parse_type`**: <!-- builtin-names:parsers -->`parse_int`, `parse_nat`, `parse_float64` and `parse_bool`<!-- /builtin-names:parsers --> each read a `String` as a value of the type their name ends with, and return a `Result` of that type and a `String` naming the failure. They are the one family whose name starts with a verb, and there are these four.
9. **The `Async` effect's functions have no domain**: <!-- builtin-names:async -->`async` and `await`<!-- /builtin-names:async --> are the two functions of the `Async` effect, which has no operations (§9.5.4), so they are generic functions named for what they do to a `Future`.

### 9.1.2 Standard Prelude

Every Vera program implicitly has access to a **standard prelude** that provides commonly used ADTs and their associated operations without requiring explicit `data` declarations:

- **`Option<T>`**: `Some(T)`, `None` constructors.
- **`Result<T, E>`**: `Ok(T)`, `Err(E)` constructors.
- **`Ordering`**: `Less`, `Equal`, `Greater` constructors (for `Ord`'s `compare` operation).
- **`UrlParts`**: `UrlParts(String, String, String, String, String)` constructor (RFC 3986 decomposition).
- **`Json`**: `JNull`, `JBool(Bool)`, `JNumber(Float64)`, `JString(String)`, `JArray(Array<Json>)`, `JObject(Map<String, Json>)` constructors (Section 9.7.1).
- **`HtmlNode`**: `HtmlElement(String, Map<String, String>, Array<HtmlNode>)`, `HtmlText(String)`, `HtmlComment(String)`, `HtmlDocument(Option<String>, Array<HtmlNode>)` constructors (Section 9.7.4).
- **`Decimal`**: a data type whose constructor is the library's own (Section 8.4.1), so a program makes and reads one with the `decimal_*` functions (Section 9.7.2).
- **`Request`** and **`Response`**: `Request(String, String, Map<String, String>, String)` and `Response(Int, Map<String, String>, String)` constructors, the `HttpServer` handler types (Section 9.5.6).

In addition, Option/Result combinators (`option_unwrap_or`, `option_map`, `option_and_then`, `result_unwrap_or`, `result_map`) and array operations (`array_slice`, `array_map`, `array_filter`, `array_fold`) are automatically available.

The prelude's declarations are Vera source shipped with the compiler, one file per group in the package's `library/` directory (`core`, `option`, `result`, `array`, `string`, `unicode`, `io`, `random`, `math`, `json`, `html`, `markdown`, `decimal`, `regex`, `request`, `response`, `serve`), each in canonical form (Chapter 1, Section 1.8).  The `json`, `html`, `markdown` and `decimal` files are part of a program only when it, or a module it imports, names their types, constructors or functions.  The `request`, `response` and `serve` files are taken together: all three are part of a program when it, or a module it imports, names a type, constructor or function of any one of them, so the `response` and `serve` files are part of a program that names only `Request` (Section 9.5.6).  The `math`, `regex` and `unicode` files are part of a program only when it, or a module it imports, names their functions.  The rest are part of every program.

An operation of the `IO` or the `Random` effect may be defined in the library rather than by a host: the function `io_op` in `io.vera` is the definition of the operation `IO.op`, and the function `random_op` in `random.vera` that of `Random.random_op`.  Its declaration is where the operation's signature and its precondition are written; a qualified call `IO.op(...)` is a call of it, reached as a call of any library function is and owing its `requires` as one does (Chapter 6, Section 6.4.2); and it is not a built-in a program calls by its own name (a call `io_op(...)` is refused as a call of an unknown function, E200, a bare call `random_op(...)` as an operation with no handler, E217, and a declaration of that name as a redefinition, E151).  `IO.read_file`, `IO.write_file`, `IO.read_line` and `IO.read_char` are defined so (Section 9.5.1), and so are `Random.random_int`, `Random.random_float` and `Random.random_bool` (Chapter 12, Section 12.4.5).

A program's compiled module holds a library function only when the program **reaches** it: a function a declaration of the program or of a module it imports calls anywhere it is lowered (its body, a closure or a handler in it, a `where` helper, a contract, an `assert`, and a generic declaration's own body, which is compiled at its erased types whether or not an instance needs it), a function called in the declaration of a type such a declaration names (a refinement alias's predicate, at any depth of aliases and type arguments, or a constructor field's type), a function a reached library function calls, and a generic one at each instance a reached body needs (Chapter 11, Section 11.4.1).  An `assume` is not evaluated (Chapter 6, Section 6.2.6), so a call written only in one reaches nothing.  A library function nothing reaches is not compiled, so a program pays nothing for the parts of the library it does not use.  The set is computed once, with the program's generic instances, and the verifier, code generation, the runtime-check reconciliation and `vera test` read that one set.

Each library function is declared `private` in its file: a program calls one from any file without an import, as it calls a built-in, but no `import` names one, and a module that holds one does not export it (Chapter 11, Section 11.4.4).

A library function may declare `where` helpers (Chapter 5, Sections 5.6.2 and 5.8).  A helper is local to the function that declares it, and it is checked and compiled with that function.  It is verified with the library's bodies, against its own contracts, as the next paragraph says.  A program's module holds a helper exactly when it holds the helper's function.  A helper's name is not reserved: a program may declare a function or a helper of the same name, and a call of it by name from a program is refused as a call of an unknown function (E200).  A check that fails in a helper's body is reported as a check in its function's body is: at the program's call that reached the library, naming the library function.  `json_parse` and `json_stringify` are written so (Section 9.7.1).

A top-level library function whose name begins with `vera_` is in the library's reserved namespace (§8.4.1): it is the library's own, shared by its built-ins where a `where` helper would serve one function only, and it is not a built-in. It is reached, compiled for each generic instance a reached body needs, and verified with the library's bodies against its own contract, as any library function is, and a library body calling one reads it through its signature, so its `requires` is an obligation at each library call. A program can neither declare such a name nor call it (**E154**, whether or not the library declares it); `vera builtins` does not list one. A check that fails in its body is placed as one in any library body is, at the program's call that reached the library. A contract check names the function whose contract failed by its signature and the clause, as every contract check does (Chapter 11, Section 11.8.5). Any other check says `(in the library)` where a check in a built-in's body names the built-in, and names no function: its message is interned once, in the one compiled function every built-in that reaches it shares, so it cannot name the built-in the program called. `vera_json_cell` in `json.vera`, the three-element cell of the work stack `json_parse` and `json_stringify` each keep on the heap, is one.  `vera_request` and `vera_response` in `serve.vera` are two that a host calls and no library function does, so a module holds them for its handler (Section 9.5.6).

The library's bodies are verified once, against their own contracts, as a program of their own; a program's verification covers the program's own declarations and reads a library function only through its signature, whose `requires` is an obligation at each call the program writes (Chapter 6, Section 6.4.2).  A failure inside a library function is never reported at a line of the library's source: it is reported at the program's call that reached the library, naming the check that failed and the library function it failed in, or, in a function in the library's reserved namespace, what the paragraph above says (Section 0.5.1).

The prelude is a module whose names are **reserved** (§8.4.1): a `data` declaration, a `type` alias or a type parameter named after one of its data types is refused at check (**E158**), and a function or a `where` helper named after one of its functions (**E151**, or **E154** for a name beginning with `vera_`), in the entry file and in every module, so each prelude name means the prelude's declaration everywhere. A program that wants a variant of its own declares it under a name of its own (`data Maybe<T> { Nothing, Just(T) }`). Constructor names are not reserved.

## 9.2 Primitive Types

The primitive types (`Int`, `Nat`, `Bool`, `Byte`, `Float64`, `String`, `Unit`, `Never`) are documented in Chapter 2, Section 2.2. They are built into the language core rather than the standard library.

## 9.3 Built-in ADTs

### 9.3.1 Option\<T\>

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data Option<T> {
  Some(T),
  None
}
```

`Option<T>` represents a value that may or may not be present. It is the standard way to express partiality in Vera. Functions that might not produce a result return `Option<T>` rather than using null pointers or sentinel values.

Constructors:
- `Some(@T)`: wraps a present value.
- `None`: represents absence.

Pattern matching on `Option<T>` is exhaustive: both `Some` and `None` must be handled.

```vera
private fn safe_head(@Array<Int> -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  if array_length(@Array<Int>.0) > 0 then {
    Some(@Array<Int>.0[0])
  } else {
    None
  }
}
```

### 9.3.2 Result\<T, E\>

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data Result<T, E> {
  Ok(T),
  Err(E)
}
```

`Result<T, E>` represents a computation that may succeed with a value of type `T` or fail with an error of type `E`. It is the standard way to express fallible operations without using exceptions.

Constructors:
- `Ok(@T)`: wraps a successful result.
- `Err(@E)`: wraps an error value.

Pattern matching on `Result<T, E>` is exhaustive: both `Ok` and `Err` must be handled.

```vera
private fn checked_nat(@Int -> @Result<Nat, String>)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Int.0 >= 0 then {
    Ok(@Int.0)
  } else {
    Err("negative")
  }
}
```

### 9.3.3 UrlParts

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158 E188" reason="the prelude's own UrlParts declaration, a reserved name, shown without visibility (#1469)" -->
```vera
data UrlParts {
  UrlParts(String, String, String, String, String)
}
```

`UrlParts` is a built-in ADT representing the five components of a URL per RFC 3986: scheme, authority, path, query, and fragment. It is provided by the standard prelude (see §9.1.2) and available in every program without an explicit `data` declaration.

Constructors:
- `UrlParts(@String, @String, @String, @String, @String)`: scheme, authority, path, query, fragment.

See §9.6.18 for the `url_parse` and `url_join` function specifications.

### 9.3.4 Future\<T\>

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158 E188" reason="prelude-injected Future<T> declaration shown without visibility" -->
```vera
data Future<T> { Future(T) }
```

`Future<T>` represents the result of an asynchronous computation. An eagerly-evaluated future is WASM-transparent. It has the same runtime representation as `T`, with no overhead. A concurrently-evaluated future is an opaque pending handle with the same WASM value type (see §9.5.4).

Constructors:
- `Future(@T)`: wraps a value.

See §9.5.4 for the `async` and `await` function specifications.

### 9.3.5 MdInline

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data MdInline {
  MdText(String),
  MdCode(String),
  MdEmph(Array<MdInline>),
  MdStrong(Array<MdInline>),
  MdLink(Array<MdInline>, String),
  MdImage(String, String)
}
```

`MdInline` represents inline-level Markdown content. It is one of two mutually defined ADTs (with `MdBlock`) that make illegal states unrepresentable. A heading cannot contain another heading at the type level.

Constructors:
- `MdText(@String)`: plain text run.
- `MdCode(@String)`: inline code span.
- `MdEmph(@Array<MdInline>)`: emphasis (italic).
- `MdStrong(@Array<MdInline>)`: strong emphasis (bold).
- `MdLink(@Array<MdInline>, @String)`: hyperlink, with display text and URL.
- `MdImage(@String, @String)`: image, with alt text and source URL.

See §9.7.3 for the Markdown function specifications.

### 9.3.6 MdBlock

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data MdBlock {
  MdParagraph(Array<MdInline>),
  MdHeading(Nat, Array<MdInline>),
  MdCodeBlock(String, String),
  MdBlockQuote(Array<MdBlock>),
  MdList(Bool, Array<Array<MdBlock>>),
  MdThematicBreak,
  MdTable(Array<Array<Array<MdInline>>>),
  MdDocument(Array<MdBlock>)
}
```

`MdBlock` represents block-level Markdown elements.

Constructors:
- `MdParagraph(@Array<MdInline>)`: paragraph.
- `MdHeading(@Nat, @Array<MdInline>)`: heading, with level (1--6) and content.
- `MdCodeBlock(@String, @String)`: fenced code block, with language and code body.
- `MdBlockQuote(@Array<MdBlock>)`: block quote.
- `MdList(@Bool, @Array<Array<MdBlock>>)`: list, ordered or unordered, with items.
- `MdThematicBreak`: horizontal rule (nullary).
- `MdTable(@Array<Array<Array<MdInline>>>)`: table, with rows of cells of inlines.
- `MdDocument(@Array<MdBlock>)`: top-level document.

See §9.7.3 for the Markdown function specifications.

### 9.3.7 Option and Result Combinators

The standard prelude (§9.1.2) provides combinator functions that eliminate common match boilerplate for `Option<T>` and `Result<T, E>`. These are injected automatically; their names are reserved (§9.1.2), so no declaration shadows them.

**Option combinators:**

<!-- render_lists:begin signatures-option -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `option_unwrap_or` | `forall<T> Option<T>, T -> T` | Extract `Some` value or return default |
| `option_map` | `forall<A, B> Option<A>, fn(A -> B) -> Option<B>` | Transform the value inside `Some` |
| `option_and_then` | `forall<A, B> Option<A>, fn(A -> Option<B>) -> Option<B>` | Chain fallible operations |
<!-- render_lists:end signatures-option -->

**Result combinators:**

<!-- render_lists:begin signatures-result -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `result_unwrap_or` | `forall<T, E> Result<T, E>, T -> T` | Extract `Ok` value or return default |
| `result_map` | `forall<A, B, E> Result<A, E>, fn(A -> B) -> Result<B, E>` | Transform the `Ok` value |
<!-- render_lists:end signatures-result -->

Combinators follow the `domain_verb` naming convention (see §9.1.1). They are injected as private generic functions before compilation and undergo normal monomorphization.

## 9.4 Built-in Collections

### 9.4.1 Array\<T\>

`Array<T>` is a fixed-size, homogeneous, immutable ordered collection. Arrays are created with array literal syntax and accessed by integer index.

**Syntax:**

<!-- vera:template name="int-value" sample="0"
public fn example(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="1" -->
```vera
let @Array<Int> = [1, 2, 3];
@Array<Int>.0[0]
```

**Properties:**
- Fixed size: the length is determined at creation and cannot change.
- Immutable: elements cannot be modified after creation.
- Zero-indexed: the first element is at index 0.
- Bounds-checked: indexing with an out-of-range index causes an `index_out_of_bounds` runtime trap (Section 11.12.3).

**Element types:** Arrays can contain any type for which a WASM representation exists, including primitives (`Int`, `Nat`, `Bool`, `Byte`, `Float64`), ADT types (`Option<Int>`, `Result<Nat, String>`), `String`, and nested arrays (`Array<Array<Int>>`).

**Length:** The `array_length` built-in function returns the number of elements (see Section 9.6.1).

For the compilation model of arrays, see Chapter 11, Section 11.12.

### 9.4.2 Set\<T\>

`Set<T>` is a collection of unique elements. Its element type is one of the types a map's key is, and any other is a checker error (**E135**), by the rule and in the places Section 9.4.3 gives. Its operations use the `Eq` and `Hash` abilities on `T` (Section 9.8), which every one of those types satisfies.

Set is an opaque built-in type, the persistent hash trie Section 9.4.3 describes for a map, whose entries hold elements alone; WASM code holds a set as one `i32` pointer. All operations are pure. `set_add` and `set_remove` return new sets and leave the one they were given unchanged, sharing every block the update does not change. Elements compare and are stored as a map's keys are, and `set_to_array` returns them in insertion order: an element added again keeps its first position and its first value (a `Float64` `-0.0` added first is read back as `-0.0` after `0.0` is added), and a removed element loses its position. Where the element type is a refinement over a scalar base (`Int`, `Nat`, `Float64`, `Bool`, `Byte`), `set_add` checks the element it adds against it, and a violating element traps with `Refinement violation in set element insert`; a refinement over any other base (a `String`), and one a generic alias writes over its own type parameter (`type Wrapped<T> = { @T | … }` at `Wrapped<Int>`), whose binder the check cannot name, is not checked there and is disclosed `E506` (Sections 2.6.5 and 6.4.3).

**Operations:**

<!-- render_lists:begin signatures-set -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `set_new()` | `forall<T> () -> Set<T>` | Create an empty set |
| `set_add(s, t)` | `forall<T> Set<T>, T -> Set<T>` | Return a new set with the element added |
| `set_contains(s, t)` | `forall<T> Set<T>, T -> Bool` | Test whether an element is present |
| `set_remove(s, t)` | `forall<T> Set<T>, T -> Set<T>` | Return a new set without the element |
| `set_size(s)` | `forall<T> Set<T> -> Int` | Number of elements |
| `set_to_array(s)` | `forall<T> Set<T> -> Array<T>` | All elements as an array |
<!-- render_lists:end signatures-set -->

```vera
private fn set_demo(-> @Int)
  requires(true)
  ensures(@Int.result == 2)
  effects(pure)
{
  set_size(set_add(set_add(set_new(), "hello"), "world"))
}
```

`Set` and `Map` (Section 9.4.3) together provide the standard collection types needed for structured data handling.

### 9.4.3 Map\<K, V\>

`Map<K, V>` is a key-value mapping. The key type `K` is one of these primitive types, or a refinement or an alias of one:

<!-- render_lists:begin key-types -->
- `Int`, `Nat`, `Bool`, `Float64`, `String` or `Byte`.
<!-- render_lists:end key-types -->

Any other key type is a checker error (**E135**): a data type, `Decimal`, a collection, a tuple, a function type, a `Future`, `Unit` and `Never` are none of these. The rule holds wherever a key type is chosen: where a type is written, an alias's body, an alias's type argument and a data type's field included; where the checker infers it (`map_insert(map_new(), Some(1), 1)`); and where a type argument chooses it, a data type's at the type that holds the `Map`, and a generic function's at the call that chooses it, through any chain of calls. It is narrower than the `Eq` and `Hash` abilities (Section 9.8), which some data types satisfy: a collection compares a key by its value or a `String`'s content and runs no derived comparison. To key a map by a data type, key it by a `String` or a number that identifies the value, a field for example. The value's `show` text identifies it where every part of it is an `Int`, a `Nat`, a `Bool`, a `Byte` or `Unit`, and not in general: `show` writes a `String` inside a value unquoted (Section 9.8.2), so `Pair("a, b", "c")` and `Pair("a", "b, c")` have one text, and the equal `Decimal` values `1` and `1.00` have two.

Values must be primitives (`Int`, `Nat`, `Bool`, `Byte`, `Float64`, `String`), ADT heap-pointer types (`Option<T>`, `Result<T, E>`), or other `Map` values. `Array<T>` values are not supported as Map values: a `Map` with an `Array` value is a checker error (**E135**, Section 2.2).

Map is an opaque built-in type: a persistent hash trie in the module's own heap, a 32-way branch for each five bits of a key's hash with the entries below them, and its operations are functions the module carries, generated for each key and value representation the program uses. No host implements one. WASM code holds a map as one `i32` pointer. All operations are pure. `map_insert` and `map_remove` return new maps and leave the one they were given unchanged, sharing every block the update does not change: an update copies the branches on its key's path, at most thirteen, so its time and space grow with the trie's depth, not with the map's size. Where the key or value type is a refinement over a scalar base (`Int`, `Nat`, `Float64`, `Bool`, `Byte`), `map_insert` checks the key and the value it inserts against it, and a violating one traps with `Refinement violation in map key insert` or `Refinement violation in map value insert`; a refinement over any other base (a `String`, an `Option`), and a key's refinement a generic alias writes over its own type parameter (`type Wrapped<T> = { @T | … }` at `Wrapped<Int>`), whose binder the check cannot name, is not checked there and is disclosed `E506` (Sections 2.6.5 and 6.4.3).

Keys compare by SameValueZero. A `Float64` key is compared and hashed in a canonical form, `-0.0` as `0.0` and every NaN as one NaN, so `-0.0` and `0.0` are one key and a NaN key can be found again; it is compared, not stored, in that form: the key is stored as given, so `map_keys` returns the value inserted, and a key inserted again keeps the value of its first insertion, as it keeps its position, while a key removed and inserted again holds the value given then. A store never changes the value it is handed, so a key read back still satisfies the refinement it was stored at ([#1898](https://github.com/aallan/vera/issues/1898)). A `String` key compares by content; any other key by its value. A `String` key's hash is keyed (below); any other key's is the `Hash` ability's value for its type (Section 9.8.1), a `Float64` key's for its canonical form, its bits mixed before the trie reads them. No comparison the trie makes requires `Ord`.

A `String` key hashes by SipHash-1-3 over its UTF-8 bytes under a 128-bit key drawn for each instantiation of the module: two 64-bit words, through the runtime's `random_bits` import (Section 12.4.7), on the module's first `String` hash. The words come from `os.urandom` under `vera run` and `vera serve` (which instantiates the module for each request), from `crypto.getRandomValues` in the browser, and from `wasi:random` in a WASI component (Section 13.4). The key enters SipHash's state, so keys that share a hash under one instantiation's key do not share one under another's, and nothing a program does reads the key. Every other key's hash passes through MurmurHash3's 64-bit finalizer, a bijection, so no two keys of another type ever share one. Keys that share a hash meet in one collision node below the trie's last branch, which an operation searches and copies whole, so an insert into it costs O(n) in the n keys it holds: measured natively with every `String` key forced onto one hash, 4,000 inserts take 1.3 s, against 8 ms with the keyed hash ([#1736](https://github.com/aallan/vera/issues/1736)). No output depends on the key: the enumerations read insertion order, and the `Hash` ability's `hash` (Section 9.8.1) is unkeyed.

`map_keys` and `map_values` return a map's keys and values in insertion order, the two in step: a key inserted again keeps its first position and takes its new value, and a removed key loses its position, so inserting it again puts it last. A `JObject`'s members are serialized in this order (Section 9.7.1).

**Operations:**

<!-- render_lists:begin signatures-map -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `map_new()` | `forall<K, V> () -> Map<K, V>` | Create an empty map |
| `map_insert(m, k, v)` | `forall<K, V> Map<K, V>, K, V -> Map<K, V>` | Return a new map with the entry added |
| `map_get(m, k)` | `forall<K, V> Map<K, V>, K -> Option<V>` | Look up a key; `Some(v)` if present, `None` if absent |
| `map_contains(m, k)` | `forall<K, V> Map<K, V>, K -> Bool` | Test whether a key is present |
| `map_remove(m, k)` | `forall<K, V> Map<K, V>, K -> Map<K, V>` | Return a new map without the key |
| `map_size(m)` | `forall<K, V> Map<K, V> -> Int` | Number of entries |
| `map_keys(m)` | `forall<K, V> Map<K, V> -> Array<K>` | All keys as an array |
| `map_values(m)` | `forall<K, V> Map<K, V> -> Array<V>` | All values as an array |
<!-- render_lists:end signatures-map -->

A generic function over a `Map<K, V>` needs no `where` clause for `K`: the type each call gives `K` is held to the key types above at that call.

**Example:**

```vera
private fn map_demo(-> @Int)
  requires(true)
  ensures(@Int.result == 42)
  effects(pure)
{
  option_unwrap_or(map_get(map_insert(map_new(), "answer", 42), "answer"), 0)
}
```

The `Json` ADT (Section 9.7.1) uses `Map`: `JObject` wraps a `Map<String, Json>`.

## 9.5 Built-in Effects

### 9.5.1 IO

The `IO` effect provides input/output operations. Functions that perform IO must declare `effects(<IO>)`.

The `IO` effect has no type parameters. All IO operations are invoked as qualified calls (`IO.print(...)`, `IO.read_line(())`, etc.).

**Operations:**

<!-- render_lists:begin signatures-io -->
| Operation | Signature | Description |
|-----------|-----------|-------------|
| `print` | `String -> Unit` | Write a UTF-8 string to stdout |
| `read_line` | `Unit -> Result<String, String>` | Read one line from stdin, without the `\n` that ends it; returns `Ok(line)`, `Err("EOF")` at end of input, or `Err(message)` for a line that is not UTF-8 |
| `read_char` | `Unit -> Result<String, String>` | Read one character from stdin; returns `Ok(character)`, `Err("EOF")` at end of input, or `Err(message)` for bytes that are not one UTF-8 character |
| `read_file` | `String -> Result<String, String>` | Read file contents; returns `Ok(contents)` or `Err(message)` |
| `write_file` | `String, String -> Result<Unit, String>` | Write string to file; returns `Ok(())` or `Err(message)` |
| `read_stdin_byte` | `Unit -> Result<Byte, String>` | Read the next byte of stdin as it is; returns `Ok(byte)`, `Err("EOF")` at end of input, or `Err(message)` |
| `read_key_byte` | `Unit -> Result<Byte, String>` | Read the next byte of stdin as a key, in cbreak mode on a Unix terminal; returns `Ok(byte)`, `Err("EOF")` at end of input, or `Err(message)` |
| `read_bytes` | `String -> Result<Array<Byte>, String>` | Read a file's bytes as they are, with no decoding or newline translation; returns `Ok(bytes)` or `Err(message)` |
| `write_bytes` | `String, Array<Byte> -> Result<Unit, String>` | Write bytes to a file as they are; returns `Ok(())` or `Err(message)` |
| `args` | `Unit -> Array<String>` | Command-line arguments |
| `exit` | `Int -> Never` | Terminate with a status from 0 to 255 (never returns); `requires(0 <= @Int.0 && @Int.0 <= 255)` (Chapter 12, Section 12.4.1.6) |
| `get_env` | `String -> Option<String>` | Look up environment variable; returns `Some(value)` or `None` |
| `sleep` | `Nat -> Unit` | Pause execution for N milliseconds |
| `time` | `Unit -> Nat` | Current Unix time in milliseconds |
| `stderr` | `String -> Unit` | Write a UTF-8 string to stderr |
<!-- render_lists:end signatures-io -->

The `IO` effect is registered as a built-in: the operations above are in scope for any function whose effect row names `IO`, and no declaration brings them there. An `effect IO { ... }` block in a program is a compile error (`E152`), by the same one-canonical-form rule that forbids redefining a built-in function (`E151`, Section 9.6). The rule is name-keyed and unconditional: a block whose operation signatures agree with the built-in is rejected too, because it is a second textual spelling of the same program (Chapter 0, Section 0.2, design goal 3). It also cannot be honoured. Code generation lowers a qualified `IO.op(...)` call by its qualifier and operation name alone, to the fixed host import they select or, for an operation the standard library defines (Section 9.1.2), to a call of the library function that defines it, and never reads a program's declaration, so a block whose signatures diverge from the built-in would compile to structurally invalid WebAssembly.

The same rule holds for every built-in effect, marker effects included. Chapter 7, Section 7.7 states it once for the whole registered set rather than naming them here, so the rule cannot fall out of step with the registry as effects are added.

```vera
private fn hello(-> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print("hello, world")
}
```

File operations return `Result` types for error handling:

<!-- vera:no-run category="fixture" reason="reads data.txt, which the block does not create" -->
```vera
public fn main(-> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match IO.read_file("data.txt") {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.print(@String.0)
  };
  ()
}
```

`print` and `stderr` write the bytes their string holds, all of them and nothing else, to standard output and to standard error. A `String` is well-formed UTF-8, so those bytes are its UTF-8 encoding, a U+FEFF or a zero byte included. A host moves them to the stream unchanged, on any platform or target: it neither decodes nor encodes them, and it translates no line ending, so `IO.print("a\n")` writes the two bytes `61 0A` on Windows as on Linux. The one exception is a Python stream that takes text only (Chapter 12, Section 12.6.4). Neither operation adds a line terminator.

`read_bytes` and `write_bytes` move a file's bytes as they are: no byte is decoded, replaced or translated, a line ending included, on any platform. `read_bytes` is `Err` only for a file that cannot be opened or read, and an empty file is `Ok` of the empty array. They are the only file operations a host performs.

`read_file` and `write_file` are defined in the standard library over them (Section 9.1.2), so what `String` a file's bytes make, and what bytes a `String` makes, is decided in the compiled module and not by a host:

- `IO.read_file(p)` is `bytes_to_string(b)` where `IO.read_bytes(p)` is `Ok(b)`, and the same `Err` where `IO.read_bytes(p)` is `Err`. A file whose bytes are well-formed UTF-8 is `Ok` of the string those bytes are; any other is `Err("invalid UTF-8 at byte N")`, the `Err` `bytes_to_string` gives for the same bytes (Section 9.6.11), the same sentence on every host. `read_bytes` is the operation for a file that is not text.
- `IO.write_file(p, s)` is `IO.write_bytes(p, string_to_bytes(s))`: it writes the bytes the string holds.

So neither translates a line ending, on any platform or target: `read_file` gives a `\r\n` or a lone `\r` in the file as it is, and `write_file` writes each `\n`, `\r\n` and `\r` in the string as it is, with no `\r` added on Windows. A byte-order mark is kept: it is the UTF-8 encoding of U+FEFF, so a file that begins with one reads as a string that begins with U+FEFF, and writing that string writes the mark.

`read_stdin_byte` and `read_key_byte` each read the next byte of standard input and no more: `Ok` of the byte, `Err("EOF")` at end of input, or, when the stream fails, an `Err` whose sentence is `stdin: ` followed by the host's own words (`Err("stdin: [Errno 5] Input/output error")`, say). The module puts the `stdin: ` there, whichever host failed, so a failure is never `Err("EOF")`, even when the host's own words are `EOF`. A zero byte is a byte, not the end of input. They are the only standard-input operations a host performs, and they read the same stream, so a program may interleave them. They differ only on a terminal (Chapter 12, Section 12.4.1): `read_stdin_byte` reads the terminal as it is, a cooked line on a Unix terminal, where Ctrl-D at the start of a line is the end of input; `read_key_byte` reads a key, in cbreak mode on a Unix terminal (no Enter, no echo, Ctrl-C still a signal), where Ctrl-D is the end of input. On a pipe or a file both read the next byte.

`read_line` and `read_char` are defined in the standard library over them (Section 9.1.2), so where a line ends, where a character ends, and whether the bytes are text are decided in the compiled module and not by a host:

- `IO.read_line(())` reads bytes with `read_stdin_byte` up to and including the next `\n` (`0x0A`), which it removes. Every other byte is content, a `\r` before the `\n` included, and bytes the input ends after with no `\n` are a line too. The line is `bytes_to_string` of its bytes: `Ok` of the string, or `Err("invalid UTF-8 at byte N")` with `N` counted from the start of the line (Section 9.6.11). At end of input, with no byte read, it is `Err("EOF")`, which a program can tell from an empty line: the input `a\n\n` reads as `Ok("a")`, `Ok("")`, then `Err("EOF")`.
- `IO.read_char(())` reads one byte with `read_key_byte`, the character's lead byte, which decides its length: a byte below `0x80` is a character of one byte, `C2` to `DF` leads one of two bytes, `E0` to `EF` one of three and `F0` to `F4` one of four, and any other byte leads none and is read alone. It then reads the character's other bytes, and stops early after a byte that is not a continuation byte (`80` to `BF`) or at end of input. The bytes it read are consumed whatever they are, and the result is `bytes_to_string` of them: `Ok` of one character, or `Err("invalid UTF-8 at byte 0")`. End of input before the lead byte is `Err("EOF")`; end of input inside a character is the validator's `Err` for the bytes read, and the next read is `Err("EOF")`.

Each reads only the bytes of its own line or character, so what it leaves is the next read's, or, on the native host, a child process's that shares the stream. Each read loop is bounded by the heap's size, since no line is longer than the heap, so neither needs `Diverge`.

For the runtime implementation of IO operations, see Chapter 12, Section 12.4.1.

### 9.5.2 State\<T\>

The `State<T>` effect provides mutable state operations. Functions that read or write state must declare the specific state type in their effect row: `effects(<State<Int>>)`. Like `IO`, `State<T>` is built-in: no `effect State<T> { ... }` declaration is needed (and one is `E152`).

<!-- render_lists:begin signatures-state -->
| Operation | Signature | Description |
|-----------|-----------|-------------|
| `get` | `Unit -> T` | Reads the current state value; the `Unit` argument is written out, as `get(())` |
| `put` | `T -> Unit` | Writes a new state value |
<!-- render_lists:end signatures-state -->

Multiple independent state types can be used in the same function by declaring them in the effect row. State operations (`get`, `put`) are called without qualification; the type checker resolves which state cell is targeted from the types:

```vera
private fn increment(-> @Unit)
  requires(true)
  ensures(new(State<Int>) == old(State<Int>) + 1)
  effects(<State<Int>>)
{
  let @Int = get(());
  put(@Int.0 + 1);
  ()
}
```

A handler gives the cell its initial value and manages it. No cell has a default value, so a `handle[State<T>]` without one is refused (`E343`), and a function that leaves `State<T>` unhandled is not run from outside the program (Chapter 7, Section 7.5.1):

```vera
private fn run_increment(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    let @Int = get(());
    put(@Int.0 + 1);
    get(())
  }
}
```

For the runtime implementation of `State<T>`, see Chapter 12, Section 12.4.2.

### 9.5.3 Http

> **Status: Implemented.** `Http.get` and `Http.post` are fully compilable and execute via host imports (Python `urllib` / a synchronous `XMLHttpRequest` in the browser). Returns `Result<String, String>`: `Ok` with the response body, `Err` with the error message. The conformance test `ch09_http` and the example `http.vera` exercise it.

Network I/O is modelled as a built-in algebraic effect with two operations: `get` and `post`. Functions performing network access declare `effects(<Http>)`. The effect is built-in: no `effect Http { ... }` declaration is needed (and one is `E152`).

**Operations:**

<!-- render_lists:begin signatures-http -->
| Operation | Signature | Description |
|-----------|-----------|-------------|
| `get` | `String -> Result<String, String>` | Performs an HTTP GET request; `Ok(body)` on success, `Err(message)` on failure |
| `post` | `String, String -> Result<String, String>` | Performs an HTTP POST request with the given body (sent as `application/json`); `Ok(body)` on success, `Err(message)` on failure |
<!-- render_lists:end signatures-http -->

This fits naturally with Vera's algebraic effect system and makes network I/O explicit. A `handle[Http]` is a checker error (`E340`), so the effect is declared and propagated but not mocked.

**Composition with JSON:**

`Http.get` returns a string. To get typed data, compose with `json_parse`:

<!-- vera:no-run category="network" reason="calls Http, so a run would reach the network" -->
```vera
public fn fetch_json(@String -> @Result<Json, String>)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<Http>)
{
  let @Result<String, String> = Http.get(@String.0);
  match @Result<String, String>.0 {
    Ok(@String) -> json_parse(@String.0),
    Err(@String) -> Err(@String.0)
  }
}
```

This follows the same pattern as Markdown: `json_parse(Http.get(url))`, not a dedicated `get_json` operation. One way to do things (§0.2.3).

**Implementation notes:**

- The Python runtime uses `urllib.request.urlopen` (stdlib, no external dependencies).
- The browser runtime uses a synchronous `XMLHttpRequest`. Node.js has no `XMLHttpRequest`, so there both operations return `Err`.
- `Http.post` sends the body with `Content-Type: application/json`.
- Responses are returned as the full response body string. Status codes are not exposed; non-2xx responses produce `Err`.
- HTTPS is supported. Certificate verification follows the platform default.

**Known limitations:**

- No custom headers.
- No HTTP status code access.
- No request timeout control.
- Browser runtime uses deprecated synchronous XMLHttpRequest.
- No PUT, PATCH, DELETE methods.

**Async composition:**

Http composes with the `<Async>` effect for concurrent requests:

```vera
private fn fetch_both(@String, @String -> @Tuple<Result<String, String>, Result<String, String>>)
  requires(true)
  ensures(true)
  effects(<Http, Async>)
{
  let @Future<Result<String, String>> = async(Http.get(@String.0));
  let @Future<Result<String, String>> = async(Http.get(@String.1));
  let @Result<String, String> = await(@Future<Result<String, String>>.1);
  let @Result<String, String> = await(@Future<Result<String, String>>.0);
  Tuple(@Result<String, String>.1, @Result<String, String>.0)
}
```

> **Note:** The reference implementation executes this shape concurrently: `async(Http.get(url))` submits the request to a host worker thread at the `async(...)` point, and `await` blocks for the response. See §9.5.4 for exactly which shapes are concurrent.

### 9.5.4 Async

The `<Async>` effect enables asynchronous computation via `async(expr)` and `await(future)` operations with a `Future<T>` type (see §9.3.4 for the ADT definition).

**Built-in functions:**

<!-- vera:skip-parse category="FRAGMENT" reason="async/await signatures (no body)" -->
```vera
fn async<T>(@T.0 -> @Future<T>) effects(<Async>)
fn await<T>(@Future<T>.0 -> @T) effects(<Async>)
```

**Example:**

```vera
private fn compute(@Nat, @Nat -> @Int)
  requires(true)
  ensures(true)
  effects(<Async>)
{
  let @Future<Int> = async(@Nat.1 * 2);
  let @Future<Int> = async(@Nat.0 * 3);
  await(@Future<Int>.0) + await(@Future<Int>.1)
}
```

![The async model: an implementation may evaluate async(e) concurrently when e's effect row is commutative; the reference implementation does so for async(Http.get(…)) and async(Http.post(…)), issuing the request on a host worker thread at the async point while await blocks for the response. Every other shape evaluates eagerly, with a W002 warning where the row leaves {Http, Async}; Future of T is WASM-transparent either way.](../assets/diagrams/async-model.svg)

Key design points:
- `async(expr)` evaluates `expr` and wraps the result in `Future<T>`.
- `await(@Future<T>.n)` unwraps the future, yielding the result of type `T`.
- The `<Async>` effect must be declared, making concurrency explicit and trackable.
- `Async` is a marker effect with no operations: `async` and `await` are built-in generic functions that require `effects(<Async>)`.
- `Future<T>` is WASM-transparent: an eagerly-evaluated future has the same runtime representation as `T`, with no overhead.  (A concurrently-evaluated future is an opaque pending handle with the same WASM value type; `await` resolves it.)
- **Concurrency (#841):** an implementation MAY evaluate `async(e)` concurrently when `e`'s effect row is commutative; value semantics are unchanged, and all other effects retain program order.  The reference implementation evaluates `async(Http.get(...))` and `async(Http.post(...))` (with call-free argument expressions) concurrently: the request is issued on a host worker thread at the `async(...)` point (so request *issuance* keeps program order), and `await` blocks for the response.  Every other shape evaluates eagerly (sequential execution); the checker warns (`W002`) when the argument's effect row is not within the commutative whitelist (`{Http, Async}`), documenting exactly where eager evaluation is semantically forced rather than merely unoptimized.
- The concurrent lowering keys the `await` handle-check on the type `Future<Result<String, String>>`, covering slots, parameters, direct compositions, and calls (bare, imported, or module-qualified) whose declared return is that type, with type aliases resolved transitively, here as everywhere else ([#1109](https://github.com/aallan/vera/issues/1109)).  An **indirectly-called closure** (`await(apply_fn(closure, …))`) returning this future type is classified by the closure's *declared* return type, so the await lowers correctly ([#843](https://github.com/aallan/vera/issues/843)). The declared type comes from an inline closure literal, or from a fn-typed slot resolved through its `FnType` alias, following the alias chain **transitively** to the terminal `FnType` (`type Fetcher = Inner;` where `Inner` aliases the fn type, [#867](https://github.com/aallan/vera/issues/867)) and substituting each generic alias's type params (so `Producer<Future<Result<String, String>>>` classifies).  A closure whose declared return type is not statically resolvable falls back to the identity lowering, with a loud backstop: a closure *argument produced by a nested call* (`apply_fn(make_fn(), …)`) is rejected by the `apply_fn` translation with `[E616]` (the function is skipped), so no fused wrapper is silently read as the ADT.
- The browser runtime evaluates all futures eagerly, which is spec-conformant under the MAY above: only the evaluation strategy differs, the underlying value is preserved whenever the two hosts' results are comparable, and any difference that remains comes from the `Http` outcome underneath rather than from `async` itself (documented in §12).
- True multi-await suspension and custom scheduling strategies (thread pool, event loop) via `handle[Async]` handlers are not supported.
- This avoids coloured-function problems because algebraic effects already separate the description of an operation from its execution.

### 9.5.5 Inference

The `Inference` effect models LLM calls as algebraic effects, making them explicit in the type system and contract-verifiable. Functions that call language models must declare `effects(<Inference>)`; pure functions cannot secretly call models.

<!-- render_lists:begin signatures-inference -->
| Operation | Signature | Description |
|-----------|-----------|-------------|
| `Inference.complete` | `String -> Result<String, String>` | Send a prompt to the configured LLM provider; returns `Ok(completion)` or `Err(message)` |
<!-- render_lists:end signatures-inference -->

`Inference` is a built-in effect: no `effect Inference { ... }` declaration is needed in source files (and one is `E152`).

```vera
private fn classify(@String -> @Result<String, String>)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<Inference>)
{
  let @String = string_concat("Classify as Spam or Ham: ", @String.0);
  Inference.complete(@String.0)
}
```

**Effect composition:** `effects(<Inference, IO>)` for LLM + console output; `effects(<Http, Inference>)` for fetching + LLM.

**Runtime:** In the reference implementation, `Inference` is host-backed. The runtime dispatches to the provider specified by environment variable:

| Variable | Purpose |
|----------|---------|
| `VERA_ANTHROPIC_API_KEY` | Anthropic API key (Claude models) |
| `VERA_OPENAI_API_KEY` | OpenAI API key (GPT models) |
| `VERA_MOONSHOT_API_KEY` | Kimi (Moonshot) API key; developer portal at [platform.kimi.ai](https://platform.kimi.ai) |
| `VERA_MISTRAL_API_KEY` | Mistral AI API key |
| `VERA_XAI_API_KEY` | xAI (Grok) API key |
| `VERA_DEEPSEEK_API_KEY` | DeepSeek API key |
| `VERA_INFERENCE_PROVIDER` | Force a provider (`anthropic`, `openai`, `moonshot`, `mistral`, `xai`, `deepseek`).  When unset, the provider is the **first** of those whose key is set to a non-empty value, in that order, so several keys at once resolve to the earliest rather than to the one most recently exported.  Every provider-backed `Err` names the **selected** provider and model associated with the request, including the failures raised before any response arrives (such as a DNS or timeout failure, where no provider answered at all), so a run can always be attributed (the browser `Err` below reaches no provider to name) |
| `VERA_INFERENCE_MODEL` | Override the model.  Each provider's default is its flagship general-chat model: `claude-opus-5`, `gpt-5.6-sol`, `kimi-k3`, `mistral-large-latest`, `grok-4.6`, `deepseek-v4-pro`.  A cheaper tier is reached by setting this variable |

**Browser:** the browser runtime binds `Inference.complete` but never calls a provider. Every invocation returns an explanatory `Err`, so a program compiled with `<Inference>` still loads and runs in the browser and handles the refusal through the same `Result` it already matches on. Embedding API keys in client-side JavaScript would expose them in page source and network traffic; route inference through a server-side proxy called with the `Http` effect.

**Error text from the provider.** When a provider rejects a request, its own message is surfaced in the `Err` rather than only the HTTP status line. That text, and every other provider-supplied fragment an `Err` quotes (including a response body that is not JSON, a `stop_reason` or `finish_reason`, a refusal, and the key and type names a shape report lists), is bounded and **redacted**. The configured API key and any credential-shaped token (`sk-`, `sk_`, `key-`, `key_`, `token-`, `token_`, `xai-` or `xai_` followed by eight or more of `[A-Za-z0-9_-]`) are replaced with `[redacted]`. The configured key is matched literally and unconditionally: there is no minimum length, so a very short key also redacts incidental occurrences of its characters. There is no length floor because one would stop redacting short real tokens, which gateways and proxies do issue, and redaction never trades coverage for tidiness. The prefix pattern cannot cover every provider either: a key with no recognisable prefix, such as Mistral's bare alphanumeric form, is matched only by the configured-key rule, which is why the two rules exist together. Providers quote the key they rejected (`Incorrect API key provided: sk-…`), and an `Err` is an ordinary Vera value that a program may print, log, or send onward. Redaction comes before every cut, and a cut leaves no part of a secret: an error body is read only up to 64 KiB, and where the read stops, the configured key's leading characters, in any of their forms and even inside the next character's form, or the start of a credential-shaped token at the end of what was read is redacted too, since the rest of it is past the cut. Every rule finds its spans in the text as it was read, and the spans are replaced once, so no rule reads another rule's replacement. An exception the transport raises is quoted the same way, redacted and bounded. The configured key is matched character by character, each character in any form a quoting layer between the provider and the message may give it, chosen for each occurrence on its own: the character itself, a backslash before it where JSON or Python's `repr` writes one, JSON's `\uXXXX` and `repr`'s `\xXX` forms, and HTML's entities (an error body, an exception's text, a proxy's error page). A transformation of the whole key, such as percent-encoding or base64, is not a quoting, and is not matched. A configured key holding a character an HTTP header cannot carry (a line end, another control character, or one outside ASCII) is refused before any request is built, with an `Err` that names the variable holding it and quotes nothing of the key. Every redaction, before each cut and as the `Err` leaves, removes every key the host holds (each provider's key variable that is set, as written and lower-cased), not only the selected provider's: a cut never leaves the start of another held key, and a key in any other input a message names, such as the model name (`VERA_INFERENCE_MODEL`) or the provider name (`VERA_INFERENCE_PROVIDER`), is replaced too.

**Accepted response shapes.** On the Anthropic branch the completion is every `content` block whose `type` is `"text"`, joined in order. On the OpenAI-compatible branch it is `message.content` when that is a string; when it is a list, the parts are taken by discriminator in PREFERENCE order: every `"text"` part joined in order if any yields text, and otherwise every `"output_text"` part. The two are never merged, and parts under the discriminator not selected are neither joined nor validated: a gateway mirroring one reply under both spellings must not have it returned twice. A block or part **of the selected type** that carries no `text` field, or whose `text` is not a string, is an error rather than a value to coerce. Blocks and parts of any other type (`thinking`, `tool_use`, `reasoning`) are skipped, not errors. If that leaves NO block or part of the selected type at all (a `content` of only `thinking` blocks, a parts list with neither `text` nor `output_text`, an empty list), the response is an `Err` naming the block or part types that were present and, when the provider sent one, its `stop_reason` or `finish_reason`. That is distinct from a selected block that IS present but empty, which is `Ok("")` unless the turn was refused or truncated. `message.refusal` is surfaced when the model declined, including when the content beside it is empty, where returning the empty completion would discard the reason. An empty or whitespace-only completion is an error whenever the provider itself explained it: on the Anthropic branch when `stop_reason` is `refusal` or `max_tokens`, and on the OpenAI-compatible branch when `message.refusal` is present or `finish_reason` is `length`. The reason is matched case-insensitively, so a gateway normalising it to `MAX_TOKENS` is treated the same as `max_tokens`, while the diagnostic keeps the token exactly as received (`stop_reason=refusal`, `finish_reason=length`), so a caller can tell a declined request from a truncated one and can see what the provider actually sent. Under any other reason, or none at all, an empty completion remains `Ok("")`: a model may legitimately answer with nothing. A NON-empty reply is returned unchanged whatever the reason, truncated output still being the model's answer.

**Limitations:**
- `complete` only: `embed` (returning `Array<Float64>`) is not supported
- No streaming: full response only
- No system prompt: a single `complete(user_prompt)` call; structured prompting via `string_concat`
- User-defined `handle[Inference]` handlers (for mocking, local models, replay) are rejected at check (`E340`)

### 9.5.6 HttpServer

The `HttpServer` effect (a marker with no operations, §7.7.5) enables **verified HTTP request handling** (#305).  A server program defines a total, contract-checked handler:

<!-- vera:no-run category="non-scalar-entry" reason="its exported functions take Request parameters" -->
```vera
public fn handle(@Request -> @Response)
  requires(true)
  ensures(true)
  effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) ->
      Response(200, map_new(), @String.0)
  }
}
```

**Built-in types** (prelude ADTs, injected when referenced; their names are reserved):

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158 E158 E188 E188" reason="the prelude's own Request/Response declarations, reserved names, shown without visibility (#305, #1469)" -->
```vera
data Request { Request(String, String, Map<String, String>, String) }
data Response { Response(Int, Map<String, String>, String) }
```

`Request` fields are method, path, headers, body; `Response` fields are status, headers, body.

**Handler validation.**  Both serving surfaces, `vera serve` and
`--target wasi-p2 --world server`, refuse a program whose `handle` is
not a handler, and they ask the same question of it, about the
**declared Vera types**: exactly one parameter, that parameter the
prelude's `Request`, and the return the prelude's `Response`.  The
lowered ABI cannot answer it (`Bool`, every heap ADT and every boxed
value share the `i32` shape), and neither can the presence of the
`Request` / `Response` layouts, which the prelude injects whenever the
*program* mentions those types, so any other function can supply them
while `handle` has some unrelated signature.  No program can declare
a `Request` or `Response` of its own: the prelude's names are reserved
(§8.4.1), so `vera check` refuses such a declaration (E158) before either
surface validates the handler, and a `Request` the handler names is the
prelude's.  This matters because the host marshals raw bytes through those
layouts (it passes the pointer `vera_request` returns to `handle`, and
the pointer `handle` returns to `vera_response`), and a wrong type there is not a
type error but a read at an address that was never a `Response`.

**Execution model.**  `vera serve prog.vera [--port N]` hosts the accept loop: each incoming request is made a `Request` value, the handler is called on a **fresh module instance** (per-request isolation: `State<T>` mutations cannot leak between requests), and the returned `Response` becomes the HTTP response.  Because the loop lives in the host, handlers are ordinary total functions with no `Diverge`, and every contract on the handler (or its helpers) is an ordinary Tier-1/Tier-3 obligation.  A runtime contract violation (or any trap) inside a handler answers **500** with the trap diagnostic in a JSON body; the connection is always answered.

**Requests and responses.**  A request reaches the handler as it was sent, or it is refused and the handler is not called; a response is written as the handler returned it, or the answer is a 500.

The rules for what a `Request` holds and for which `Response` can be written are two functions of the library, in `serve.vera`, in its reserved namespace (§9.1.2).  A module whose public `handle` takes a `Request` and returns a `Response` holds both and exports them, and each host makes the same three calls:

1. `vera_request` takes the bytes the host read: the method, the path, the header names and values, and the body.  It returns the `Request`, or the reason for a **400**.  It states what bytes a method, a target, a name and a value can hold, the UTF-8 rule, the lower case of a name and the joining of repeated names.  A host passes the names and values in pairs, which is its `requires`: a name without its value is a trap.
2. `handle` takes that `Request`.
3. `vera_response` takes the `Response` and whether the request was a `HEAD`.  It returns the headers to write, or the reason for a **500**.  It states the rules for responses below.

A host states none of these again.  Reading the request off the wire is the host's: its lines, its framing and the limit on its body.  The names and numbers these rules read are ASCII, as HTTP's are, so they use no Unicode table.

- **Text.**  The path, each header value and the body are the bytes sent, read as UTF-8.  Bytes that are not UTF-8 are refused with **400**, since a `String` cannot hold them (§2.2).
- **Headers.**  A name is a token (RFC 9110 §5.1) and arrives in lower case, and the whitespace round a value is not part of it (RFC 9112 §5.1).  The values of a repeated name are joined in the order received (RFC 9110 §5.2), at the name's first position, by `", "`, or by `"; "` for `Cookie`, as RFC 9113 §8.2.3 joins cookie fields.  `vera serve` answers **400** to a line that is not a name, a colon and a value, which whitespace before the colon also makes it (RFC 9112 §5.1), a line that starts with whitespace, folded values included (RFC 9112 §5.2), a control character other than a tab in a value (RFC 9110 §5.5), a header section that ends before its empty line (RFC 9112 §8), a second `Host`, and an HTTP/1.1 request with none (RFC 9112 §3.2).
- **Bodies.**  A body has a `Content-Length` or is `chunked`, which `vera serve` decodes, dropping the trailer section (RFC 9112 §7.1).  It answers **413** to a body over 64 MiB (67,108,864 bytes), **501** to another coding under `chunked` (RFC 9112 §6.1), and **400** to a `Content-Length` that is not one decimal number (RFC 9112 §6.3), a `Transfer-Encoding` beside a `Content-Length` or in HTTP/1.0 (RFC 9112 §6.1), and a body that is malformed or ends early.
- **Responses.**  Header values and the body are written as UTF-8.  A response that cannot be written as returned is a **500**, as a trap is, with `trap_kind` `"bad_response"`:
  - a status that is not 200 to 599 (RFC 9110 §15), since a 1xx is not a final answer;
  - a header name that is not a token, a control character other than a tab in a header value, or a `Transfer-Encoding`, since a value built from what a client sent could otherwise end the header and write the rest of the response;
  - a body with a 204, a 205 or a 304, which have none (RFC 9110 §6.4.1, §15.3.6);
  - a `Content-Length` of the handler's own that is not the body's length, or any with a 204, or two whose names differ in case (RFC 9110 §8.6).  Any other header whose name is there twice, in two cases, is written twice.

  The answer to a `HEAD` has the headers alone, with the `Content-Length` of the body the handler returned (RFC 9110 §9.3.2).  Where that body is empty, the handler may give a `HEAD` response the `Content-Length` a `GET` would have, and so it may a 304.

Section 13.7 states where a WASI component's host answers otherwise.

![The vera serve request lifecycle: the host owns the accept loop, marshals each request into a Request value, calls the contract-checked handler on a fresh module instance, and turns the returned Response into the HTTP response; traps answer 500 with the diagnostic.](../assets/diagrams/httpserver-lifecycle.svg)

- Routing is ordinary pattern matching on the request fields.
- `State<T>` is per request: a `handle` that uses a cell handles it in its own body (`handle[State<Int>](@Int = 0) { ... }`). `vera serve` refuses one whose row names `State<T>`, whose cell nothing has given a value (`E914`).
- Request handling is sequential.
- Native-only: the serve driver is part of the reference (wasmtime) runtime; the browser runtime does not serve HTTP (documented divergence, §12).

### 9.5.7 DB

The `DB` effect (a built-in, §7.7.7) executes SQL through the host (#229). `execute` runs writes and returns the affected-row count; `query` runs reads and returns a grid of cells:

<!-- vera:run fn="seed_and_count" stdout="1" -->
```vera
public fn seed_and_count(-> @Int)
  requires(true)
  ensures(true)
  effects(<DB>)
{
  match DB.execute("CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT, nickname TEXT)", []) {
    Err(@String) -> -1,
    Ok(@Int) -> match DB.execute("INSERT INTO users (name, nickname) VALUES (?, ?)", [Some("Ada"), None]) {
      Err(@String) -> -1,
      Ok(@Int) -> match DB.query("SELECT name, nickname FROM users", []) {
        Err(@String) -> -1,
        Ok(@Array<Array<Option<String>>>) -> array_length(@Array<Array<Option<String>>>.0)
      }
    }
  }
}
```

**Row and parameter marshalling.**  A query result is an `Array<Array<Option<String>>>`: the outer array is the rows, each row is an array of cells, and each cell is an `Option<String>`.  A cell that is SQL `NULL` marshals to `None`; a present value marshals to `Some(text)`.  `NULL` and the empty string `""` therefore stay distinct. The effect never collapses one into the other (DESIGN principle 2, no implicit behaviour).  A `NOT NULL` column is read with `option_unwrap_or(cell, "")`, or matched explicitly when the caller must handle absence.

Parameters travel the same shape one level down: the `Array<Option<String>>` second argument binds positionally to the `?` placeholders: `Some(v)` for a value, `None` for `NULL`.  All values cross the host boundary as UTF-8 strings; a non-text SQLite column is rendered to its text form on the way out.

**SQL literal provenance (injection prevention).**  The SQL argument of `query` / `execute` must be *literal-provenance*: a string literal, a `string_concat` of literals, or a `let` chain of those.  A SQL string that embeds a runtime value (a function result, a parameter, or a `\(expr)` interpolation of one) is the SQL injection vector, so Vera rejects it at **compile time** (`E207`); an interpolation, concatenation, or `let`-bound slot whose embedded expressions are themselves literals stays literal-provenance and is accepted.  Runtime data reaches the query only through the `?` placeholders and the params array.  The guarantee is a deterministic type error, not an SMT obligation. It needs no solver and holds even inside handled code where solver-based claims cannot reach.  When both the SQL and the params array are statically sized, a placeholder/parameter count mismatch is also a compile-time error (`E208`); a dynamically-sized params array defers that arity check to the driver at run time.  Only anonymous `?` placeholders are supported: because parameters bind positionally through the `Array<Option<String>>` argument, a numbered (`?NNN`) or named (`:name` / `@name` / `$name`) placeholder has no well-defined binding and is a compile-time error (`E209`).  The gate keys on the call reaching the host database (the `DB.query` / `DB.execute` spelling codegen routes to the host) rather than on the identity of the resolved operation, so no runtime SQL slips through an unusual declaration; an imported library body carrying a non-literal query is rejected on the compile path as well. A program cannot redeclare `effect DB` at all (`E152`, Section 9.5.1), so that route is closed twice over.

- **Failure is a value.**  Both operations return `Result<_, String>`; a driver error is the `Err(msg)` arm, never a trap, so a database call is checked like any other `Result`.
- **Connection.**  `VERA_DB_URL` selects the database: `sqlite::memory:` by default, or `sqlite:///path/to/file.db` for a file.  One connection is used per program run.
- **Portability.**  Native only: the browser runtime returns `Err` for every `DB` operation (documented divergence, §12), and `vera compile --target wasi-p2` rejects a program that uses `<DB>`.

## 9.6 Built-in Functions

Built-in functions are always in scope as the single canonical definition of each operation. A user or module function whose name matches a built-in is a compile error (**E151**): there is one canonical form, so a second definition is redundant, and for the verifier-modelled built-ins it is silently unsound. The verifier would reason with the built-in's idealized model while code generation runs the user's body, letting a postcondition be *proved* against the built-in yet *violated at runtime*. Call the built-in directly (no import is needed) or choose a distinct name for different behaviour. The Option/Result/Json/Html combinators listed in the standard prelude (Section 9.1.2) are ordinary Vera functions the prelude injects, and their names are reserved: a function or a `where` helper named after one is refused with **E151** too.

### 9.6.1 array\_length

<!-- vera:skip-parse category="FRAGMENT" reason="array_length signature (no body)" -->
```vera
public forall<T> fn array_length(@Array<T> -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
```

Returns the number of elements in an array. The result is always non-negative. `array_length` is generic over the element type.

The result is also below the length no array of its element type reaches. An array that is not empty lies in one block the allocator handed out, of at least its length times the bytes one element takes (Chapter 11, Section 11.12.1), and the allocator refuses a request at its limit or above (Chapter 12, Section 12.5.2), so that product is below the limit. An empty array has length 0, and may have no block at all. The verifier assumes both facts of every array (Chapter 6, Section 6.8), with the element size its model of the array fixes, which is not always the size an element takes. It is the element's own size for an element of type `Int`, `Nat`, `Float64`, `Bool` or `String`, and a pair's for an array of arrays whose elements it models as arrays (the result of an `array_map` to arrays, say). Every other array is bounded with one byte an element, the smallest size any element takes, so its bound is the weakest one: an array of `Byte`, of a data type (a tuple, an `Option` and every other built-in data type among them), of a `Future` of any payload, of a `Map` or a `Set`, of a type variable or of a function, and an array of arrays passed as a parameter. So `array_range(0, array_length(@Array<Int>.0))` meets `array_range`'s precondition (Section 9.6.3) while `array_range(0, array_length(@Array<Int>.0) + 1)` does not, and neither the length of an `Array<Byte>` nor that of an `Array<Future<Int>>`, whose elements take eight bytes each, bounds an `Array<Int>` range.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="3" -->
```vera
let @Array<Int> = [10, 20, 30];
array_length(@Array<Int>.0)
```

This expression evaluates to `3`.

For the compilation of `array_length`, see Chapter 11, Section 11.12.

### 9.6.2 array\_append

<!-- vera:skip-parse category="FRAGMENT" reason="array_append signature (no body)" -->
```vera
public forall<T> fn array_append(@Array<T>, @T -> @Array<T>)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns a new array with the element appended at the end. The returned array has length `array_length(input) + 1`, with the new element at the last index. The original array is unchanged (arrays are immutable values). `array_append` is generic over the element type.

**Cost.** Appending to the newest version of an array (the one the last append returned, while nothing has appended to that version since) extends it in place when its block has room, and otherwise copies it into a block with room for as many elements again when that block fits below the heap's ceiling (Section 12.5.2 states the condition), so building an array of `n` elements by repeated `array_append` copies `O(n)` bytes in all while the grown blocks fit. Where a grown block does not fit, the copy has room for the new element alone, and each such append copies the whole array. Appending to any other version copies it, and leaves every version unchanged (Section 12.5.2).

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="4" -->
```vera
let @Array<Int> = array_append([10, 20, 30], 40);
array_length(@Array<Int>.0)
```

This expression evaluates to `4`.

### 9.6.3 array\_range

<!-- vera:skip-parse category="FRAGMENT" reason="array_range signature with its declared precondition (no body)" -->
```vera
public fn array_range(@Int, @Int -> @Array<Int>)
  requires(@Int.0 <= @Int.1 || @Int.1 < 0 && @Int.0 < @Int.1 + 268435456 || @Int.1 >= 0 && @Int.0 - @Int.1 < 268435456)
  ensures(true)
  effects(pure)
```

Produces an array of integers over the half-open interval `[start, end)`. The first argument is the start (inclusive) and the second is the end (exclusive). If `start >= end`, the result is an empty array. The elements are consecutive integers from `start` to `end - 1`.

The result holds `end - start` elements of 8 bytes each, and a heap allocation of 2^31 bytes or more is one no heap can hold (Chapter 12, Section 12.5.2), so the call requires `end - start < 2^28` (268435456), which every empty range meets. The declared `requires` states it by the sign of `start` so that no subtraction in it can overflow an `Int`: an empty range, or a negative `start` with `end < start + 2^28`, or a non-negative `start` with `end - start < 2^28`. The precondition is obligated at each call as a user function's is (§6.4.2, §6.4.3): `vera verify` proves it at the call, reports `E501` where a counterexample exists (`array_range(0, 4294967297)`, or a parameter count nothing bounds, which needs a `requires` that bounds it), and reports `E532`, a warning, where it cannot decide it. The clause is compiled into every call as it is written (§6.4.2), and a call that reaches run time outside it stops with a contract violation naming the built-in and the precondition (Section 11.8.5); no count is reduced modulo 2^32. A range inside the precondition that the heap still cannot hold traps as `heap_exhausted`.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_range calls with their results in comments" -->
```vera
array_range(0, 5)       -- [0, 1, 2, 3, 4]
array_range(3, 7)       -- [3, 4, 5, 6]
array_range(5, 5)       -- [] (empty, start == end)
array_range(10, 3)      -- [] (empty, start > end)
```

### 9.6.4 array\_concat

<!-- vera:skip-parse category="FRAGMENT" reason="array_concat signature (no body)" -->
```vera
public forall<T> fn array_concat(@Array<T>, @Array<T> -> @Array<T>)
  requires(true)
  ensures(true)
  effects(pure)
```

Merges two arrays into a single array. The elements of the first array appear before the elements of the second. The result has length `array_length(first) + array_length(second)`. Both input arrays are unchanged (arrays are immutable values). `array_concat` is generic over the element type.

**Cost.** `array_concat(a, b)` extends `a` as `array_append` does (Section 9.6.2), so a loop that concatenates onto the newest version of an accumulator copies each element `O(1)` times on average while the grown blocks fit below the heap's ceiling (Section 12.5.2).

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_concat calls with their results in comments" -->
```vera
array_concat([1, 2, 3], [4, 5])       -- [1, 2, 3, 4, 5]
array_concat([], [1, 2])               -- [1, 2]
array_concat([1, 2], [])               -- [1, 2]
array_concat([], [])                   -- [] (empty)
```

### 9.6.5 array\_slice

<!-- vera:skip-parse category="FRAGMENT" reason="array_slice signature (no body)" -->
```vera
public forall<T> fn array_slice(@Array<T>, @Int, @Int -> @Array<T>)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns a new array containing elements from index `start` (inclusive) to `end` (exclusive). Indices are clamped to `[0, array_length(input)]`, so out-of-range values produce shorter slices rather than traps. If `start >= end` after clamping, returns an empty array. The original array is unchanged.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_slice calls with their results in comments" -->
```vera
array_slice([10, 20, 30, 40, 50], 1, 4)  -- [20, 30, 40]
array_slice([10, 20, 30], 0, 2)          -- [10, 20]
array_slice([10, 20, 30], 5, 10)         -- [] (clamped, empty)
array_slice([10, 20, 30], 2, 1)          -- [] (start >= end)
```

### 9.6.6 array\_map

<!-- vera:skip-parse category="FRAGMENT" reason="array_map signature (no body)" -->
```vera
public forall<A, B> fn array_map(@Array<A>, fn(A -> B) effects(pure) -> @Array<B>)
  requires(true)
  ensures(true)
  effects(pure)
```

Applies a function to each element of the array and returns a new array of the results. The result has the same length as the input. The element type may change (e.g. mapping `Int` to `String`).

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_map calls with their results in comments" -->
```vera
array_map([1, 2, 3], fn(@Int -> @Int) effects(pure) { @Int.0 * 10 })
-- [10, 20, 30]
```

### 9.6.7 array\_filter

<!-- vera:skip-parse category="FRAGMENT" reason="array_filter signature (no body)" -->
```vera
public forall<T> fn array_filter(@Array<T>, fn(T -> Bool) effects(pure) -> @Array<T>)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns a new array containing only the elements for which the predicate returns `true`. The result length is between 0 and the input length. Element order is preserved.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_filter calls with their results in comments" -->
```vera
array_filter([1, 2, 3, 4, 5, 6], fn(@Int -> @Bool) effects(pure) { @Int.0 > 3 })
-- [4, 5, 6]
```

### 9.6.8 array\_fold

<!-- vera:skip-parse category="FRAGMENT" reason="array_fold signature (no body)" -->
```vera
public forall<T, U> fn array_fold(@Array<T>, @U, fn(U, T -> U) effects(pure) -> @U)
  requires(true)
  ensures(true)
  effects(pure)
```

Reduces an array to a single value by applying a function to an accumulator and each element, left to right. The second argument is the initial accumulator value. The accumulator type may differ from the element type.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_fold calls with their results in comments" -->
```vera
array_fold([1, 2, 3, 4], 0, fn(@Int, @Int -> @Int) effects(pure) { @Int.1 + @Int.0 })
-- 10 (0 + 1 + 2 + 3 + 4)
```

### 9.6.9 Numeric Operations

Vera provides eight built-in numeric functions for common mathematical operations. The integer functions (`abs`, `min`, `max`) operate on `Int` values and are pure. They perform no effects and are fully verifiable by the SMT solver (Tier 1). The floating-point functions (`floor`, `ceil`, `round`, `sqrt`, `pow`) use IEEE 754 semantics via WebAssembly's native instructions.

#### abs

<!-- vera:skip-parse category="FRAGMENT" reason="abs signature (no body)" -->
```vera
public fn abs(@Int -> @Nat)
  requires(true)
  ensures(@Nat.result >= 0)
  effects(pure)
```

Returns the absolute value of an integer. The result type is `Nat` because absolute values are always non-negative. Both `Nat` and `Int` are `i64` at the WASM level, so this involves no runtime conversion.  One argument has an absolute value no `Nat` holds: `-9223372036854775808`, whose absolute value is `2^63` (§2.2).  The call traps there as an `overflow`, and carries the overflow obligation of §6.4.3 at the call site, proved where a precondition or path condition excludes that argument, a runtime check otherwise.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="42" -->
```vera
abs(-42)
```

This expression evaluates to `42`.

#### min

<!-- vera:skip-parse category="FRAGMENT" reason="min signature (no body)" -->
```vera
public fn min(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result <= @Int.0 && @Int.result <= @Int.1)
  effects(pure)
```

Returns the smaller of two integers.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="3" -->
```vera
min(3, 7)
```

This expression evaluates to `3`.

#### max

<!-- vera:skip-parse category="FRAGMENT" reason="max signature (no body)" -->
```vera
public fn max(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result >= @Int.0 && @Int.result >= @Int.1)
  effects(pure)
```

Returns the larger of two integers.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="7" -->
```vera
max(3, 7)
```

This expression evaluates to `7`.

#### floor

<!-- vera:skip-parse category="FRAGMENT" reason="floor signature (no body)" -->
```vera
public fn floor(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns the largest integer less than or equal to the input. Compiles to `f64.floor` followed by `i64.trunc_f64_s`, behind a domain check: NaN, an infinity, or a result outside `[-2^63, 2^63)` traps as `float_conversion` (Section 11.8.5), so each call carries the `E529` domain obligation over the rounded value (§6.4.3): decided for a constant argument, checked at run time for a computed one.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="3" -->
```vera
floor(3.7)
```

This expression evaluates to `3`.

#### ceil

<!-- vera:skip-parse category="FRAGMENT" reason="ceil signature (no body)" -->
```vera
public fn ceil(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns the smallest integer greater than or equal to the input. Compiles to `f64.ceil` followed by `i64.trunc_f64_s`, behind a domain check: NaN, an infinity, or a result outside `[-2^63, 2^63)` traps as `float_conversion` (Section 11.8.5), so each call carries the `E529` domain obligation over the rounded value (§6.4.3): decided for a constant argument, checked at run time for a computed one.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="4" -->
```vera
ceil(3.2)
```

This expression evaluates to `4`.

#### round

<!-- vera:skip-parse category="FRAGMENT" reason="round signature (no body)" -->
```vera
public fn round(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
```

Rounds to the nearest integer, and a value exactly halfway between two integers rounds away from zero: `round(2.5)` is `3`, `round(-2.5)` is `-3`, `round(0.5)` is `1` and `round(-0.5)` is `-1`. A value that is not halfway rounds to the integer nearer to it, so `round(0.49999999999999994)` (the largest `Float64` below `0.5`) is `0`. WebAssembly has no instruction for this rule (`f64.nearest` takes a tie to the even neighbour), so it compiles to `f64.trunc`, then a step of one away from zero where the magnitude of the part `f64.trunc` dropped is at least `0.5` (the subtraction and the step are both exact), followed by `i64.trunc_f64_s`, behind a domain check: NaN, an infinity, or a result outside `[-2^63, 2^63)` traps as `float_conversion` (Section 11.8.5), so each call carries the `E529` domain obligation over the rounded value (§6.4.3): decided for a constant argument, checked at run time for a computed one.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="4" -->
```vera
round(3.7)
```

This expression evaluates to `4`.

#### sqrt

<!-- vera:skip-parse category="FRAGMENT" reason="sqrt signature (no body)" -->
```vera
public fn sqrt(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns the square root of a floating-point number. Compiles directly to the WASM `f64.sqrt` instruction.

<!-- vera:template name="float-value" sample="0.5"
public fn example(@Unit -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="float-value" -->
<!-- vera:run fn="example" stdout="2.0" -->
```vera
sqrt(4.0)
```

This expression evaluates to `2.0`.

#### pow

<!-- vera:skip-parse category="FRAGMENT" reason="pow signature (no body)" -->
```vera
public fn pow(@Float64, @Int -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
```

Raises a floating-point base to an integer exponent. The exponent is `Int`, not `Float64`, which avoids silent truncation of fractional exponents. Negative exponents produce reciprocals (`pow(2.0, -1)` evaluates to `0.5`). Implemented via exponentiation by squaring for efficiency.

<!-- vera:in template="float-value" -->
<!-- vera:run fn="example" stdout="1024.0" -->
```vera
pow(2.0, 10)
```

This expression evaluates to `1024.0`.

### 9.6.10 Logarithmic, Trigonometric, and Numeric Utility Functions

Fifteen additional math functions cover common scientific computing needs: three logarithms, seven trigonometric functions, two constants, and three numeric utilities. All are pure. Thirteen are total: none has a precondition and none traps. `clamp` and `float_clamp` are the two that are not: each requires ordered bounds, and a call with reversed bounds is a contract violation (below).

The three logarithms and the seven trigonometric functions are defined by one algorithm, FDLIBM 5.3 (Sun Microsystems, 1993), and are the standard library's Vera code (`vera/library/math.vera`), compiled into the module where a program reaches them (Section 9.1.2). The port follows each FDLIBM file operation for operation: every floating-point step is one of WebAssembly's `f64` add, subtract, multiply, divide and square root, each rounded once to nearest with ties to even, in FDLIBM's order, with no step reassociated and no multiply fused with an add. FDLIBM reads and writes the two 32-bit words of a `Float64`; the port reads and writes them through the value's 64 bits, exactly. So a call's result is one sequence of bits, the same on every host: the reference runtime, the browser runtime and a WASI 0.2 host compute it from the same code, and no host implements a maths function. The one thing a host may choose is the sign and payload of a `NaN` result, which WebAssembly's rule for a `NaN` an operation produces leaves to the engine; a result is `NaN` on every host or on none.

| Function | Defined by | FDLIBM file and version |
|---|---|---|
| `log` | `__ieee754_log` | `e_log.c 1.3 95/01/18` |
| `log10` | `__ieee754_log10`, over `log` | `e_log10.c 1.3 95/01/18` |
| `log2` | the formula below, over `log` | not in FDLIBM |
| `sin` | `sin`, with `__kernel_sin`, `__kernel_cos` and `__ieee754_rem_pio2` | `s_sin.c 1.3 95/01/18`, `k_sin.c 1.3 95/01/18`, `k_cos.c 1.3 95/01/18`, `e_rem_pio2.c 1.4 95/01/18`, `k_rem_pio2.c 1.3 95/01/18`, `s_scalbn.c 1.3 95/01/18` |
| `cos` | `cos`, with the same three | `s_cos.c 1.3 95/01/18` and the files `sin` names |
| `tan` | `tan`, with `__kernel_tan` and `__ieee754_rem_pio2` | `s_tan.c 1.3 95/01/18`, `k_tan.c 1.5 04/04/22`, and the reduction files `sin` names |
| `asin` | `__ieee754_asin` | `e_asin.c 1.3 95/01/18` |
| `acos` | `__ieee754_acos` | `e_acos.c 1.3 95/01/18` |
| `atan` | `atan` | `s_atan.c 1.3 95/01/18` |
| `atan2` | `__ieee754_atan2`, over `atan` | `e_atan2.c 1.3 95/01/18` |

FDLIBM's `__ieee754_` functions are its IEEE 754 results, the ones `_LIB_VERSION = _IEEE_` selects: no wrapper changes a special value. FDLIBM's `floor` and `(int)` conversions in `__kernel_rem_pio2` and `__ieee754_rem_pio2` are exact on the values they meet there, each below `2^51` in magnitude, and the port computes them exactly with no step that can trap: `v + 1.5 · 2^52` lies where every `Float64` is an integer, so that sum rounds `v` to the nearest integer and subtracting `1.5 · 2^52` again recovers it exactly, `floor` then subtracts one where the integer is above `v`, and the integer is read from that sum's low 52 bits.

`log2` is not in FDLIBM 5.3. For a finite `x > 0`, write `x = m · 2^e` with `0.5 <= m < 1`, a split that is exact (a subnormal `x` is first scaled by `2^54`, exactly, as `log` scales it). Then `log2(x)` is `log(2m) / ln2 + (e - 1)` when `x >= 1`, and `log(m) / ln2 + e` when `x < 1`, where `ln2` is `0.6931471805599453`, the `Float64` nearest `ln 2` and the value `log(2.0)` returns, `log` is the function above, and the integer is converted exactly. This is CPython's `log2` for a platform without one, and it is chosen because a power of two is exact: `log(1.0)` is `0.0` and `log(0.5)` is `-ln2`, so `log2(2^k)` is exactly `k` for every `k` from `-1074` to `1023`. For every other `x` (zero, negative, infinite or `NaN`) `log2(x)` is `log(x)`.

The special values are FDLIBM's stated cases:

- A `NaN` argument gives `NaN` from all ten, and `atan2` gives `NaN` when either argument is `NaN`.
- `log(±0.0)`, `log2(±0.0)` and `log10(±0.0)` are `-Infinity`; the three are `NaN` for an argument below zero, `-Infinity` included, and `+Infinity` at `+Infinity`. `log(1.0)` is `0.0`, and `log10(10^n)` is exactly `n` for `n` from `0` to `22`.
- `sin`, `cos` and `tan` are `NaN` at `±Infinity`. `sin(x)` is `x` itself, the same bits, for any `x` below `2^-27` in magnitude, and `tan(x)` for any `x` below `2^-28`: so `sin(±0.0)` and `tan(±0.0)` are `±0.0`, and a non-zero `x` that small gives `x`, not a zero. `cos(±0.0)` is `1.0`.
- `asin` and `acos` are `NaN` outside `[-1, 1]`; `asin(±1.0)` is `±π/2` and `asin(±0.0)` is `±0.0`; `acos(1.0)` is `0.0` and `acos(-1.0)` is `π`.
- `atan(±0.0)` is `±0.0` and `atan(±Infinity)` is `±π/2`.
- `atan2(±0.0, x)` is `±0.0` for `x > 0` or `x` = `+0.0`, and `±π` for `x < 0` or `x` = `-0.0`; `atan2(y, ±0.0)` is `±π/2` with the sign of `y` for `y` not zero; `atan2(y, +Infinity)` is `±0.0` and `atan2(y, -Infinity)` is `±π` for a finite `y`; `atan2(±Infinity, +Infinity)` is `±π/4`, `atan2(±Infinity, -Infinity)` is `±3π/4`, and `atan2(±Infinity, x)` is `±π/2` for a finite `x`. Here `π`, `π/2` and `π/4` are the `Float64` values FDLIBM's constants give.

FDLIBM states its error for some of these functions, and the port, being FDLIBM's operations, has FDLIBM's error, no more and no less. `e_log.c` states that `log`'s error is always less than one ulp (unit in the last place); FDLIBM 5.3's release notes give `tan`'s worst case as 0.96 ulp, and aim at below one ulp for its major functions, `sin`, `cos` and `log` among them. FDLIBM states no bound for `log10`, `asin`, `acos`, `atan` or `atan2`. `log10` and `atan2` can be more than one ulp from the exact value: `log10(0.9999990463256836)` is 1.24 ulps from it, and `atan2(-6.8992934741827465, -1.670234951629535)` 1.11 ulps, because each rounds an intermediate (`log10`'s product with `1/ln 10`, `atan2`'s quotient `y/x`) before the last step. `log2`'s two further roundings, the division and the addition, are outside any FDLIBM statement; its error is the one its formula has.

The verifier states nothing about their values: each declares `ensures(true)`, so a contract that depends on a specific value is checked at run time (Tier 3). Call-site type checking and effect inference still apply.

<!-- render_lists:begin signatures-math -->
| Function | Signature | Description |
|---|---|---|
| `log` | `Float64 -> Float64` | Natural logarithm (base *e*) |
| `log2` | `Float64 -> Float64` | Base-2 logarithm |
| `log10` | `Float64 -> Float64` | Base-10 logarithm |
| `sin` | `Float64 -> Float64` | Sine (radians) |
| `cos` | `Float64 -> Float64` | Cosine (radians) |
| `tan` | `Float64 -> Float64` | Tangent (radians) |
| `asin` | `Float64 -> Float64` | Inverse sine, returns `[-π/2, π/2]` |
| `acos` | `Float64 -> Float64` | Inverse cosine, returns `[0, π]` |
| `atan` | `Float64 -> Float64` | Inverse tangent, returns `(-π/2, π/2)` |
| `atan2` | `Float64, Float64 -> Float64` | Quadrant-correct angle from `(y, x)` — returns `[-π, π]` |
| `pi` | `() -> Float64` | `3.141592653589793` |
| `e` | `() -> Float64` | `2.718281828459045` |
| `sign` | `Int -> Int` | `-1` for negative, `0` for zero, `1` for positive |
| `clamp` | `Int, Int, Int -> Int` | `clamp(v, lo, hi)` restricts `v` to `[lo, hi]`; requires `lo <= hi` |
| `float_clamp` | `Float64, Float64, Float64 -> Float64` | Float64 variant of `clamp`; requires `lo <= hi` |
<!-- render_lists:end signatures-math -->

The argument order for `atan2` is `(y, x)`, matching POSIX, Python's `math.atan2`, and JavaScript's `Math.atan2`: `atan2(1.0, 1.0)` is `π/4`, `atan2(1.0, -1.0)` is `3π/4`.

<!-- vera:skip-parse category="FRAGMENT" reason="let statements outside a function body, with their results in comments" -->
```vera
let @Float64 = log(e())          -- evaluates to 1.0
let @Float64 = atan2(1.0, 1.0)   -- evaluates to π/4 ≈ 0.785
let @Int = sign(-42)              -- evaluates to -1
let @Int = clamp(15, 0, 10)       -- evaluates to 10
```

`clamp(v, lo, hi)` and `float_clamp(v, lo, hi)` each require `lo <= hi`, and return `min(max(v, lo), hi)`, the value of `[lo, hi]` nearest to `v`. The precondition is the built-in's declared `requires`, obligated at each call as a user function's is (§6.4.2, §6.4.3): `vera verify` proves it at the call, reports `E501` where a counterexample exists (`clamp(5, 10, 0)`, or bounds that are parameters nothing orders), and reports `E532`, a warning, where it cannot decide it (bounds from an effect operation's result, say). The check is compiled into every call, whether or not the verifier ran or proved it (`vera compile` and `vera run` do not verify), and a call that reaches run time with its bounds reversed stops with a contract violation naming the built-in and the precondition (Section 11.8.5); no reversed interval returns a value.

<!-- vera:skip-parse category="FRAGMENT" reason="the two clamp signatures with their declared preconditions (no body)" -->
```vera
public fn clamp(@Int, @Int, @Int -> @Int)
  requires(@Int.1 <= @Int.0) ensures(true) effects(pure)

public fn float_clamp(@Float64, @Float64, @Float64 -> @Float64)
  requires(@Float64.1 <= @Float64.0) ensures(true) effects(pure)
```

`float_clamp`'s precondition is the IEEE 754 `<=`, which is false when either side is NaN, so a NaN bound fails it: `float_clamp(0.5, nan(), 1.0)` and `float_clamp(0.5, 0.0, nan())` fail it as a reversed interval does: `E501` from `vera verify`, and a contract violation when the call runs. An infinite bound is a bound: `float_clamp(v, 0.0 - infinity(), infinity())` is `v`. `-0.0 <= 0.0` and `0.0 <= -0.0` both hold, so the zeros of either sign are accepted as bounds in either order. A NaN `v` within valid bounds is not a precondition failure: `float_clamp(nan(), 0.0, 1.0)` is NaN, since WebAssembly's `f64.max` and `f64.min` return NaN when an operand is NaN. A zero result takes its sign from those two instructions, which order `-0.0` below `0.0`: `float_clamp(-0.0, 0.0, 1.0)` is `0.0`, and `float_clamp(0.0, -1.0, -0.0)` is `-0.0`.

### 9.6.11 Type Conversions

Vera has no implicit numeric conversions. The following built-in functions provide explicit conversions between numeric types, and between a string and its bytes.

#### Widening conversions (always succeed)

<!-- vera:skip-parse category="FRAGMENT" reason="int_to_float signature (no body)" -->
```vera
public fn int_to_float(@Int -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
```

Converts an integer to a floating-point number. Compiled to `f64.convert_i64_s`.

<!-- vera:in template="float-value" -->
<!-- vera:run fn="example" stdout="42.0" -->
```vera
int_to_float(42)
```

This expression evaluates to `42.0`.

<!-- vera:skip-parse category="FRAGMENT" reason="nat_to_int signature (no body)" -->
```vera
public fn nat_to_int(@Nat -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
```

Converts a natural number to a signed integer. This is a no-op at runtime. Both types share the same representation (i64), and a `Nat` holds `0 .. 2^63 - 1`. The postcondition captures the invariant that the result is non-negative.  It is never needed to widen: a `Nat` is an `Int` as it stands (§2.2.1), and `nat_to_int` serves only where an operation on `Nat` values is meant to give an `Int` (`nat_to_int(@Nat.1) - @Nat.0` may be negative where `@Nat.1 - @Nat.0` traps).

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="42" -->
```vera
nat_to_int(abs(42))
```

This expression evaluates to `42`.

<!-- vera:skip-parse category="FRAGMENT" reason="byte_to_int signature (no body)" -->
```vera
public fn byte_to_int(@Byte -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
```

Converts a byte (0–255) to a signed integer. Compiled to `i64.extend_i32_u` (unsigned zero-extension from i32 to i64).

<!-- vera:template name="byte-parameter" sample="0"
private fn example(@Byte -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="byte-parameter" -->
```vera
byte_to_int(@Byte.0)
```

#### Narrowing conversions (may fail)

<!-- vera:skip-parse category="FRAGMENT" reason="float_to_int signature (no body)" -->
```vera
public fn float_to_int(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
```

Truncates a floating-point number toward zero. Traps as `float_conversion` on NaN, an infinity, or a value outside `[-2^63, 2^63)` (consistent with `floor`, `ceil`, and `round`; Section 11.8.5), and each call carries the `E529` domain obligation (§6.4.3). Compiled to `i64.trunc_f64_s` behind that domain check.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="3" -->
```vera
float_to_int(3.9)
```

This expression evaluates to `3` (truncation toward zero, not rounding).

<!-- vera:skip-parse category="FRAGMENT" reason="int_to_nat signature (no body)" -->
```vera
public fn int_to_nat(@Int -> @Option<Nat>)
  requires(true)
  ensures(true)
  effects(pure)
```

Checked narrowing from signed integer to natural number. Returns `Some(n)` if the input is non-negative, `None` otherwise.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="42" -->
```vera
match int_to_nat(42) {
  Some(@Nat) -> @Nat.0,
  None -> 0 - 1
}
```

This expression evaluates to `42`.

<!-- vera:skip-parse category="FRAGMENT" reason="int_to_byte signature (no body)" -->
```vera
public fn int_to_byte(@Int -> @Option<Byte>)
  requires(true)
  ensures(true)
  effects(pure)
```

Checked narrowing from signed integer to byte. Returns `Some(b)` if the input is in the range 0–255, `None` otherwise.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="65" -->
```vera
match int_to_byte(65) {
  Some(@Byte) -> byte_to_int(@Byte.0),
  None -> 0 - 1
}
```

This expression evaluates to `65`.

#### UTF-8 conversions

A `String` is held as its UTF-8 bytes (Section 2.2), and an `Array<Byte>` holds bytes one to an element. These two functions convert between them. Like every built-in above they compile to inline WebAssembly, so every host runs the same code for them.

<!-- vera:skip-parse category="FRAGMENT" reason="string_to_bytes signature (no body)" -->
```vera
public fn string_to_bytes(@String -> @Array<Byte>)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns the bytes of a string: its UTF-8 encoding, one byte per element. It is total, and the empty string gives the empty array.

<!-- vera:in template="int-value" -->
<!-- vera:run fn="example" stdout="6" -->
```vera
array_length(string_to_bytes("héllo"))
```

This expression evaluates to `6`: `é` is the two bytes `195, 169`.

<!-- vera:skip-parse category="FRAGMENT" reason="bytes_to_string signature (no body)" -->
```vera
public fn bytes_to_string(@Array<Byte> -> @Result<String, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Decodes UTF-8. An array that is well-formed UTF-8, by the table of well-formed byte sequences in the Unicode Standard (Section 3.9, Table 3-7), is `Ok` with the string those bytes are. Any other array is `Err("invalid UTF-8 at byte N")`, where `N` is the zero-based offset of the first byte of the first sequence that is not well formed. Such a sequence is a byte that begins none (`80`–`C1`, `F5`–`FF`), a lead byte whose next byte is outside its range, a sequence the array ends inside, an overlong form, an encoded surrogate, or a value above `U+10FFFF`. The empty array gives `Ok("")`. For every string `s` whose bytes are well-formed UTF-8, `bytes_to_string(string_to_bytes(s))` is `Ok(s)`.

<!-- vera:template name="string-value" sample="\"a\""
public fn example(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="string-value" -->
<!-- vera:run fn="example" stdout="héllo" -->
```vera
match bytes_to_string(string_to_bytes("héllo")) {
  Ok(@String) -> @String.0,
  Err(@String) -> @String.0
}
```

This expression evaluates to `"héllo"`. Applied to the bytes `97, 255, 98`, `bytes_to_string` gives `Err("invalid UTF-8 at byte 1")`.

#### float_to_string

<!-- vera:skip-parse category="FRAGMENT" reason="float_to_string signature (no body)" -->
```vera
public fn float_to_string(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
```

Renders a `Float64` as the shortest decimal that reads back as the same value ([#1978](https://github.com/aallan/vera/issues/1978)). It is defined for every `Float64` and never traps.

- **The digits.** The fewest significant digits whose decimal reads back as the value: rounded once to the nearest `Float64`, a tie to the one whose significand is even, the decimal is the value again. Where more than one string of that many digits reads back, the one nearest the value; where two are equally near, the one whose last digit is even. So no non-zero value prints as zero, two different values never print alike, and `parse_float64(float_to_string(x))` is `x` for every finite `x`.
- **Their placement.** As `json_stringify` places a number's (§9.7.1, ECMAScript's `Number::toString`): positionally from `1e-6` up to but not including `1e21`, and otherwise as one digit, the rest of the digits after a `.` if there are any, `e`, and the exponent with its sign and no padding. A whole value written positionally keeps one fractional digit, `.0`, so it reads as a `Float64`; the exponent form has none.
- **The sign.** A negative value starts with `-`. A zero prints `"0.0"`, whatever its sign.

| Input | Output |
|-------|--------|
| `42.0` | `"42.0"` |
| `0.1` | `"0.1"` |
| `0.1 + 0.2` | `"0.30000000000000004"` |
| `1.0 / 3.0` | `"0.3333333333333333"` |
| `0.000001` | `"0.000001"` |
| `0.0000001` | `"1e-7"` |
| `100000000000000000000.0` (`1e20`) | `"100000000000000000000.0"` |
| `1e21` | `"1e+21"` |
| the largest finite `Float64` | `"1.7976931348623157e+308"` |
| the smallest positive `Float64` | `"5e-324"` |
| `0.0 - 2.5` | `"-2.5"` |
| `0.0` and `-0.0` | `"0.0"` |

`show` and string interpolation of a `@Float64` print the same text, alone or inside a composite value (§9.8), and so does `vera run --fn` of a function that returns one. The three IEEE 754 non-finite classes render as fixed ASCII spellings:

| Input | Output |
|-------|--------|
| `NaN` (e.g. `nan()`, `log(-1.0)`) | `"nan"` |
| `+∞` (e.g. `infinity()`) | `"inf"` |
| `-∞` (e.g. `log(0.0)`, `0.0 - infinity()`) | `"-inf"` |

`float_to_string` compiles to WebAssembly in the module (no host import), with exact integer arithmetic for its digits, so the Python host runtime, the browser runtime and a WASI 0.2 host execute the same code and emit the same bytes by construction. Because the math built-ins commit to IEEE 754 semantics (`log(0.0)` returns `-∞` and out-of-domain inputs return `NaN`, §9.6.10), these are ordinary, reachable values, not errors; rendering them never traps ([#857](https://github.com/aallan/vera/issues/857)). Rendering carries no obligation (§6.4.3): the verifier states nothing about the text, so a contract over it is checked at run time.

<!-- vera:in template="string-value" -->
<!-- vera:run fn="example" stdout="-inf" -->
```vera
float_to_string(log(0.0))
```

This expression evaluates to `"-inf"`.

### 9.6.12 Float64 Predicates

Vera provides built-in functions for testing and constructing IEEE 754 special float values (NaN and infinity).

#### Predicates

<!-- vera:skip-parse category="FRAGMENT" reason="float_is_nan signature (no body)" -->
```vera
public fn float_is_nan(@Float64 -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
```

Tests whether a Float64 value is NaN (not a number). NaN is the only value that is not equal to itself. Compiled to `f64.ne(x, x)`.

<!-- vera:run fn="test_is_nan" stdout="1" -->
```vera
public fn test_is_nan(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{ if float_is_nan(nan()) then { 1 } else { 0 } }
```

This expression evaluates to `1`.

<!-- vera:skip-parse category="FRAGMENT" reason="float_is_infinite signature (no body)" -->
```vera
public fn float_is_infinite(@Float64 -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
```

Tests whether a Float64 value is positive or negative infinity. Compiled to `f64.eq(f64.abs(x), inf)`. Returns `false` for NaN.

<!-- vera:run fn="test_is_infinite" stdout="1" -->
```vera
public fn test_is_infinite(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{ if float_is_infinite(infinity()) then { 1 } else { 0 } }
```

This expression evaluates to `1`.

#### Constants

<!-- vera:skip-parse category="FRAGMENT" reason="nan signature (no body)" -->
```vera
public fn nan(-> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns a quiet NaN value. Compiled to `f64.const nan`.

<!-- vera:run fn="test_nan" stdout="nan" -->
```vera
public fn test_nan(@Unit -> @Float64)
  requires(true) ensures(true) effects(pure)
{ nan() }
```

<!-- vera:skip-parse category="FRAGMENT" reason="infinity signature (no body)" -->
```vera
public fn infinity(-> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns positive infinity. Negative infinity can be obtained via `0.0 - infinity()`. Compiled to `f64.const inf`.

<!-- vera:run fn="test_infinity" stdout="inf" -->
```vera
public fn test_infinity(@Unit -> @Float64)
  requires(true) ensures(true) effects(pure)
{ infinity() }
```

### 9.6.13 String Search

String search functions test for the presence or position of substrings. All are pure, take `String` arguments, and compare bytes. The verifier models `string_contains`, `string_starts_with` and `string_ends_with` as the Z3 string operations `Contains`, `PrefixOf` and `SuffixOf`, so a contract that uses them can verify at Tier 1; `string_index_of` is Tier 3.

#### Positions and character boundaries

A **position** in a string is a byte offset: `0` is the first byte, and `string_length(s)` is the end, after the last. Every built-in that returns a position (`string_index_of`) or takes one (`string_slice`, §9.6.14) counts bytes. A `String` is well-formed UTF-8 (Section 2.2), so a position either begins a character or falls inside one.

A position `i` is on a **character boundary** of `s` when it is outside `s`'s bytes (`i` is `0`, or `i` is `string_length(s)` or past it), or when the byte at `i` is not a UTF-8 continuation byte (`0x80`–`0xBF`), so a character begins there. A position past the end is read as the end, so it is on a boundary.

<!-- vera:skip-parse category="FRAGMENT" reason="string_is_char_boundary signature (no body)" -->
```vera
public fn string_is_char_boundary(@String, @Nat -> @Bool)
  requires(true) ensures(true) effects(pure)
```

`string_is_char_boundary(s, i)` is this definition, written in Vera in the standard library (`vera/library/string.vera`), and the one place it is written. A built-in whose declared `requires` calls it for a position it takes, as `string_slice`'s does (§9.6.14), returns no string that cuts a character in two: a call whose position is not on a boundary stops with a contract violation naming the built-in (Section 11.8.5). `string_chars` (§9.6.22) cuts a string at its boundaries. Not every position a built-in takes must be on a boundary: `string_char_code` (§9.6.14) reads the byte at any position inside the string, a continuation byte's included, and returns a number, not a string. Over a known string and a known position (Section 6.4.2) the verifier has the value this function returns, so it proves or refuses such a clause there. Over any other it reads `string_is_char_boundary` through its contract alone and states nothing about a string's bytes (Section 6.4.3), so the call is checked at run time (`E532`, Tier 3), an `if` on the same boundary around it included.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_is_char_boundary calls with their results in comments" -->
```vera
string_is_char_boundary("héllo", 1)   -- true: 'é' begins at byte 1
string_is_char_boundary("héllo", 2)   -- false: byte 2 is inside 'é'
string_is_char_boundary("héllo", 3)   -- true
string_is_char_boundary("héllo", 9)   -- true: past the end
```

#### string_contains

<!-- vera:skip-parse category="FRAGMENT" reason="string_contains signature (no body)" -->
```vera
public fn string_contains(@String, @String -> @Bool)
  requires(true) ensures(true) effects(pure)
```

Returns `true` if the second argument (needle) appears as a contiguous substring of the first (haystack). An empty needle always matches. Uses a naive O(n×m) byte comparison.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_contains calls with their results in comments" -->
```vera
string_contains("hello world", "world")  -- true
string_contains("hello", "xyz")          -- false
string_contains("hello", "")             -- true
```

#### string_starts_with

<!-- vera:skip-parse category="FRAGMENT" reason="string_starts_with signature (no body)" -->
```vera
public fn string_starts_with(@String, @String -> @Bool)
  requires(true) ensures(true) effects(pure)
```

Returns `true` if the haystack begins with the given prefix. An empty prefix always matches. If the prefix is longer than the haystack, returns `false`.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_starts_with calls with their results in comments" -->
```vera
string_starts_with("hello world", "hello")  -- true
string_starts_with("hello", "world")        -- false
string_starts_with("hello", "")             -- true
```

#### string_ends_with

<!-- vera:skip-parse category="FRAGMENT" reason="string_ends_with signature (no body)" -->
```vera
public fn string_ends_with(@String, @String -> @Bool)
  requires(true) ensures(true) effects(pure)
```

Returns `true` if the haystack ends with the given suffix. An empty suffix always matches. If the suffix is longer than the haystack, returns `false`.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_ends_with calls with their results in comments" -->
```vera
string_ends_with("hello world", "world")  -- true
string_ends_with("hello", "world")        -- false
string_ends_with("hello", "")             -- true
```

#### string_index_of

<!-- vera:skip-parse category="FRAGMENT" reason="string_index_of signature (no body)" -->
```vera
public fn string_index_of(@String, @String -> @Option<Nat>)
  requires(true) ensures(true) effects(pure)
```

Returns `Some(i)` where `i` is the byte offset of the first occurrence of the needle in the haystack, or `None` if not found. An empty needle matches at position 0. The returned index is a `Nat` (natural number).

<!-- vera:skip-parse category="FRAGMENT" reason="a bare match expression" -->
```vera
match string_index_of("hello world", "world") {
  Some(@Nat) -> @Nat.0,
  None -> 0 - 1
}
-- evaluates to 6
```

### 9.6.14 String Transformation

String transformation functions produce new strings by modifying characters or structure. Each allocates heap memory for its result, except that `string_concat` and `string_pad_end` can return their first argument's block extended in place (below), and all register the result with the GC shadow stack. All are pure and Tier 3.

**Cost of `string_concat`.** `string_concat(a, b)`, and so string interpolation (Section 4.13.1), extends `a` as `array_append` extends an array (Section 9.6.2): in place when `a` is the newest version of its string and its block has room, else into a block with room for as many bytes again when that block fits below the heap's ceiling (Section 12.5.2). So a string built from `n` pieces by repeated `string_concat` onto its newest version copies `O(total length)` bytes, not `O(n × total length)`, while the grown blocks fit. `string_pad_end` extends its string the same way. Every version stays unchanged (Section 12.5.2).

#### string\_strip

<!-- vera:skip-parse category="FRAGMENT" reason="string_strip signature (no body)" -->
```vera
public fn string_strip(@String -> @String)
  requires(true) ensures(true) effects(pure)
```

Returns its input without the white space at its start and at its end: every leading and trailing character with the property `White_Space` (Section 9.6.22). White space between other characters is kept.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_strip calls with their results in comments" -->
```vera
string_strip("  hello  ")      -- "hello"
string_strip("\thello\n")      -- "hello"
string_strip("\u{A0}hi\u{3000}") -- "hi"
string_strip("hello")          -- "hello" (no change)
string_strip("  ")             -- "" (empty)
```

#### string\_slice

<!-- vera:skip-parse category="FRAGMENT" reason="string_slice signature with its declared precondition (no body)" -->
```vera
public fn string_slice(@String, @Nat, @Nat -> @String)
  requires(string_is_char_boundary(@String.0, @Nat.1) && string_is_char_boundary(@String.0, @Nat.0)) ensures(true) effects(pure)
```

`string_slice(s, start, end)` returns the bytes of `s` from position `start` up to, not including, position `end` (§9.6.13). Each position is clamped to `[0, string_length(s)]`, and an `end` before `start` gives the empty string. Both positions must be on a character boundary (§9.6.13), so the slice is well-formed UTF-8: a call that would cut a character in two stops with a contract violation naming the built-in (Section 11.8.5). The precondition is obligated at each call like any `requires` (§6.4.2). Where the string and both positions are known values, it is proved or refused (`E501`). At any other call it is checked at run time (`E532`), a call with one known position that is not on a boundary included (§6.4.2), since the verifier states nothing of a position or a string it does not know (§9.6.13).

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_slice calls with their results in comments" -->
```vera
string_slice("hello", 1, 3)     -- "el"
string_slice("hello", 3, 99)    -- "lo"
string_slice("é x", 0, 2)       -- "é"
string_slice("é x", 0, 1)       -- stops: byte 1 is inside 'é'
```

#### string\_char\_code

<!-- vera:skip-parse category="FRAGMENT" reason="string_char_code signature (no body)" -->
```vera
public fn string_char_code(@String, @Int -> @Nat)
  requires(@Int.0 >= 0 && @Int.0 < string_length(@String.0)) ensures(true) effects(pure)
```

Returns the unsigned byte value (as a `Nat`) at the given index in the string. The index is zero-based, and counts bytes: it must lie in `[0, string_length(s))`, the string's length in BYTES, or the call traps as `string_index_out_of_bounds` (Section 11.8.5). That range is the declared precondition, obligated at each call site like any `requires` (§6.4.2): proved where the index is bounded against a known string (§6.4.2), `E501` where it may not hold, and checked at run time (`E532`) where the string's byte length is not known statically (§6.4.3) or where it is refuted only over a value the verifier cannot state, such as an effect operation's result (§6.4.2).

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_char_code calls with their results in comments" -->
```vera
string_char_code("A", 0)     -- 65
string_char_code("hello", 1) -- 101 (ASCII 'e')
string_char_code("ABC", 2)   -- 67 (ASCII 'C')
```

#### string_upper

<!-- vera:skip-parse category="FRAGMENT" reason="string_upper signature (no body)" -->
```vera
public fn string_upper(@String -> @String)
  requires(true) ensures(true) effects(pure)
```

Returns its input with each character replaced by its upper case: the full `Uppercase_Mapping` of the Unicode Character Database (Section 9.6.22), which is one to three characters. A character with no upper case is itself. No locale is read, so `i` is always `I`. The result has at least as many characters as the input: `string_upper("ß")` is `"SS"`. It can have fewer bytes: `string_upper("ı")` is `"I"`, one byte where `"ı"` (U+0131) is two.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_upper calls with their results in comments" -->
```vera
string_upper("hello")     -- "HELLO"
string_upper("Hello!")    -- "HELLO!"
string_upper("123")       -- "123"
string_upper("Straße")    -- "STRASSE"
string_upper("καλημέρα")  -- "ΚΑΛΗΜΈΡΑ"
```

#### string_lower

<!-- vera:skip-parse category="FRAGMENT" reason="string_lower signature (no body)" -->
```vera
public fn string_lower(@String -> @String)
  requires(true) ensures(true) effects(pure)
```

Returns its input with each character replaced by its lower case: the full `Lowercase_Mapping` (Section 9.6.22). A character with no lower case is itself, and no locale is read. One mapping depends on the text around the character: `Σ` (U+03A3) is `ς` (U+03C2) at the end of a word and `σ` (U+03C3) elsewhere. It is at the end of a word when both hold, the condition Unicode names `Final_Sigma`:

- a cased character stands before it, with nothing but case-ignorable characters between them; and
- no cased character stands after it with nothing but case-ignorable characters between them.

A *cased* character has the property `Uppercase` or `Lowercase` or the general category `Lt`; a *case-ignorable* one has the property `Case_Ignorable`. A character can be both: it is then passed over with the other case-ignorable characters, and is not itself the cased character looked for. So `ΑΣ` before a U+0345, which is both, still ends in `ς`, and the lower case of a string is not always the lower cases of its parts, joined.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_lower calls with their results in comments" -->
```vera
string_lower("HELLO")     -- "hello"
string_lower("Hello!")    -- "hello!"
string_lower("123")       -- "123"
string_lower("ΟΔΟΣ ΣΟΦΟΣ") -- "οδος σοφος"
string_lower("Σ")         -- "σ"
```

#### string_replace

<!-- vera:skip-parse category="FRAGMENT" reason="string_replace signature (no body)" -->
```vera
public fn string_replace(@String, @String, @String -> @String)
  requires(true) ensures(true) effects(pure)
```

Replaces all non-overlapping occurrences of the needle (second argument) in the haystack (first argument) with the replacement (third argument). If the needle is empty, returns a copy of the haystack. Uses a two-pass algorithm: pass 1 counts occurrences, then allocates the output buffer; pass 2 copies bytes with substitutions.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_replace calls with their results in comments" -->
```vera
string_replace("hello world", "world", "vera")  -- "hello vera"
string_replace("aaa", "a", "bb")                -- "bbbbbb"
string_replace("hello", "xyz", "abc")           -- "hello"
string_replace("hello", "", "x")                -- "hello"
```

#### string_split

<!-- vera:skip-parse category="FRAGMENT" reason="string_split signature (no body)" -->
```vera
public fn string_split(@String, @String -> @Array<String>)
  requires(true) ensures(true) effects(pure)
```

Splits the string at each non-overlapping occurrence of the delimiter, returning an `Array<String>`. If the delimiter is empty, returns a single-element array containing the original string. Consecutive delimiters produce empty string segments. Uses a two-pass algorithm: pass 1 counts delimiters, then allocates the array and segment buffers in pass 2.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_split calls with their results in comments" -->
```vera
string_split("a,b,c", ",")     -- Array with 3 elements: "a", "b", "c"
string_split("hello", ",")     -- Array with 1 element: "hello"
string_split("a,,b", ",")      -- Array with 3 elements: "a", "", "b"
```

#### string_join

<!-- vera:skip-parse category="FRAGMENT" reason="string_join signature (no body)" -->
```vera
public fn string_join(@Array<String>, @String -> @String)
  requires(true) ensures(true) effects(pure)
```

Joins an array of strings with the given separator between each pair of elements. An empty array produces an empty string. Uses a two-pass algorithm: pass 1 sums the total length, pass 2 copies bytes.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_join calls with their results in comments" -->
```vera
string_join(string_split("a,b,c", ","), "-")  -- "a-b-c"
string_join(string_split("hello", ","), "-")  -- "hello"
```

#### string_from_char_code

<!-- vera:skip-parse category="FRAGMENT" reason="string_from_char_code signature (no body)" -->
```vera
public fn string_from_char_code(@Nat -> @String)
  requires(@Nat.0 < 128) ensures(true) effects(pure)
```

Creates a single-character (1-byte) string from an ASCII code point. Inverse of `string_char_code` on ASCII. Allocates 1 byte of heap memory for the result. A code of 128 or more is no character of one byte, so the call requires `n < 128`. The verifier proves it where it can bound the code below 128, refuses the call (`E501`) where a value it allows breaks it (`string_from_char_code(200)`, or a `@Nat` parameter nothing bounds), and leaves it to run time (`E532`) where the code is a value it cannot state (§6.4.2). The check is compiled into every call, so a code of 128 or more stops with a contract violation naming the built-in (Section 11.8.5) rather than return a string that is not UTF-8.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_from_char_code, string_char_code, string_concat calls with their results in comments" -->
```vera
string_from_char_code(65)                        -- "A"
string_char_code(string_from_char_code(65), 0)          -- 65 (roundtrip)
string_concat(string_from_char_code(72), string_from_char_code(105))  -- "Hi"
```

#### string_repeat

<!-- vera:skip-parse category="FRAGMENT" reason="string_repeat signature with its declared precondition (no body)" -->
```vera
public fn string_repeat(@String, @Nat -> @String)
  requires(string_length(@String.0) == 0 || @Nat.0 < 2147483648 && string_length(@String.0) * @Nat.0 < 2147483648) ensures(true) effects(pure)
```

Repeats a string a given number of times. Allocates `length(s) × n` bytes of heap memory and fills the result by cycling through the source bytes. An allocation of 2^31 bytes or more is one no heap can hold (Chapter 12, Section 12.5.2), so the call requires `string_length(s) * n < 2^31`; an empty `s` meets it for every `n`, and `string_repeat("", n)` is `""`. The declared `requires` bounds `n` before it multiplies, so that the product of a non-empty string's length and `n` cannot overflow an `Int`. The precondition is obligated at each call as `string_char_code`'s is: proved where the string is known (§6.4.2) and the count is bounded, `E501` where it may not hold (`string_repeat("a", 4294967297)`, or a known string and a parameter count nothing bounds), and checked at run time (`E532`) where the string's byte length is not known statically. The clause is compiled into every call as it is written (§6.4.2), so no count is reduced modulo 2^32; a call outside it stops with a contract violation naming the built-in (Section 11.8.5), and a result inside it that the heap still cannot hold traps as `heap_exhausted`.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_repeat calls with their results in comments" -->
```vera
string_repeat("ab", 3)                   -- "ababab"
string_repeat("x", 5)                    -- "xxxxx"
string_repeat("hello", 0)                -- "" (empty)
string_repeat("", 100)                   -- "" (empty)
```

### 9.6.15 Parsing Functions

Parsing functions convert strings to typed values, returning `Result<T, String>` to represent success or failure. All strip leading and trailing white space before parsing, and here it is ASCII's alone: tab (`0x09`), `\n` (`0x0A`), `\v` (`0x0B`), `\f` (`0x0C`), `\r` (`0x0D`) and space (`0x20`), and no other character. This is the grammar's own set, not `string_strip`'s: `parse_int("\u{A0}7")` is an error, and `parse_int(string_strip("\u{A0}7"))` is `Ok(7)`. What remains must match the function's grammar, stated below with `digit` for one ASCII `0`–`9`, `?` for an optional part and `+` for one or more; whitespace inside it is a character outside the grammar. The text is held to the grammar before its value is held to the type, so a numeral with a stray character is the grammar's error whatever its size. All are pure, total and Tier 3 for verification ([#1869](https://github.com/aallan/vera/issues/1869)).

The `Result` type used by parsing functions is the standard ADT:

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
private data Result<T, E> { Ok(T), Err(E) }
```

On success, the `Ok` variant contains the parsed value. On failure, the `Err` variant contains a descriptive error message string.

#### parse_nat

<!-- vera:skip-parse category="FRAGMENT" reason="parse_nat signature (no body)" -->
```vera
public fn parse_nat(@String -> @Result<Nat, String>)
  requires(true) ensures(true) effects(pure)
```

Parses a non-negative integer from a string. The grammar is `[+-]? digit+`, the one `parse_int` reads. Leading zeros are permitted (e.g., `"007"` parses as `7`). A `+` is read as `parse_int` reads it, and a `-` only before a numeral whose value is zero, so `"+0"` and `"-0"` both parse as `0`.

Error messages:
- `"empty string"`: the input is empty, contains only whitespace, or is a sign with no digits
- `"invalid digit"`: the input is outside the grammar (a non-digit character was encountered), or is a `-` before a numeral that is not zero
- `"out of range"`: the numeral is above `9223372036854775807`, the largest `Nat` (§2.2)

<!-- vera:skip-parse category="FRAGMENT" reason="bare parse_nat calls with their results in comments" -->
```vera
parse_nat("42")        -- Ok(42)
parse_nat("  7  ")     -- Ok(7)   (whitespace stripped)
parse_nat("007")       -- Ok(7)   (leading zeros allowed)
parse_nat("\t7\r\n")   -- Ok(7)   (any of the six whitespace bytes)
parse_nat("+7")        -- Ok(7)
parse_nat("-0")        -- Ok(0)
parse_nat("-1")        -- Err("invalid digit")
parse_nat("abc")       -- Err("invalid digit")
parse_nat("")          -- Err("empty string")
parse_nat("  ")        -- Err("empty string")
parse_nat("9223372036854775808")  -- Err("out of range")
```

#### parse_int

<!-- vera:skip-parse category="FRAGMENT" reason="parse_int signature (no body)" -->
```vera
public fn parse_int(@String -> @Result<Int, String>)
  requires(true) ensures(true) effects(pure)
```

Parses a signed integer from a string. The grammar is `[+-]? digit+`: an optional leading `+` or `-` sign, then ASCII digits. A bare sign with no digits (e.g., `"-"`) is an error.

Error messages:
- `"empty string"`: the input is empty, contains only whitespace, or is a sign with no digits
- `"invalid digit"`: the input is outside the grammar (a non-digit character was encountered, after any sign)
- `"out of range"`: the numeral is outside the `Int` range, `-9223372036854775808 .. 9223372036854775807` (§2.2)

<!-- vera:skip-parse category="FRAGMENT" reason="bare parse_int calls with their results in comments" -->
```vera
parse_int("42")        -- Ok(42)
parse_int("-7")        -- Ok(-7)
parse_int("+3")        -- Ok(3)
parse_int("  -42  ")   -- Ok(-42) (whitespace stripped)
parse_int("abc")       -- Err("invalid digit")
parse_int("-")         -- Err("empty string")
parse_int("")          -- Err("empty string")
parse_int("-9223372036854775808")  -- Ok(-9223372036854775808)
parse_int("9223372036854775808")   -- Err("out of range")
parse_int("99999999999999999999x") -- Err("invalid digit")
```

#### parse_float64

<!-- vera:skip-parse category="FRAGMENT" reason="parse_float64 signature (no body)" -->
```vera
public fn parse_float64(@String -> @Result<Float64, String>)
  requires(true) ensures(true) effects(pure)
```

Parses a 64-bit floating-point number from a string. The grammar is `-? digit+ ("." digit+)? ([eE] [+-]? digit+)?`: an optional leading `-` sign (a `+` is not read), one or more digits, an optional decimal point followed by one or more digits, and an optional exponent (`e` or `E`, an optional sign, and one or more digits). At least one digit must appear in the integer part, and at least one after a decimal point, so `".5"` and `"5."` are errors. `nan`, `inf` and `Infinity` are not in the grammar, so the three texts `float_to_string` prints for the non-finite values do not read back.

The result is the `Float64` nearest the exact value of the decimal read, with one rounding: a tie goes to the one whose significand is even. Every digit counts, however many there are, and an exponent of any size is read for its value. A decimal that rounds to zero gives a zero with the decimal's sign (`"-1e-400"` is `-0.0`); a decimal whose nearest `Float64` is not finite, from `2^1024 - 2^970` up in magnitude, is an error. So `parse_float64(float_to_string(x)) == x` for every finite `x` (§9.6.11).

Error messages:
- `"empty string"`: the input is empty, contains only whitespace, or is a `-` with no digits
- `"invalid character"`: the input is outside the grammar
- `"out of range"`: the decimal's nearest `Float64` is not finite

<!-- vera:skip-parse category="FRAGMENT" reason="bare parse_float64 calls with their results in comments" -->
```vera
parse_float64("3.14")      -- Ok(3.14)
parse_float64("-2.5")      -- Ok(-2.5)
parse_float64("42")        -- Ok(42.0)
parse_float64("  1.0  ")   -- Ok(1.0) (whitespace stripped)
parse_float64("1e-7")      -- Ok(0.0000001)
parse_float64("2.5E+3")    -- Ok(2500.0)
parse_float64("1152921504606847500.0")  -- Ok(1152921504606847488.0) (the nearest)
parse_float64("1e400")     -- Err("out of range")
parse_float64("+1.0")      -- Err("invalid character")
parse_float64(".5")        -- Err("invalid character")
parse_float64("abc")       -- Err("invalid character")
parse_float64("")          -- Err("empty string")
```

#### parse_bool

<!-- vera:skip-parse category="FRAGMENT" reason="parse_bool signature (no body)" -->
```vera
public fn parse_bool(@String -> @Result<Bool, String>)
  requires(true) ensures(true) effects(pure)
```

Parses a boolean from a string. The grammar is `"true" | "false"`: after stripping whitespace, the remaining content must be exactly `"true"` or `"false"` (strict lowercase). No other forms are accepted: `"True"`, `"TRUE"`, `"yes"`, `"1"`, etc. all produce errors. This strictness prevents ambiguity when models generate boolean values.

Error messages:
- `"expected true or false"`: the input does not match `"true"` or `"false"` after whitespace stripping

<!-- vera:skip-parse category="FRAGMENT" reason="bare parse_bool calls with their results in comments" -->
```vera
parse_bool("true")         -- Ok(true)
parse_bool("false")        -- Ok(false)
parse_bool("  true  ")     -- Ok(true) (whitespace stripped)
parse_bool("True")         -- Err("expected true or false")
parse_bool("yes")          -- Err("expected true or false")
parse_bool("")             -- Err("expected true or false")
```

### 9.6.16 Base64

#### base64\_encode

<!-- vera:skip-parse category="FRAGMENT" reason="base64_encode signature (no body)" -->
```vera
public fn base64_encode(@String -> @String)
  requires(true)
  ensures(string_length(@String.result) == ((string_length(@String.0) + 2) / 3) * 4
          || string_length(@String.0) == 0 && string_length(@String.result) == 0)
  effects(pure)
```

Encodes a UTF-8 string to standard Base64 (RFC 4648). Every 3 input bytes produce 4 output characters from the alphabet `A`–`Z`, `a`–`z`, `0`–`9`, `+`, `/`. Remaining 1–2 bytes are padded with `=`. An empty input produces an empty string.

<!-- vera:skip-parse category="FRAGMENT" reason="bare base64_encode calls with their results in comments" -->
```vera
base64_encode("Hello, World!")   -- "SGVsbG8sIFdvcmxkIQ=="
base64_encode("ABC")             -- "QUJD"
base64_encode("A")               -- "QQ=="
base64_encode("")                 -- ""
```

#### base64\_decode

<!-- vera:skip-parse category="FRAGMENT" reason="base64_decode signature (no body)" -->
```vera
public fn base64_decode(@String -> @Result<String, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Decodes a standard Base64 string (RFC 4648) to the text its bytes are. Returns `Ok(String)` on success or `Err(String)` with an error message on failure. It is `base64_decode_bytes` (below) followed by `bytes_to_string` (§9.6.11), written so in the standard library, so the one UTF-8 validator decides whether the bytes are text. For bytes that are not text, decode with `base64_decode_bytes`.

**Error conditions:**

- `"invalid base64 length"`: the input length is not a multiple of 4
- `"invalid base64"`: the input contains characters outside the Base64 alphabet
- `"invalid UTF-8 at byte N"`: the decoded bytes are not well-formed UTF-8, `N` the offset `bytes_to_string` reports

<!-- vera:skip-parse category="FRAGMENT" reason="bare base64_decode calls with their results in comments" -->
```vera
base64_decode("QUJD")                  -- Ok("ABC")
base64_decode("SGVsbG8sIFdvcmxkIQ==")  -- Ok("Hello, World!")
base64_decode("QQ==")                  -- Ok("A")
base64_decode("")                      -- Ok("")
base64_decode("ABC")                   -- Err("invalid base64 length")
base64_decode("QQ!!")                  -- Err("invalid base64")
base64_decode("/w==")                  -- Err("invalid UTF-8 at byte 0")
```

#### base64\_encode\_bytes

<!-- vera:skip-parse category="FRAGMENT" reason="base64_encode_bytes signature (no body)" -->
```vera
public fn base64_encode_bytes(@Array<Byte> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
```

Encodes bytes to standard Base64 (RFC 4648), as `base64_encode` encodes a string's bytes: every 3 bytes produce 4 characters from the same alphabet, and 1 or 2 remaining bytes are padded with `=`. An empty array produces an empty string. The bytes need not be UTF-8: the bytes `255, 254, 253, 0` encode to `"//79AA=="`.

#### base64\_decode\_bytes

<!-- vera:skip-parse category="FRAGMENT" reason="base64_decode_bytes signature (no body)" -->
```vera
public fn base64_decode_bytes(@String -> @Result<Array<Byte>, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Decodes a standard Base64 string (RFC 4648) to the bytes it encodes, whether or not they are UTF-8. It fails on the text `base64_decode` fails on for its encoding, with `Err("invalid base64 length")` or `Err("invalid base64")`, and wherever `base64_decode` gives `Ok`, the bytes are the ones its `String` holds. `"//79AA=="` decodes to `Ok` of the bytes `255, 254, 253, 0`.

The two pairs are two operations over two types. `base64_encode` and `base64_decode` take and give a `String`, text; `base64_encode_bytes` and `base64_decode_bytes` take and give an `Array<Byte>`, which holds any bytes. A payload that encodes bytes, such as an image in a JSON document, decodes to what it is with `base64_decode_bytes`.

### 9.6.17 URL Encoding

#### url\_encode

<!-- vera:skip-parse category="FRAGMENT" reason="url_encode signature (no body)" -->
```vera
public fn url_encode(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
```

Percent-encodes a string for use in URLs (RFC 3986). Unreserved characters (`A`–`Z`, `a`–`z`, `0`–`9`, `-`, `_`, `.`, `~`) pass through unchanged. All other bytes are encoded as `%XX` where `XX` is the uppercase hexadecimal representation of the byte value.

<!-- vera:skip-parse category="FRAGMENT" reason="bare url_encode calls with their results in comments" -->
```vera
url_encode("Hello, World!")     -- "Hello%2C%20World%21"
url_encode("foo@bar.com")       -- "foo%40bar.com"
url_encode("a b c")             -- "a%20b%20c"
url_encode("safe-text_123.~")   -- "safe-text_123.~"
url_encode("")                  -- ""
```

#### url\_decode

<!-- vera:skip-parse category="FRAGMENT" reason="url_decode signature (no body)" -->
```vera
public fn url_decode(@String -> @Result<String, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Decodes a percent-encoded string (RFC 3986) to the text its bytes are. Each `%XX` sequence is converted to the byte with that hexadecimal value, and every other byte, `+` included, is itself. Both uppercase and lowercase hex digits are accepted. The decoded bytes are then held to `bytes_to_string` (§9.6.11), the one UTF-8 validator, written so in the standard library. Returns `Ok(String)` on success or `Err(String)` with an error message on failure.

**Error conditions:**

- `"invalid percent-encoding"`: a `%` that two hexadecimal digits do not follow, because the input ends first or a character after it is not one
- `"invalid UTF-8 after percent-decoding"`: the escapes are well formed, and the bytes they decode to, with the bytes between them, are not well-formed UTF-8

Every escape in the input is read before any byte is validated, so an input with both faults gives `"invalid percent-encoding"`, wherever the malformed escape stands.

<!-- vera:skip-parse category="FRAGMENT" reason="bare url_decode calls with their results in comments" -->
```vera
url_decode("Hello%2C%20World%21")  -- Ok("Hello, World!")
url_decode("%41%42%43")            -- Ok("ABC")
url_decode("%C3%A9")               -- Ok("é")
url_decode("a+b")                  -- Ok("a+b")
url_decode("hello")                -- Ok("hello")
url_decode("")                     -- Ok("")
url_decode("%ZZ")                  -- Err("invalid percent-encoding")
url_decode("%4")                   -- Err("invalid percent-encoding")
url_decode("%FF")                  -- Err("invalid UTF-8 after percent-decoding")
url_decode("%C3")                  -- Err("invalid UTF-8 after percent-decoding")
url_decode("%FF%ZZ")               -- Err("invalid percent-encoding")
```

### 9.6.18 URL Parsing

The `UrlParts` ADT is defined in §9.3.3 and injected by the standard prelude (§9.1.2).

<!-- vera:skip-parse category="FRAGMENT" reason="url_parse signature (no body)" -->
```vera
public fn url_parse(@String -> @Result<UrlParts, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Decomposes a URL string into its RFC 3986 components. Returns `Ok(UrlParts(scheme, authority, path, query, fragment))` on success, or `Err("missing scheme")` if no `:` delimiter is found. Missing optional components (authority, query, fragment) are represented as empty strings.

<!-- vera:template name="listed" sample="0"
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

<!-- vera:in template="listed" -->
```vera
url_parse("https://example.com/path?q=1#frag")
  -- Ok(UrlParts("https", "example.com", "/path", "q=1", "frag"))
url_parse("http:")
  -- Ok(UrlParts("http", "", "", "", ""))
url_parse("file:///path")
  -- Ok(UrlParts("file", "", "/path", "", ""))
url_parse("no-scheme")
  -- Err("missing scheme")
```

<!-- vera:skip-parse category="FRAGMENT" reason="url_join signature (no body)" -->
```vera
public fn url_join(@UrlParts -> @String)
  requires(true)
  ensures(true)
  effects(pure)
```

Reassembles a `UrlParts` value into a URL string. If the scheme is non-empty, the `://` separator is inserted. The `?` and `#` delimiters are only included when their respective components are non-empty.

<!-- vera:in template="listed" -->
```vera
url_join(UrlParts("https", "example.com", "/path", "q=1", "frag"))
  -- "https://example.com/path?q=1#frag"
url_join(UrlParts("", "", "", "", ""))
  -- ""
```

### 9.6.19 similarity (Future)

> **Status: Not implemented.** Requires `Inference.embed` (returning `Array<Float64>`), which is not implemented. `Inference.complete` is implemented ([#61](https://github.com/aallan/vera/issues/61)); `embed` is tracked separately ([#370](https://github.com/aallan/vera/issues/370)).

<!-- vera:skip-parse category="FRAGMENT" reason="similarity signature (no body)" -->
```vera
public fn similarity(@Array<Float64>, @Array<Float64> -> @Float64)
  requires(array_length(@Array<Float64>.0) == array_length(@Array<Float64>.1))
  ensures(@Float64.result >= -1.0 && @Float64.result <= 1.0)
  effects(pure)
```

Computes the cosine similarity between two vectors (embeddings). The arrays must have equal length (enforced by precondition). The result is in the range \[-1, 1\], where 1 indicates identical direction, 0 indicates orthogonality, and -1 indicates opposite direction.

This function is pure. It performs no effects. It pairs with the `Inference.embed` operation to compare semantic similarity of text.

### 9.6.20 Regular Expressions

Four pure functions match a pattern against a string. The pattern language is the one this section states: it is regular, it is read over code points, a match costs time linear in the input for a fixed pattern, and a pattern outside it is refused with an `Err` this section states.

#### Characters and positions

The input, the pattern and the replacement are each a sequence of Unicode scalar values (*code points*), as every `String` is (Chapter 2, Section 2.2). A *position* is a boundary between two code points, or the start or the end of the string; positions are reported as byte offsets, as `string_index_of` reports them (Section 9.6.13).

#### The pattern language

```ebnf
pattern     = branch ("|" branch)*
branch      = piece+
piece       = atom quantifier?
atom        = LITERAL | "\" META | "." | class | shorthand
            | "^" | "$" | "\b" | "\B" | "(" pattern ")"
quantifier  = "*" | "+" | "?"
            | "{" COUNT "}" | "{" COUNT ",}" | "{" COUNT "," COUNT "}"
shorthand   = "\d" | "\D" | "\w" | "\W" | "\s" | "\S"
class       = "[" "^"? class_item+ "]"
class_item  = class_char ("-" class_char)? | shorthand
class_char  = CLASS_LITERAL | "\" CLASS_META
```

- `META` is one of the fourteen characters `\` `.` `^` `$` `|` `?` `*` `+` `(` `)` `[` `]` `{` `}`; `LITERAL` is any code point that is not one of them.
- `CLASS_META` is one of the five characters `\` `]` `[` `^` `-`; `CLASS_LITERAL` is any code point that is not one of them.
- `COUNT` is a decimal numeral of the digits `0`–`9` with no leading zero (`0` itself is written `0`).

Each construct has one spelling, so the grammar also refuses the spellings it does not list:

- A metacharacter that stands for itself is escaped, and only a metacharacter is escaped: outside a class the fourteen `META` characters, inside a class the five `CLASS_META` characters. Outside a class that includes a `]`, `{` or `}` that could only stand for itself. Inside a class it includes a `-`, `^` or `[` wherever it stands, the first and the last place included: `[\w.\-]` and not `[\w.-]`. `.`, `*`, `$`, `{` or `}` inside a class needs no escape and takes none.
- A character a Vera string can hold is written as itself. A line feed in a pattern is the line feed the string literal `"\n"` puts there; the pattern language has no `\n`, `\t`, `\x`, `\u` or `\N` escapes of its own.
- A repetition with a short form is written in it: `?` and not `{0,1}`, `*` and not `{0,}`, `+` and not `{1,}`, and `x` and not `x{1}`. `{n,n}` is written `{n}`. `{0}` and `{0,0}`, which match nothing, are refused.
- A pattern and each side of `|` hold at least one piece, and a group holds a pattern: the empty pattern, `a|`, `|a` and `()` are refused.
- A quantifier follows an atom that is not an assertion: `^*`, `\b+` and `a**` are refused.

The only group is the capturing group `( )`. There are no non-capturing, named or atomic groups, no lookahead or lookbehind, no backreferences, no lazy or possessive quantifiers, no flags and no Unicode property classes; each is refused with the sentence in the table of refusals below.

#### What each construct matches

A pattern *matches a span* of the input: a pair of positions, from one to another at or after it.

- A `LITERAL`, or `\` and a `META` character, matches one code point equal to that character. Matching is exact: there is no case folding, and `a` matches only U+0061.
- `.` matches one code point other than U+000A LINE FEED.
- A class matches one code point that is in the union of its items, or, after `^`, one code point that is not. A `class_char` is one code point; `x-y` is every code point whose scalar value lies between those of `x` and `y`, both included.
- The shorthands name their own sets, which are these and no others:
  - `\d` is the ten code points U+0030 to U+0039 (`0`–`9`).
  - `\w` is the sixty-three *word* code points: U+0030 to U+0039, U+0041 to U+005A (`A`–`Z`), U+0061 to U+007A (`a`–`z`) and U+005F (`_`).
  - `\s` is the six code points U+0009 (tab), U+000A (line feed), U+000B (line tabulation), U+000C (form feed), U+000D (carriage return) and U+0020 (space).
  - `\D`, `\W` and `\S` are every code point outside the set of their lower-case letter. Inside a class a shorthand contributes its set.
- `^` matches the empty span at the start of the input and nowhere else. `$` matches the empty span at the end of the input and nowhere else, so `a$` does not match `"a\n"`.
- `\b` matches the empty span at a position where exactly one of the code point before it and the code point after it is a word code point; the start and the end of the input count as having a non-word code point beyond them. `\B` matches the empty span at every other position.
- `xy` matches a span when `x` matches a first part of it and `y` the rest. `x|y` matches a span when `x` or `y` does.
- `x*` matches zero or more copies of `x` in sequence, `x+` one or more, `x?` zero or one, `x{n}` exactly `n`, `x{n,}` `n` or more, and `x{n,m}` from `n` to `m`.
- `(x)` matches what `x` matches, and *captures*: groups are numbered from 1 in the order their `(` appears in the pattern.

Every assertion reads the input around its position, whatever position a search starts from: `^` matches only at position 0, and `\b` reads the code point before the position.

#### Which match is chosen

Matching is **leftmost-first**. Of all the spans the pattern matches, the one chosen starts at the smallest position; of the ways the pattern matches a span starting there, the one chosen is the first in the pattern's *preference order*:

- In `x|y`, every way `x` matches comes before every way `y` matches.
- In `xy`, ways are ordered by `x`'s way first and, for the same way of `x`, by `y`'s.
- Repetition is greedy: more copies come before fewer. `x*` is ordered as `(x x*)|` with nothing after the bar, `x+` as `x x*`, `x?` as `x|` with nothing after the bar, `x{n}` as `n` copies of `x`, `x{n,}` as `n` copies followed by `x*`, and `x{n,m}` as `n` copies followed by `m − n` nested optional copies, `(x(x(...)?)?)?`.
- A copy of `x` beyond the ones a repetition requires that matches the empty span is not a way of matching. So `(a*)*` against `"b"` matches the empty span at position 0 with group 1 unset; `(a?|b)+` against `"b"` matches `"b"`, its first copy matching the empty span by `a?` and its second matching `b`; and `(a|b?){1,2}` against `"a"` matches `"a"` with group 1 `"a"`, since a second copy matching the empty span by `b?` is not a way. No pattern has infinitely many ways to match a span.

The chosen way gives each group its *value*: the span its last copy matched, or no value when the chosen way passes through the group no times. Group 0 is the whole span.

The definition states the result and does not prescribe a search. For an input of `n` bytes and a pattern whose counted repetitions, written out, have size `s`, matching takes time at most proportional to `(n + 1) × s × (d + 1)`, times the logarithm of `s × (d + 1)`, where `d` is the depth to which repetitions whose `x` can match the empty span are nested in the pattern (0 when there are none). Its working memory is proportional to `s × (d + 1)`.

Two functions need more than that:

- `regex_find_all` also holds the spans it has found so far, which are never more than `n + 1`. They can be more than it reports: over a run of `a` with a `b` after it, `a*b|a` finds each `a` alone until the `b` makes the whole input one span.
- `regex_replace` also reads its replacement once, whether or not the pattern matches, and builds its result. For a replacement of `r` bytes and a result of `t` bytes, this adds time and memory proportional to `n + r + t`. When the pattern matches, `t` is the length of the input outside the chosen span plus the length of the expanded replacement, in which each `\` and digit counts the whole of its group's value. So `t` can grow as the product of `n` and `r`.

The text that `regex_find` and `regex_find_all` return is at most `n` bytes.

For a fixed pattern the time matching takes is linear in the input. The bound is a product: a match can begin at every position, so a character of the input costs what the ways open at it cost. Over a run of letters `[a-z]+@` has two ways open at each, and `[a-z]{1,64}@` has 65. A pattern of `k` letters `a` has up to `k` open over a run of `a`, so a pattern as long as its input can take time proportional to the square of its length. Over a million letters `a`, on an Apple M4 Pro, the reference implementation's native target takes 0.6 s of processor time for `^(a+)+$` with a `b` after them, and 11 s for `[a-z]{1,64}@`.

#### Limits

Two limits bound how far a counted repetition writes its pattern out; a pattern that breaks one is refused before any input is read:

- A `COUNT` is at most 1000.
- A counted repetition's *weight* is its larger count, or its only count for `{n}` and `{n,}`; `*`, `+` and `?` weigh 1. The product of the weights of the repetitions around any atom, its own included, is at most 1000, so `(a{100}){10}` is accepted and `(a{100}){11}` is refused.

These bound `s` above by 1000 times the pattern's length. Nothing else in a pattern or an input is limited: groups nest to any depth, and an input of any length is read, while the module has memory for them.

#### The functions

<!-- vera:skip-parse category="FRAGMENT" reason="regex_match signature (no body)" -->
```vera
public fn regex_match(@String, @String -> @Result<Bool, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

`Ok(true)` when the pattern (second argument) matches a span of the input (first argument), anywhere in it, and `Ok(false)` otherwise.

<!-- vera:skip-parse category="FRAGMENT" reason="regex_find signature (no body)" -->
```vera
public fn regex_find(@String, @String -> @Result<Option<String>, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

`Ok(Some(s))`, `s` being the text of the chosen span, or `Ok(None)` when the pattern matches nowhere.

<!-- vera:skip-parse category="FRAGMENT" reason="regex_find_all signature (no body)" -->
```vera
public fn regex_find_all(@String, @String -> @Result<Array<String>, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

The text of each successive match, group 0, in order. A *search from* position `p` finds the chosen span among the spans that start at `p` or after it. The first search is from position 0. After a search finds the span from `s` to `e`, the next search is from `e` when the span is not empty, and from the position one code point after `e` when it is empty (the searching ends when `e` is the end of the input). A span is reported unless it is empty and starts where the span the previous search found ends. The searching also ends when a search finds no span. So `regex_find_all("aaa", "a*")` is `Ok(["aaa"])`, `regex_find_all("abc", "x*")` is four empty strings, `regex_find_all("baaa", "a*")` is `Ok(["", "aaa"])`, and an empty match advances by one code point, never by part of one.

<!-- vera:skip-parse category="FRAGMENT" reason="regex_replace signature (no body)" -->
```vera
public fn regex_replace(@String, @String, @String -> @Result<String, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

The input with its chosen span (the first match only) replaced by the replacement (third argument) expanded for that match, or the input unchanged when the pattern matches nowhere. The replacement's language is:

```ebnf
replacement = (R_LITERAL | "\\" | "\" DIGIT)*
```

`R_LITERAL` is any code point but `\`, and stands for itself; `\\` stands for one backslash; `\` and a digit `d` stands for group `d`'s value, `\0` for the whole span. A group with no value stands for the empty string. One digit is read, so `\10` is group 1 followed by `0`. A `$` is an ordinary character. The replacement is checked against the pattern whether or not the pattern matches the input.

#### Refusals

A call is checked in this order: the pattern, then the replacement. Each is read from left to right, and the refusal reported is the first the reading meets; a construct that is not closed is met where the reading reaches the end. Where one place in the reading meets two rows of the table, the higher row is reported, and where it meets one row at two bytes, the later byte is: of two groups that are not closed, the one opened last. `<n>` is the byte offset of the construct's first character, or, for an empty alternative, the offset at which its first piece would stand (1 in `()`, 2 in `a|`). `<c>` is the character, and `<q>` the quantifier or the counted form as written, whatever its digits; each is written into the sentence as it appears in the pattern.

| Pattern or replacement | `Err` |
|---|---|
| `(?`, whatever follows it, or nothing | `invalid regex: "(?" at byte <n> begins a group extension; the only group is "( )"` |
| `\` at the end of the pattern | `invalid regex: "\" at byte <n> ends the pattern` |
| `[` with no `]` | `invalid regex: "[" at byte <n> is not closed` |
| `(` with no `)` | `invalid regex: "(" at byte <n> is not closed` |
| `)` with no `(` | `invalid regex: ")" at byte <n> closes no group` |
| `[]` or `[^]` | `invalid regex: empty class at byte <n>` |
| an empty pattern, an empty side of `\|`, or `()` | `invalid regex: empty alternative at byte <n>` |
| a quantifier with nothing before it | `invalid regex: "<q>" at byte <n> has nothing to repeat` |
| a quantifier after a quantifier | `invalid regex: "<q>" at byte <n> repeats a repetition; there are no lazy or possessive quantifiers` |
| a quantifier after `^`, `$`, `\b` or `\B` | `invalid regex: "<q>" at byte <n> repeats an assertion` |
| `{` not followed by one of the three counted forms | `invalid regex: "{" at byte <n> begins no repetition; write "\{" for the character` |
| a `COUNT` with a leading zero | `invalid regex: count "<q>" at byte <n> has a leading zero` |
| a `COUNT` above 1000 | `invalid regex: count "<q>" at byte <n> is larger than 1000` |
| `{n,m}` with `m` less than `n` | `invalid regex: "<q>" at byte <n> has its larger count first` |
| `{0}` or `{0,0}` | `invalid regex: "<q>" at byte <n> matches nothing` |
| `{1}` or `{1,1}` | `invalid regex: "<q>" at byte <n> repeats once: write the atom alone` |
| `{0,1}`, `{0,}`, `{1,}` or `{n,n}` | `invalid regex: "<q>" at byte <n> is written "<short form>"`, the short form being `?`, `*`, `+` or `{n}` |
| nested repetitions weighing more than 1000, met at the quantifier that passes the limit; `<n>` is the first byte of the atom repeated most, the leftmost of equals (1 in `(a{100}){11}`) | `invalid regex: the repetitions around byte <n> repeat more than 1000 times together` |
| `\` and a digit `1`–`9` | `invalid regex: "\<c>" at byte <n> is a backreference, which a regular pattern cannot have` |
| `\` and an ASCII letter or `0` that is no escape where it stands (`\n`, `\p`, `\A`, `\x`, `[\b]`) | `invalid regex: "\<c>" at byte <n> is not an escape this pattern language has` |
| `\` and any other character that needs no escape where it stands (`\-`, `[\.]`, `\é`) | `invalid regex: "\<c>" at byte <n> escapes a character that needs no escape here: write "<c>"` |
| a shorthand as either end of a range, `[\d-z]` or `[a-\d]` | `invalid regex: "<c>" at byte <n> is a set and cannot end a range`, `<c>` being the shorthand |
| `x-y` with `y` before `x` | `invalid regex: range "<x>-<y>" at byte <n> runs backwards` |
| `[`, `^` (not first) or `-` (not between two `class_char`) unescaped inside a class | `invalid regex: "<c>" at byte <n> inside a class stands for itself only when escaped: write "\<c>"` |
| `]` or `}` unescaped outside a class | `invalid regex: "<c>" at byte <n> stands for itself only when escaped: write "\<c>"` |
| `\` at the end of a replacement | `invalid replacement: "\" at byte <n> ends the replacement` |
| `\` in a replacement followed by neither `\` nor a digit | `invalid replacement: "\<c>" at byte <n> is not "\\" or a group number` |
| `\` and a digit in a replacement naming a group the pattern lacks | `invalid replacement: "\<c>" at byte <n> names group <c>, which the pattern does not have` |

Each sentence is the whole `Err` string, and the four functions return no other `Err`. A call that needs more memory than the module can allocate stops the program as `heap_exhausted` (Chapter 12, Section 12.5.2), as any allocation does.

<!-- vera:skip-parse category="FRAGMENT" reason="let statements outside a function body, with their results in comments" -->
```vera
let @Result<Bool, String> = regex_match("hello123", "\\d+");
-- Ok(true)
let @Result<Option<String>, String> = regex_find("abc123def", "\\d+");
-- Ok(Some("123"))
let @Result<Array<String>, String> = regex_find_all("a1b2c3", "\\d");
-- Ok(["1", "2", "3"])
let @Result<String, String> = regex_replace("2024-01-15", "(\\d+)-(\\d+)-(\\d+)", "\\3/\\2/\\1");
-- Ok("15/01/2024")
let @Result<Bool, String> = regex_match("a", "(?i)a");
-- Err("invalid regex: \"(?\" at byte 0 begins a group extension; the only group is \"( )\"")
```

### 9.6.21 Array Utilities

Vera provides seven additional array combinators beyond `array_map` / `array_filter` / `array_fold`. All are implemented as iterative WASM loops with O(1) shadow-stack depth, mirroring the architecture established by [#480](https://github.com/aallan/vera/issues/480). None require ability dispatch on the polymorphic element type; `array_sort`, `array_contains`, and `array_index_of` (which would need to invoke `compare<T>` / `eq<T>` from inside the loop) are not implemented.

<!-- vera:skip-parse category="FRAGMENT" reason="array_mapi signature (no body)" -->
```vera
public forall<A, B> fn array_mapi(@Array<A>, fn(A, Nat -> B) effects(pure) -> @Array<B>)
  requires(true) ensures(true) effects(pure)
```

`array_mapi` maps a function over the array, passing each element along with its zero-based position as the second argument. Same return shape as `array_map`; the index is provided so the caller can avoid the recursive-accumulator-with-index pattern that is a leading source of De Bruijn indexing mistakes. Matches `mapi` from OCaml's `List`, `enumerate().map()` from Rust, and `arr.map((x, i) => ...)` from JavaScript.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_mapi calls with their results in comments" -->
```vera
array_mapi([10, 20, 30], fn(@Int, @Nat -> @Int) effects(pure) {
  @Int.0 + @Nat.0
})
-- [10, 21, 32]
```

<!-- vera:skip-parse category="FRAGMENT" reason="array_reverse signature (no body)" -->
```vera
public forall<T> fn array_reverse(@Array<T> -> @Array<T>)
  requires(true) ensures(true) effects(pure)
```

`array_reverse` returns a new array with the elements in reverse order. Length and element values are preserved. Single-pass O(n).

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_reverse calls with their results in comments" -->
```vera
array_reverse([1, 2, 3, 4, 5])  -- [5, 4, 3, 2, 1]
```

<!-- vera:skip-parse category="FRAGMENT" reason="array_find signature (no body)" -->
```vera
public forall<T> fn array_find(@Array<T>, fn(T -> Bool) effects(pure) -> @Option<T>)
  requires(true) ensures(true) effects(pure)
```

`array_find` returns `Some(x)` for the first element where the predicate is `true`, or `None` if no element matches. It short-circuits on the first match. The predicate is not invoked for elements past the match.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_find calls with their results in comments" -->
```vera
array_find([1, 3, 5, 7, 9], fn(@Int -> @Bool) effects(pure) { @Int.0 > 4 })
-- Some(5)
```

<!-- vera:skip-parse category="FRAGMENT" reason="array_any + array_all signatures (no body)" -->
```vera
public forall<T> fn array_any(@Array<T>, fn(T -> Bool) effects(pure) -> @Bool)
  requires(true) ensures(true) effects(pure)

public forall<T> fn array_all(@Array<T>, fn(T -> Bool) effects(pure) -> @Bool)
  requires(true) ensures(true) effects(pure)
```

`array_any` returns `true` if at least one element satisfies the predicate, `false` otherwise. `array_all` returns `true` only when every element satisfies the predicate. Both short-circuit: `array_any` exits on the first true result, `array_all` exits on the first false. Empty-array convention follows the standard mathematical reading: `array_any([], _) == false` (no element to satisfy), `array_all([], _) == true` (vacuously true).

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_any, array_all calls with their results in comments" -->
```vera
array_any([1, 2, 3], fn(@Int -> @Bool) effects(pure) { @Int.0 > 2 })  -- true
array_all([1, 2, 3], fn(@Int -> @Bool) effects(pure) { @Int.0 > 0 })  -- true
array_all([1, 2, 3], fn(@Int -> @Bool) effects(pure) { @Int.0 > 2 })  -- false
```

<!-- vera:skip-parse category="FRAGMENT" reason="array_flatten signature (no body)" -->
```vera
public forall<T> fn array_flatten(@Array<Array<T>> -> @Array<T>)
  requires(true) ensures(true) effects(pure)
```

`array_flatten` concatenates one level of nested arrays. Two-pass: the first pass sums the inner lengths to size the destination, the second pass copies each inner array contiguously. Empty inner arrays are skipped without overhead.

<!-- vera:skip-parse category="FRAGMENT" reason="bare array_flatten calls with their results in comments" -->
```vera
array_flatten([[1, 2], [3, 4], [5, 6]])  -- [1, 2, 3, 4, 5, 6]
array_flatten([[1, 2], [], [3]])         -- [1, 2, 3]
```

<!-- vera:skip-parse category="FRAGMENT" reason="array_sort_by signature (no body)" -->
```vera
public forall<T> fn array_sort_by(@Array<T>, fn(T, T -> Ordering) effects(pure) -> @Array<T>)
  requires(true) ensures(true) effects(pure)
```

`array_sort_by` returns a new array sorted using a caller-supplied comparator. The comparator receives two elements and returns an `@Ordering` value (`Less`, `Equal`, or `Greater`); the convention `cmp(a, b) == Less when a < b` produces ascending order. The implementation is insertion sort: stable, O(n²) worst-case, suited to the small-to-medium arrays Vera programs typically handle. `array_sort<T> where Ord<T>`, which would infer the comparator from the element type's `Ord` ability rather than take it explicitly, is not implemented.

<!-- vera:skip-parse category="FRAGMENT" reason="a bare array_sort_by call with its result in a comment" -->
```vera
array_sort_by(
  [3, 1, 4, 1, 5, 9, 2, 6],
  fn(@Int, @Int -> @Ordering) effects(pure) {
    if @Int.1 < @Int.0 then { Less } else {
      if @Int.1 > @Int.0 then { Greater } else { Equal }
    }
  }
)
-- [1, 1, 2, 3, 4, 5, 6, 9]
```

**Verification:** all seven utilities have signatures verifiable by the type checker; their bodies fall to Tier 3 (runtime) verification, but for two distinct reasons.

The callback-based combinators (`array_mapi`, `array_find`, `array_any`, `array_all`, and `array_sort_by`) are Tier 3 because their semantics iterate a user-supplied closure whose effects, returns, and termination behaviour are not statically modelled in the verifier's encoding. This category cannot move to Tier 1 without a substantial extension to the SMT translation that reasons about higher-order functions.

`array_reverse` and `array_flatten` are Tier 3 for a different and narrower reason: they have no closure callback at all and their behaviour is entirely structural (length-preserving / length-summing respectively). They could in principle support stronger Tier 1 contracts such as `ensures(array_length(@result) == array_length(@input))` for `array_reverse` or `ensures(array_length(@result) == sum_inner_lengths(@input))` for `array_flatten`. The underlying SMT encoding for those properties is not implemented; with it, both functions become candidates for Tier 1 promotion without any change to their signatures.

### 9.6.22 String Utilities and Character Classification

Vera provides nine additional string utilities, six string classifiers and `string_capitalize`. None is a host function, so each gives one answer on every target. `string_lines`, `string_pad_start` and `string_pad_end` are inline WAT; the rest are library functions written in Vera (Section 9.1.2, the files `string` and `unicode`), as `string_strip`, `string_upper` and `string_lower` (Section 9.6.14) are. A call reaches a host import only to report a trap (Chapter 11, Section 11.8.5): an allocation no heap can hold signals `heap_exhausted` through `vera.trap`, and a call of `string_pad_start` or `string_pad_end` outside its declared precondition reports through `vera.contract_fail`.

**Unicode.** What a character is, its class, its case and where a grapheme cluster ends are read from the Unicode Character Database, in the one version every function of the language reads, on every target and whatever the host's own tables say. A later version is a change of the language, made in a release. No function normalises: `"é"` written as one character and as `e` and U+0301 are two strings, and each function answers for the characters it is given. No function reads a locale. Positions and lengths stay byte offsets (Section 9.6.13).

<!-- render_lists:begin unicode-version -->
The version is Unicode 18.0.0.
<!-- render_lists:end unicode-version -->

The formats this chapter defines name their own characters, and do not follow these properties: the parsing functions (Section 9.6.15), `decimal_from_string` (Section 9.7.2), JSON (Section 9.7.1), HTML (Section 9.7.4), Markdown (Section 9.7.3) and the regular expressions. HTML's names are compared by their ASCII letters alone.

#### String splits: bridges to the array combinators

<!-- vera:skip-parse category="FRAGMENT" reason="string_chars/lines/words/graphemes signatures (no bodies)" -->
```vera
public fn string_chars(@String -> @Array<String>)
  requires(true) ensures(true) effects(pure)

public fn string_lines(@String -> @Array<String>)
  requires(true) ensures(true) effects(pure)

public fn string_words(@String -> @Array<String>)
  requires(true) ensures(true) effects(pure)

public fn string_graphemes(@String -> @Array<String>)
  requires(true) ensures(true) effects(pure)
```

`string_chars` returns one string per character of the input, in order: the input cut at every character boundary (§9.6.13), so each element is one character: one code point, one to four bytes, not a grapheme cluster (`string_graphemes`, below). It is written in Vera in the standard library, by `string_is_char_boundary`, and its elements joined give the input back. This is the canonical bridge from string to array: combine with `array_map`, `array_filter`, `array_fold`, etc. to thread per-character logic through the array combinators. For the bytes of a string, use `string_to_bytes` (§9.6.11).

`string_lines` splits on `\n`, `\r\n`, and `\r` line terminators, and on nothing else. A trailing line terminator does **not** produce an empty trailing segment, as in Python's `str.splitlines()`, which splits at eight further characters.

`string_words` splits on runs of white space, the characters `string_is_whitespace` tests, and discards empty segments, as Python's `str.split()` with no arguments does. (Python's also splits at U+001C to U+001F, which are not `White_Space`.) `string_words("  ")` returns the empty array.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_chars, string_lines, string_words calls with their results in comments" -->
```vera
string_chars("abc")           -- ["a", "b", "c"]
string_chars("hé€")           -- ["h", "é", "€"]
string_lines("a\nb\r\nc\rd")  -- ["a", "b", "c", "d"]
string_lines("a\n")           -- ["a"]      -- not ["a", ""]
string_words("  foo  bar ")   -- ["foo", "bar"]
string_words("   ")           -- []
```

`string_graphemes` cuts its input into extended grapheme clusters, what a reader takes for one character, by the rules of Unicode Standard Annex #29 without tailoring. Its elements joined give the input back, and each holds one character or more. The empty string gives the empty array. Between two neighbouring characters there is no boundary when one of these rules, tried in order, says so; the first that applies decides, and where none does there is a boundary:

| Rule | Between | |
|---|---|---|
| GB3 | `CR` and `LF` | no boundary |
| GB4, GB5 | after, or before, a `Control`, `CR` or `LF` | boundary |
| GB6 | `L` and one of `L`, `V`, `LV`, `LVT` | no boundary |
| GB7 | `LV` or `V`, and `V` or `T` | no boundary |
| GB8 | `LVT` or `T`, and `T` | no boundary |
| GB9, GB9a | before an `Extend`, a `ZWJ` or a `SpacingMark` | no boundary |
| GB9b | after a `Prepend` | no boundary |
| GB9c | before a character whose `Indic_Conjunct_Break` is `Consonant`, when a `Linker` stands before it with nothing but `Extend`s of that property between them | no boundary |
| GB11 | `ZWJ` and an `Extended_Pictographic`, when another stands before the `ZWJ` with nothing but `Extend`s between them | no boundary |
| GB12, GB13 | two `Regional_Indicator`s, when the number of them that stand together before the second is odd | no boundary |

The names are values of the property `Grapheme_Cluster_Break` where the row names no other.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_words, string_chars and string_graphemes calls with their results in comments" -->
```vera
string_words("a\u{A0}b\u{3000}c")   -- ["a", "b", "c"]
array_length(string_chars("e\u{301}"))       -- 2
array_length(string_graphemes("e\u{301}"))   -- 1
array_length(string_graphemes("👩‍👩‍👧🇬🇧"))      -- 2
string_graphemes("a\r\nb")          -- ["a", "\r\n", "b"]
```

`string_chars` and `string_reverse` work by character. To reverse what a reader sees, reverse the clusters: `string_join(array_reverse(string_graphemes(s)), "")`.

All four return a fresh `@Array<String>` whose elements are each independently allocated and copied. (The implementation does not share a backing buffer between elements: the GC mark phase rejects interior pointers (see `_emit_gc_collect` in `vera/codegen/assembly.py`), so a shared-buffer scheme cannot keep the elements rooted across a collection triggered after the function returns.)

#### String transformations

<!-- vera:skip-parse category="FRAGMENT" reason="string_reverse/trim_start/trim_end signatures (no body, #470)" -->
```vera
public fn string_reverse(@String -> @String)
  requires(true) ensures(true) effects(pure)

public fn string_trim_start(@String -> @String)
  requires(true) ensures(true) effects(pure)

public fn string_trim_end(@String -> @String)
  requires(true) ensures(true) effects(pure)
```

`string_reverse` reverses the order of the input's characters, each character's bytes kept in their order: `string_join(array_reverse(string_chars(s)), "")`, written so in the standard library. The empty string round-trips.

`string_trim_start` strips leading white space, the characters `string_is_whitespace` tests; `string_trim_end` strips trailing white space. Each preserves the opposite end exactly. An input of white space alone returns the empty string.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_reverse, string_trim_start, string_trim_end calls with their results in comments" -->
```vera
string_reverse("hello")       -- "olleh"
string_reverse("hé€")         -- "€éh"
string_trim_start("  hi  ")   -- "hi  "
string_trim_end("  hi  ")     -- "  hi"
```

#### Padding

<!-- vera:skip-parse category="FRAGMENT" reason="string_pad_start/pad_end signatures with their declared precondition (no body, #470)" -->
```vera
public fn string_pad_start(@String, @Nat, @String -> @String)
  requires(string_length(@String.0) == 1 && @Nat.0 < 2147483648) ensures(true) effects(pure)

public fn string_pad_end(@String, @Nat, @String -> @String)
  requires(string_length(@String.0) == 1 && @Nat.0 < 2147483648) ensures(true) effects(pure)
```

`string_pad_start(s, n, fill)` returns `s` left-padded with `fill` so the result has length at least `n` bytes. `string_pad_end(s, n, fill)` pads on the right. The fill is one ASCII character:

- If `string_length(s) >= n` the input is returned unchanged.
- Otherwise the result is `s` and `n - string_length(s)` copies of `fill`, exactly `n` bytes.

`string_length` counts bytes, and a string of one byte that is UTF-8 (§2.2) is one ASCII character, so `string_length(fill) == 1` admits the ASCII characters and nothing else: a fill of two characters, an empty fill and a fill of one character of two or more bytes are refused. A pad allocates `n` bytes, and an allocation of 2^31 bytes or more is one no heap can hold (Chapter 12, Section 12.5.2), so each function also requires `n < 2^31`. The precondition is obligated at each call like a `requires` (§6.4.2, §6.4.3): proved for a known one-character `fill` (§6.4.2) and an `n` bounded below 2^31, `E501` where it may not hold (a known `fill` of any other length, as `"ab"`, `""` or `"é"`; `string_pad_start("a", 4294967298, "x")`; a parameter `n` nothing bounds), and checked at run time (`E532`) where the verifier cannot decide it. The verifier does not state the length of a string it does not know, so such a `fill` is checked when the call runs (`E532`), even where the caller's `requires` or an `if` bounds it. The clause is compiled into every call as it is written (§6.4.2), so no `n` is reduced modulo 2^32; a call outside it stops with a contract violation naming the built-in (Section 11.8.5).

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_pad_start, string_pad_end calls with their results in comments" -->
```vera
string_pad_start("7", 5, "0")     -- "00007"
string_pad_end("ok", 8, ".")      -- "ok......"
string_pad_start("hello", 3, "*") -- "hello"
string_pad_start("x", 7, "ab")    -- refused: two characters (E501)
string_pad_start("x", 7, "")      -- refused: no character (E501)
string_pad_start("x", 7, "é")     -- refused: a character of two bytes (E501)
```

#### Capitalization

<!-- vera:skip-parse category="FRAGMENT" reason="string_capitalize signature (no body)" -->
```vera
public fn string_capitalize(@String -> @String)
  requires(true) ensures(true) effects(pure)
```

`string_capitalize` returns its input with the first character replaced by its title case and every other character by its lower case. The title case of a character is its full `Titlecase_Mapping`, which is its upper case for all but a few: `ǆ` is `ǅ`, `ß` is `Ss`, and a Georgian letter is itself. The lower case is `string_lower`'s, each `Σ` read in the whole string. The empty string is returned empty.

<!-- vera:skip-parse category="FRAGMENT" reason="bare string_capitalize calls with their results in comments" -->
```vera
string_capitalize("alice")    -- "Alice"
string_capitalize("aBC dEF")  -- "Abc def"
string_capitalize("5XYZ")     -- "5xyz"
string_capitalize("éCOLE")    -- "École"
string_capitalize("ΑΣ")       -- "Ας"
string_capitalize("")         -- ""
```

For whole-string case conversion, see `string_upper` and `string_lower` in Section 9.6.14.

#### Character classifiers

<!-- vera:skip-parse category="FRAGMENT" reason="string_is_digit/alpha/... signatures (no body)" -->
```vera
public fn string_is_digit(@String -> @Bool)         requires(true) ensures(true) effects(pure)
public fn string_is_alpha(@String -> @Bool)         requires(true) ensures(true) effects(pure)
public fn string_is_alphanumeric(@String -> @Bool)  requires(true) ensures(true) effects(pure)
public fn string_is_whitespace(@String -> @Bool)    requires(true) ensures(true) effects(pure)
public fn string_is_upper(@String -> @Bool)         requires(true) ensures(true) effects(pure)
public fn string_is_lower(@String -> @Bool)         requires(true) ensures(true) effects(pure)
```

Each classifier reads **every character** of the input string and returns a `@Bool`. The first four are true when the string is non-empty and every character is in the class, which is a property of the Unicode Character Database:

| Predicate | True when every character has |
|---|---|
| `string_is_digit` | the general category `Nd`, a decimal digit of any script |
| `string_is_alpha` | the property `Alphabetic` |
| `string_is_alphanumeric` | the property `Alphabetic` or the general category `Nd` |
| `string_is_whitespace` | the property `White_Space` |

`string_is_upper` is true when the string holds at least one character with the property `Uppercase`, and none that is `Lowercase` or a title-case letter (general category `Lt`); every other character is ignored, so `string_is_upper("A1")` is true. `string_is_lower` is true when it holds at least one with the property `Lowercase`, and none that is `Uppercase` or title-case. Every classifier returns `false` for the empty string. Of ASCII, the digits are `0` to `9`, the letters `A` to `Z` and `a` to `z`, and the white space tab, `\n`, `\v`, `\f`, `\r` and space.

Three things a program must not take from these:

- `string_is_digit(s)` does not promise that `parse_nat(s)` succeeds. The parsing functions read `0` to `9` alone, and `string_is_digit("٣")` is true. Decide by the parse.
- A combining accent is not `Alphabetic`, so `string_is_alpha("e\u{301}")` is false where `string_is_alpha("é")` is true.
- Having a case is not having a mapping. `ª` is `Lowercase` and has no upper case, so `string_is_upper(string_upper("ª"))` is false.

<!-- vera:skip-parse category="FRAGMENT" reason="bare classifier calls with their results in comments" -->
```vera
string_is_digit("2025")      -- true
string_is_digit("٢٠٢٥")      -- true
string_is_digit("½")         -- false
string_is_digit("1abc")      -- false
string_is_digit("")          -- false
string_is_alpha("Straße")    -- true
string_is_alpha("A9")        -- false
string_is_upper("A1")        -- true
string_is_upper("ÉA")        -- true
string_is_upper("Ab")        -- false
string_is_whitespace(" \t\u{A0}")  -- true
string_is_whitespace("\u{200B}")  -- false
```

**Laws of the case mappings.** `string_upper` and `string_lower` are each idempotent. `string_upper(string_concat(a, b))` is `string_concat(string_upper(a), string_upper(b))`; for `string_lower` that fails where a `Σ` meets the join. Neither undoes the other, and neither compares text without regard to case: `string_lower("ß")` and `string_lower("SS")` differ.

**Cost.** Each function of the file `unicode` takes time proportional to the length of its input and calls itself only in tail position, so no input's length grows the stack. ASCII text reads no table. A program that calls none of them carries none of their code or tables, and a program that calls one carries that one's.

**Verification:** `string_lines` and the pads fall to Tier 3 (runtime) verification because the SMT encoding does not model byte-level string operations; the library functions are verified as the library is (Section 9.1.2), and a program reads each through its signature. The verifier evaluates none of them on a literal, so `string_upper("a") == "A"` is checked at run time. All but `string_pad_start` and `string_pad_end` declare `requires(true)` and `ensures(true)`: those contracts are total, so Tier 3 reduces to runtime trap-freedom, and every input is accepted. `string_pad_start` and `string_pad_end` declare a precondition, a `fill` of one ASCII character and `n < 2^31`, which is obligated at each call and checked when the call runs (see Padding above); an input outside it is refused.

### 9.6.23 JSON Typed Accessors

Vera provides eleven additional JSON accessor functions that eliminate the two-level pattern-match boilerplate (`match option ... { Some(@Json) -> match @Json.0 { JNumber(@Float64) -> ... } }`) that every JSON API consumer would otherwise write.

Unlike the rest of the chapter-9 built-ins, these are **pure-Vera prelude functions**, not WASM translators: they are written in the library's `json` file (Section 9.1.2), alongside the `json_get` / `json_keys` / `json_type` functions. There are no new host imports and no dedicated WASM translator paths; an accessor is compiled as an ordinary WASM function (via the standard AST-to-WAT pipeline) when the program reaches it (Section 9.1.2), with the library functions it calls, and a module that reaches none of the eleven accessors holds none of them.

#### Layer 1: type-coercion accessors

<!-- vera:skip-parse category="FRAGMENT" reason="json_as_* Layer-1 signatures (no body, #366)" -->
```vera
private fn json_as_string(@Json -> @Option<String>)
  requires(true) ensures(true) effects(pure)

private fn json_as_number(@Json -> @Option<Float64>)
  requires(true) ensures(true) effects(pure)

private fn json_as_bool(@Json -> @Option<Bool>)
  requires(true) ensures(true) effects(pure)

private fn json_as_int(@Json -> @Option<Int>)
  requires(true)
  ensures(match @Json.0 { JNumber(@Float64) -> @Float64.0 % 1.0 == 0.0 && @Float64.0 >= -9223372036854776000.0 && @Float64.0 < 9223372036854776000.0, _ -> false } == match @Option<Int>.result { Some(@Int) -> true, None -> false })
  ensures(match @Option<Int>.result { Some(@Int) -> match @Json.0 { JNumber(@Float64) -> @Int.0 == float_to_int(@Float64.0), _ -> false }, None -> true })
  effects(pure)

private fn json_as_array(@Json -> @Option<Array<Json>>)
  requires(true) ensures(true) effects(pure)

private fn json_as_object(@Json -> @Option<Map<String, Json>>)
  requires(true) ensures(true) effects(pure)
```

Each `json_as_*` but `json_as_int` returns `Some(value)` when the Json's constructor matches the requested type, `None` otherwise. `JNull` matches none of them.

`json_as_int` gives `Some(n)` exactly when the JSON value is a number equal to the `Int` `n`, and `None` otherwise. It never traps and never converts: no clamp, no truncation, no NaN to 0. So `json_as_int` and `json_as_number` both return `Some` for `JNumber(42.0)`, and only `json_as_number` does for `JNumber(42.7)`. The rule is `json_as_int`'s postcondition, above, and it has two parts:

- **Whole.** `f % 1.0 == 0.0`. A number with a fractional part gives `None`. A program that wants the fraction dropped writes the conversion, `json_as_number` and then `float_to_int`. `float_to_int` traps on a number outside the range of `Int` (Section 9.6.11), so where a document may hold one, the program tests the number or clamps it first. The number is the `Float64`, not its spelling in a document, so `42`, `42.0` and `4.2e1` all give `Some(42)`. Every finite `Float64` of magnitude `2^52` or more is whole, and `-0.0` gives `Some(0)`.
- **In range.** `-2^63 <= f < 2^63`, the closed-open range of `Int`. The contract writes `2^63` as `9223372036854776000.0`, the shortest decimal that reads as it. The range is asymmetric because `Int` holds `-2^63` and not `2^63`, so `json_as_int(JNumber(-9223372036854775808.0))` is `Some(-9223372036854775808)` and `json_as_int(JNumber(9223372036854775808.0))` is `None`.

NaN and the infinities equal no `Int`, so the rule gives `None` for each. A `JNumber` is finite by its type (Section 9.7.1), so none of them reaches an accessor.

`None` means either that the value is not a number or that no `Int` equals it. A program that must tell these apart matches on the JSON value first. A JSON number is a `Float64`, so an integer above `2^53` in JSON text is rounded to the nearest `Float64` when the text is parsed, before `json_as_int` reads it: `9007199254740993` is read as `Some(9007199254740992)`.

<!-- vera:skip-parse category="FRAGMENT" reason="bare json_as_string, json_as_int calls with their results in comments" -->
```vera
json_as_string(JString("hi"))              -- Some("hi")
json_as_string(JNumber(1.0))               -- None
json_as_int(JNumber(42.0))                 -- Some(42)
json_as_int(JNumber(42.7))                 -- None       -- a fractional part
json_as_int(JNumber(-3.9))                 -- None
json_as_int(JNumber(10000000000000000000.0)) -- None     -- above the Int range
```

#### Layer 2: compound field accessors

<!-- vera:skip-parse category="FRAGMENT" reason="json_get_* Layer-2 signatures (no body, #366)" -->
```vera
private fn json_get_string(@Json, @String -> @Option<String>)
  requires(true) ensures(true) effects(pure)

private fn json_get_number(@Json, @String -> @Option<Float64>)
  requires(true) ensures(true) effects(pure)

private fn json_get_bool(@Json, @String -> @Option<Bool>)
  requires(true) ensures(true) effects(pure)

private fn json_get_int(@Json, @String -> @Option<Int>)
  requires(true) ensures(true) effects(pure)

private fn json_get_array(@Json, @String -> @Option<Array<Json>>)
  requires(true) ensures(true) effects(pure)
```

Each `json_get_X(j, key)` is definitionally equivalent to chaining `json_get(j, key)` with the matching `json_as_X` coercion: it returns `None` both when the field is missing and when the field is present but `json_as_X` returns `None` for it. That is a field of the wrong type and, for `json_get_int`, a number that is not a whole number an `Int` holds. This shape puts field lookup and type coercion in one call.

There is no `json_get_object`. Chained field access is handled by `json_get` returning `Option<Json>`, then letting the caller recurse.

<!-- vera:skip-parse category="FRAGMENT" reason="bare json_get_string, json_get_int, json_get_bool calls with their results in comments" -->
```vera
-- Assume parsed: {"name":"Alice","age":30,"active":true,"tags":[1,2,3],"score":82.5}
json_get_string(obj, "name")               -- Some("Alice")
json_get_int(obj, "age")                   -- Some(30)
json_get_bool(obj, "active")               -- Some(true)
json_get_array(obj, "tags")                -- Some([JNumber(1), ...])
json_get_int(obj, "nope")                  -- None (missing)
json_get_int(obj, "name")                  -- None (wrong type)
json_get_int(obj, "score")                 -- None (a fractional part)
json_get_number(obj, "score")              -- Some(82.5)
```

**Verification:** the SMT encoding does not model the `Json` ADT match expressions or `Map<String, Json>` operations, so the bodies fall to Tier 3 runtime verification. So do `json_as_int`'s two postconditions, which are checked when it returns; every other contract here is `true` and is proved.

## 9.7 Built-in Types

### 9.7.1 Json

`Json` is a standard library ADT for structured data interchange.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data Json {
  JNull,
  JBool(Bool),
  JNumber({ @Float64 | !float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0) }),
  JString(String),
  JArray(Array<Json>),
  JObject(Map<String, Json>)
}
```

The `Json` type is provided by the standard prelude, so no explicit `data` declaration is required. JSON values are constructed with the six variant constructors and destructured via `match`.

A JSON number is finite: RFC 8259 §6 has no NaN and no infinity, so `JNumber`'s field is a refinement of `Float64` (Chapter 2, Section 2.6) that excludes them, and this declaration is the one place the rule is written. A construction is checked as any refined constructor field is (Chapter 2, Sections 2.6.4 and 2.6.5): `vera verify` proves it, or refuses it with E505 at the construction when the value may not be finite, or leaves it to a run-time check that stops the program with a refinement violation. A literal such as `JNumber(1.5)` needs nothing. A computed value needs a guard or a precondition:

<!-- vera:skip-parse category="FRAGMENT" reason="a bare if expression showing the guard a computed JNumber needs" -->
```vera
if float_is_nan(@Float64.0) || float_is_infinite(@Float64.0) then { JNull } else { JNumber(@Float64.0) }
```

A `JNumber` therefore never holds a NaN or an infinity, and every function over `Json` may rely on it.

**Parsing and serialization:**

<!-- render_lists:begin signatures-json-parse -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `json_parse(s)` | `String -> Result<Json, String>` | Parse JSON text; `Err` outside the accepted domain below |
| `json_stringify(j)` | `Json -> String` | Serialize a Json value to its canonical JSON string |
<!-- render_lists:end signatures-json-parse -->

`json_parse` and `json_stringify` are Vera source in the standard library's `json` file, compiled into a module that calls them (Section 9.1.2), as the accessors below are. No host parses or prints JSON for a Vera program, so every runtime runs the same code and gives the same result for the same input, byte for byte (§12.9.3). The rules below decide every behaviour of the two functions; where RFC 8259 leaves a choice to the implementation, the rule names the choice.

**`json_parse`'s grammar.** `json_parse` reads exactly the text RFC 8259 §2 to §7 generates, and nothing else. Of that text it accepts what decodes to a value under the next rules, which refuse two things the grammar generates: a number that overflows `Float64` and a lone surrogate escape.

- **A document is one value,** of any of the six kinds (an RFC 8259 text may be a scalar), with optional whitespace before and after it, and nothing after that. An empty text, or one of whitespace alone, is refused.
- **Whitespace** is the four RFC 8259 characters: space, horizontal tab, line feed and carriage return. A byte order mark is not whitespace and is refused: RFC 8259 §8.1 lets a parser ignore one, and ECMA-404 and Python's `json` refuse it, which is the stricter reading.
- **Literals** are `true`, `false` and `null`, in lower case.
- **Numbers** follow RFC 8259 §6: an optional `-`, then `0` or a digit 1 to 9 followed by digits, then an optional fraction (`.` and at least one digit), then an optional exponent (`e` or `E`, an optional sign, and at least one digit). A leading `+`, a leading zero before another digit (`01`), a bare `-`, a `.` with no digit after it, and an exponent with no digit are refused. So are the JavaScript constants `NaN`, `Infinity` and `-Infinity`, which RFC 8259 does not have; they get their own sentence below.
- **Strings** are enclosed in `"`. A character U+0000 to U+001F written raw inside one is refused (RFC 8259 §7); U+007F and every character above U+001F may be written raw. The escapes are `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t` and `\u` with exactly four hexadecimal digits in either case. Any other character after a backslash is refused.
- **Arrays and objects** separate their elements and members with `,`, and a key from its value with `:`. A key is a string. A trailing comma, a missing comma or colon, and a comment are refused.

**`json_parse`'s values.**

- **A number** decodes to the `Float64` nearest the decimal value it writes, ties to even, by `parse_float64` (§9.6.15), which reads every digit of the text and an exponent of any length. `-0` and `-0.0` decode to negative zero; `0e999` decodes to zero; a number whose magnitude is at most `2^-1075`, half the smallest subnormal, decodes to a zero of its sign, the half-way value itself going to zero as a tie goes to even (`1e-999` and `2e-324` are `0`). A smaller magnitude than the smallest subnormal is not always zero: `4e-324` decodes to the smallest subnormal, `5e-324`. A number whose nearest `Float64` is infinite, written with an exponent (`1e999`) or as plain digits (a `1` followed by 309 zeros or by 5,000), is refused: RFC 8259 §6 lets an implementation set limits on the range of numbers it accepts, and Vera's accepted range is the finite `Float64` values, which is exactly what `json_stringify` can write back. The bound is the point where the nearest `Float64` becomes infinite, so a magnitude above the largest finite double that still rounds to it is accepted. This is the same decision the compiler makes for a float literal in source (§2.2).
- **A string** decodes to the `String` its characters and escapes write. A high surrogate escape (`\uD800` to `\uDBFF`) followed at once by a low surrogate escape (`\uDC00` to `\uDFFF`) is one character, the astral scalar value the pair encodes. A surrogate escape in any other position (a high one not followed by a low one, a low one on its own, a pair in the wrong order) is a lone surrogate and is refused: a Vera `String` is a sequence of Unicode scalar values, and the alternatives are substituting U+FFFD, which silently yields a value the text did not encode, and admitting strings the rest of the language cannot represent (§0.2.6). `\u0000` is an ordinary character and is accepted.
- **An object** decodes to a `Map<String, Json>` whose members are in the order their keys first appear in the text (Section 9.4.3). RFC 8259 §4 leaves a repeated key's meaning to the implementation; `json_parse` gives the key its **last** value, at the position of its **first** appearance, so `{"a":1,"b":2,"a":3}` decodes as `{"a":3,"b":2}` would. This is Python `json`'s rule and ECMAScript `JSON.parse`'s, and the rule `map_insert` follows for a key already present.
- **Nesting** is bounded only by the heap. A document of any depth that fits in memory parses, and one that does not stops the program with `heap_exhausted` (Chapter 12, Section 12.5.2); the parser keeps the containers still open in a list on the heap, so depth costs no call stack.

**`json_parse`'s refusals.** A text outside the grammar, or one that decodes outside the values above, produces `Err` and no value. The text is read from its first byte, and the `Err` describes the first byte at which it cannot be read on, so a document with two faults reports the earlier one. Each message is one of the sentences below, with *N* the byte offset counted from 0, and is the same on every runtime:

| The text | The `Err` message |
|---|---|
| A value is required and the byte at *N* cannot begin one, or the text ends at *N* | `json_parse: expected a value at byte N` |
| A literal is misspelled or cut short: *N* is its first byte that differs from `true`, `false` or `null` | `json_parse: invalid literal at byte N` |
| A number breaks the grammar: *N* is the byte where a digit is required, or a digit after a leading zero | `json_parse: invalid number at byte N` |
| A raw character U+0000 to U+001F at *N* inside a string | `json_parse: control character in a string at byte N` |
| The text ends inside a string; *N* is the text's length | `json_parse: the text ends inside a string at byte N` |
| An escape is not one of the nine forms, or its four hexadecimal digits are not there: *N* is its backslash | `json_parse: invalid escape at byte N` |
| An array element is followed at *N* by neither `,` nor `]` | `json_parse: expected ',' or ']' at byte N` |
| An object member is followed at *N* by neither `,` nor `}` | `json_parse: expected ',' or '}' at byte N` |
| A key is required and the byte at *N* is not `"` | `json_parse: expected a string key at byte N` |
| A key is followed at *N* by something other than `:` | `json_parse: expected ':' at byte N` |
| The value ends, and the byte at *N* is not whitespace | `json_parse: unexpected text after the value at byte N` |
| `NaN`, `Infinity` or `-Infinity` begins at *N* | `json_parse: NaN at byte N is not valid JSON — RFC 8259 has no NaN or Infinity.  json_parse accepts RFC 8259 text only, not the JavaScript constants: quote the value as a string, or write null.` (naming the constant written) |
| A number beginning at *N* overflows | `json_parse: the number at byte N overflows to Infinity, which JSON cannot represent — RFC 8259 §6 lets an implementation set limits on the range of numbers it accepts, and Vera's accepted range is the finite Float64 values.  Keep the magnitude at or below 1.7976931348623157e308, or carry the value as a string.` (`-Infinity` for a negative number) |
| A lone surrogate escape at *N* | `json_parse: \uD83D at byte N decodes to a lone surrogate, which is not a Unicode scalar value — a Vera string is a sequence of scalar values, so this text has no representable decoding.  Write the character as a matched high-then-low surrogate escape pair, or remove the escape.` (naming the escape's four digits in upper case) |

A high surrogate escape followed by a backslash whose escape is malformed reports `invalid escape` at that second backslash. A failure the heap cannot hold is not an `Err`: it stops the program with `heap_exhausted`.

**`json_stringify`'s form.** `json_stringify` has exactly one output form, per the one-canonical-form principle (§0.2.3):

- **Separators.** `,` between elements and members, `:` between a key and its value, with no whitespace anywhere. No indentation, no trailing newline.
- **Object members.** Emitted in the insertion order of the underlying `Map<String, Json>` (Section 9.4.3), not sorted.
- **Strings.** Enclosed in `"`. `"` is written `\"` and `\` is written `\\`. A character U+0000 to U+001F is written as its short escape where RFC 8259 has one (`\b`, `\f`, `\n`, `\r`, `\t`) and as `\u00` and two lower-case hexadecimal digits otherwise (`\u001f`). Every other character, `/`, U+007F, U+2028, U+2029 and every non-ASCII character included, is written as itself. This is Python `json`'s form with `ensure_ascii=False`, and ECMAScript `JSON.stringify`'s.
- **Numbers.** Rendered by ECMAScript's `Number::toString` with radix 10 ([ECMA-262 §6.1.6.1.20](https://tc39.es/ecma262/#sec-numeric-types-number-tostring)), which is `float_to_string`'s text (§9.6.11) with a trailing `.0` removed: the same shortest digits that read back as the same `Float64`, from the same in-module printer. An integral value carries no fractional part (`1`, not `1.0`), the notation switches to exponential at and above `1e21` and below `1e-6`, the exponent is signed and unpadded (`1e-7`, not `1e-07`), and both zeros render `0`.

The number rule is what makes serialization non-destructive: a document containing `1` re-serializes as `1`. A form that wrote `1.0` would silently alter integral values in transit, which §0.2.2 (explicitness, no implicit behaviour) rules out. For any document `json_parse` accepts, `json_stringify` of its value is a document `json_parse` reads back to an equal value (negative zero excepted, which prints `0`), and that text is a fixed point: stringifying the value it parses to gives the same text again.

`json_stringify` is total: every `Json` value has a JSON text, since a `JNumber` holds no NaN or infinity (above). Depth is bounded only by the heap, as it is for `json_parse`.

**Object access:**

<!-- render_lists:begin signatures-json-object -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `json_get(j, key)` | `Json, String -> Option<Json>` | Get a field from a JObject; `None` if absent or not an object |
| `json_has_field(j, key)` | `Json, String -> Bool` | Check whether a JObject has a field |
| `json_keys(j)` | `Json -> Array<String>` | Get all keys from a JObject; empty array if not an object |
<!-- render_lists:end signatures-json-object -->

**Array access:**

<!-- render_lists:begin signatures-json-array -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `json_array_get(j, i)` | `Json, Int -> Option<Json>` | Get element at index from a JArray; `None` if out of bounds or not an array |
| `json_array_length(j)` | `Json -> Int` | Get length of a JArray; 0 if not an array |
<!-- render_lists:end signatures-json-array -->

**Type inspection:**

<!-- render_lists:begin signatures-json-type -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `json_type(j)` | `Json -> String` | Returns `"null"`, `"bool"`, `"number"`, `"string"`, `"array"`, or `"object"` |
<!-- render_lists:end signatures-json-type -->

All JSON functions are pure. The `Json` type is a heap-allocated ADT: values are `i32` pointers into WASM linear memory with a tag + payload layout (like all Vera ADTs). Every JSON function, `json_parse` and `json_stringify` included, is Vera source in the standard library's `json` file, compiled into a module that reaches it (Section 9.1.2); none is a host import.

**Example:**

```vera
private fn get_name(@String -> @Result<String, String>)
  requires(true)
  ensures(true)
  effects(pure)
{
  match json_parse(@String.0) {
    Err(@String) -> Err(@String.0),
    Ok(@Json) -> match json_get(@Json.0, "name") {
      None -> Err("missing name"),
      Some(@Json) -> match @Json.0 {
        JString(@String) -> Ok(@String.0),
        _ -> Err("name is not a string")
      }
    }
  }
}
```

Refinement types can express JSON schemas:

```vera
type ApiResponse = { @Json | json_has_field(@Json.0, "status") };
```

### 9.7.2 Decimal

`Decimal` provides exact decimal arithmetic for financial and precision-sensitive applications.

`Decimal` is a data type of the standard library, defined with its operations in the library's Vera source (Section 9.1.2). A program names the type and calls the functions below; its constructor is in the reserved `Vera` namespace (Section 8.4.1), so a program can neither build a `Decimal` nor take one apart except through them. A `Decimal` is a sign, a coefficient (a natural number with any number of digits) and an exponent (an `Int`), and its value is the coefficient times ten to the exponent, negated where the sign is. The exponent is part of what a `Decimal` is, not only of its value: `1.0` and `1` are equal values that print differently, and each operation below states its result's exponent. A zero keeps its sign. All operations are pure.

**Construction and conversion:**

<!-- render_lists:begin signatures-decimal-construct -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `decimal_from_int(n)` | `Int -> Decimal` | Exact conversion from integer |
| `decimal_from_float(f)` | `Float64 -> Decimal` | The float's shortest decimal (below); requires a finite `f` |
| `decimal_from_string(s)` | `String -> Option<Decimal>` | Parse a decimal string per the grammar below; `None` on failure |
| `decimal_to_string(d)` | `Decimal -> String` | String representation |
| `decimal_to_float(d)` | `Decimal -> Float64` | Potentially lossy conversion to float |
<!-- render_lists:end signatures-decimal-construct -->

**`decimal_from_float(f)`** requires a finite `f`: its declared `requires` is `!float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0)`, obligated at each call as a user function's is (§6.4.2): `vera verify` proves it at the call, reports `E501` where a counterexample exists (`decimal_from_float(nan())`, or a parameter nothing bounds), and reports `E532`, a warning, where it cannot decide it. The check is compiled into every call, whether or not the verifier ran or proved it, and a call that reaches run time with a NaN or an infinity stops with a contract violation naming the function and the precondition (Section 11.8.5). So no `Decimal` is a NaN or an infinity, which is what `decimal_from_string` holds too, and every `Decimal` operation below is over finite values.

Its value is the value of the shortest decimal that reads back as `f`, the digits `float_to_string` prints (§9.6.11), and its exponent is placed by one rule: where the exponent of that decimal's first digit is between `-4` and `15`, the value is written positionally with at least one fractional digit, so its exponent is that of its last nonzero digit or `-1`, whichever is smaller; otherwise it is written as its digits alone, its exponent that of its last nonzero digit. So `decimal_from_float(100.0)` prints `100.0`, `decimal_from_float(0.0001)` prints `0.0001`, `decimal_from_float(0.000015)` prints `0.000015`, `decimal_from_float(10000000000000000.0)` prints `1E+16`, and `decimal_from_float(-0.0)` is a negative zero that prints `0.0`. The exponent carries through arithmetic as any other does (`decimal_add(decimal_from_float(100.0), decimal_from_int(1))` prints `101.0`).

**`decimal_from_string` grammar:** it accepts exactly the language `[+-]? ( digits ( "." digits? )? | "." digits ) ( ("e" | "E") [+-]? digits )?` where `digits` is one or more ASCII `0`–`9`, applied after ignoring surrounding whitespace, which here is six code points and no others: `0x09`, `0x0A`, `0x0B`, `0x0C`, `0x0D` and `0x20`. They are this grammar's own set, as its digits are, and not a character class of §9.6.22: what `string_is_whitespace` answers does not decide what a decimal's text may hold. The exponent token, when present, MUST satisfy `|exp| <= 999999`, which keeps a literal's magnitude bounded. Only finite decimals are accepted: special values (`NaN`, `sNaN`, `Infinity`), digit-group underscores (`1_000`), non-ASCII digits, and out-of-range exponent tokens are all rejected with `None`. The accepted domain is this grammar and nothing else (DESIGN.md: explicit over implicit). The token's bound is read from its digits' value, so a token of any length is accepted or refused by its value (`1e` followed by 5,000 zeros is `1`). This `|exp| <= 999999` bound constrains **input literals** only; exact arithmetic on accepted operands can carry the exponent past it, as squaring the largest accepted literal shows, up to the range of exponents a `Decimal` holds (**Bounds**, below).

<!-- vera:run fn="square_of_the_largest_literal" stdout="1E+1999998" -->
```vera
-- The |exp| <= 999999 bound constrains input LITERALS.  Exact
-- arithmetic on accepted operands can carry the exponent past it.
public fn square_of_the_largest_literal(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match decimal_from_string("1e999999") {
    Some(@Decimal) -> decimal_to_string(decimal_mul(@Decimal.0, @Decimal.0)),
    None -> "unreachable: 1e999999 is inside the grammar"
  }
}
```

Returns `1E+1999998`. `decimal_from_string` yields an
`Option<Decimal>`, so the operand is unwrapped before it reaches
`decimal_mul`, which takes two `Decimal`\ s.

**`decimal_to_string`** writes the value as General Decimal Arithmetic's to-scientific-string does: every digit of the coefficient, positionally where the exponent is at most `0` and the exponent of the first digit is at least `-6`, and otherwise as one digit, the rest after a point, and `E` with the first digit's exponent and its sign (`1E+28`, `1.5E-7`). **A zero prints without a sign** ([#1978](https://github.com/aallan/vera/issues/1978)). `decimal_to_string` of a negative zero is the text of the zero of the same exponent: `decimal_from_string("-0")` prints `"0"`, `decimal_from_string("-0.00")` prints `"0.00"`, `decimal_from_float(-0.0)` prints `"0.0"`, and the product of `-1` and `0` prints `"0"`. The zero's scale still prints. Only the text drops the sign: the value keeps it, so `decimal_to_float` of a negative zero is `-0.0`.

**Arithmetic:**

<!-- render_lists:begin signatures-decimal-arithmetic -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `decimal_add(a, b)` | `Decimal, Decimal -> Decimal` | Addition |
| `decimal_sub(a, b)` | `Decimal, Decimal -> Decimal` | Subtraction |
| `decimal_mul(a, b)` | `Decimal, Decimal -> Decimal` | Multiplication |
| `decimal_div(a, b)` | `Decimal, Decimal -> Option<Decimal>` | Division; `None` on division by zero |
| `decimal_neg(d)` | `Decimal -> Decimal` | Negation |
| `decimal_abs(d)` | `Decimal -> Decimal` | Absolute value |
| `decimal_round(d, n)` | `Decimal, Int -> Decimal` | Round to `n` decimal places, a tie away from zero (below) |
<!-- render_lists:end signatures-decimal-arithmetic -->

**Exact arithmetic; division alone rounds** ([#1978](https://github.com/aallan/vera/issues/1978)). `decimal_add`, `decimal_sub`, `decimal_mul`, `decimal_neg` and `decimal_abs` return the exact result, every digit of it: `10^28 + 1` is `10000000000000000000000000001`, and the product of two 28-digit values has all 55 or 56 of its digits. A sum or a difference is written at the smaller of the two operands' exponents, a product at their sum, and a negation or an absolute value at its operand's. The sign of a zero result is stated, because `decimal_to_float` shows it: a sum that is zero is a negative zero only where both operands are negative zeros (a difference `a - b` as the sum of `a` and `b` with its sign turned), a product's sign is negative where exactly one operand's is, and the negation or the absolute value of either zero is a positive zero. `decimal_div` alone rounds: its result is the quotient to 28 significant digits, and a quotient exactly halfway between two 28-digit values goes to the one farther from zero, the tie rule `round` and `decimal_round` take (below), so the language has one: `10000000000000000000000000005` divided by `10` is `1000000000000000000000000001`, divided by `-10` is `-1000000000000000000000000001`, and `19999999999999999999999999999` divided by `2` is `1.000000000000000000000000000E+28`, the tie carrying into a new digit. A quotient that is exact in fewer digits is written with the exponent nearest the difference of the operands' exponents that holds it (`2.00` divided by `4` is `0.50`). So `1` divided by `3` is `0.3333333333333333333333333333`, and that times `3` is exactly `0.9999999999999999999999999999`: the rounding is the division's, which no finite decimal avoids.

<!-- vera:run fn="ten_to_the_28_plus_one" stdout="10000000000000000000000000001" -->
```vera
-- Addition keeps every digit: 29 here, past the 28 that division rounds to.
public fn ten_to_the_28_plus_one(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match decimal_from_string("1e28") {
    Some(@Decimal) -> decimal_to_string(decimal_add(@Decimal.0, decimal_from_int(1))),
    None -> "unreachable: 1e28 is inside the grammar"
  }
}
```

The conversions and comparisons are exact as well: `decimal_from_int` and `decimal_from_string` construct the value written, `decimal_from_float` the value of the float's shortest decimal (above), `decimal_to_string` writes every digit, and `decimal_compare` and `decimal_eq` compare the exact values, so `decimal_from_string("1.0")` and `decimal_from_string("1")` compare `Equal` and are `decimal_eq`. `decimal_to_float` is a conversion that rounds, once, to the nearest `Float64`, a value halfway between two going to the one whose last bit is even; it is a zero or an infinity exactly where that rounding gives one, of the value's sign. So a value below the smallest positive `Float64` is not always zero: `3E-324` rounds to `5e-324`, while `2E-324` and `2^-1075`, halfway between zero and `5e-324`, round to zero; and a value past the largest is not always an infinity: an infinity is the result from `2^1024 - 2^970` up in magnitude, halfway between the largest `Float64` and `2^1024`, and the largest `Float64` below it (the bound `parse_float64` states, §9.6.15).

**Bounds.** A `Decimal` holds a value whose adjusted exponent, the exponent of its first digit (a zero's own exponent), lies between `-999999999999999999` and `999999999999999999`, a bound that keeps every exponent an operation computes, the sum of two exponents a product needs included, inside the range of an `Int`. An operation whose result lies outside it stops the program with a contract violation (Section 11.8.5) that states the range, placed as Section 9.1.2 places a failure in the library: at the program's function whose call reached it. The range is one precondition, which every operation's result passes, so the violation states it in the same words whichever operation was called. For division, the result is the rounded quotient: one whose exact value is just below `10^-999999999999999999` and whose 28 digits round up to it is returned, `1E-999999999999999999` divided by `1.00000000000000000000000000001` being `1.000000000000000000000000000E-999999999999999999`. Exactness has no bound in digits: a coefficient has as many digits as the program's memory holds, and a result with more than that stops the program as any value that finds no memory does (`heap_exhausted`, Section 12.4.6), the same under every target. Because a sum is written at the smaller exponent, the sum of two values far apart in magnitude has as many digits as the distance between them: `1E+100000000000000000` plus `1` stops so, and so does the sum of `9.9E+999999999999999999` and the zero `0`. Both stop the program whatever the operation's result type: `decimal_div` returns an `Option`, and its range refusal is not `None`. `None` from `decimal_div` means division by zero, and from `decimal_from_string` text outside the grammar, and nothing else.

**`decimal_round(d, n)`** returns the multiple of `10^-n` nearest to `d`, exactly, and a value exactly halfway between two such multiples rounds away from zero, the rule `round` follows (§9.6.9) and `decimal_div` follows at its 28th digit (above): `decimal_round` of `2.5` to `0` places is `3`, of `-2.5` is `-3`, of `0.125` to `2` places is `0.13`. A negative `n` rounds to that power of ten: `15` to `-1` places is `20` and `1250` to `-2` places is `1300`. The result holds `n` places, its exponent `-n`, when `n >= 0` (`1.5` to `3` places is `1.500`) and none, its exponent `0`, when `n < 0` (`20`, not `2E+1`), except where it would then take more than 28 digits, counted from its first nonzero digit (from the units digit for a zero), in which case the same value keeps the operand's exponent where the result is the operand's value, and takes `-n` where rounding changed it (`1E+30` to `2` places is `1E+30`, `0` to `40` places is `0`, and `-9045.884547569222070466385482544540` to `29` places is `-9045.884547569222070466385482544540`). The result prints as any `Decimal` of that value and exponent prints (`decimal_to_string`), so `0.00000001` to `8` places prints `1E-8`, as `decimal_from_string("0.00000001")` does. Every `Int` is a place count it takes, and the rounding itself is never limited to 28 digits, so the result is the exactly rounded value for every `n`; where that value is past the range a `Decimal` holds, which only a rounding up to `10^1000000000000000000` reaches, it stops the program as any result there does (**Bounds**, above): `9.9E+999999999999999999` to `-999999999999999998` places is itself, and to `-999999999999999999` places it would be `1E+1000000000000000000`, and stops. A zero result keeps the sign of `d`, which `decimal_to_string` does not print (`-0.4` to `0` places prints `0`).

**Comparison:**

<!-- render_lists:begin signatures-decimal-comparison -->
| Function | Signature | Description |
|----------|-----------|-------------|
| `decimal_compare(a, b)` | `Decimal, Decimal -> Ordering` | Returns `Less`, `Equal`, or `Greater` |
| `decimal_eq(a, b)` | `Decimal, Decimal -> Bool` | Equality test |
<!-- render_lists:end signatures-decimal-comparison -->

**Abilities.** `Decimal` is `Show`, by `decimal_to_string` (§9.8): `show(d)` is its text, and `show` of a value that holds one writes that text inside it (`Some(1.50)`). An interpolation takes no `Decimal` itself (**E148**, §4.13.1) and takes its `show`: `"total \(show(@Decimal.0))"`. `Decimal` is not `Eq`, `Ord` or `Hash`: `==` (**E243**), `compare` (**E242**) and `hash` (**E244**) on one are refused, because equal values can have different exponents, and `decimal_eq` and `decimal_compare` are the comparisons, of values. For the same reason a `Decimal` is not a `Map` key or a `Set` element (**E135**, §9.4.3); key by a `String` or an `Int` the program derives from the value.

**Cost.** Every operation takes time and memory proportional to the digits of its operands and result, except `decimal_mul`, whose time is proportional to the product of its operands' digit counts. No operation's depth of recursion grows with a value's size, with one exception: writing a value at a smaller exponent pads its digits with zeros, and padding with `9n` to `9n + 8` zeros, for `n` of 1 or more, recurses ⌊log₂ n⌋ + 2 calls deep (22 calls for ten million zeros). `--target wasi-p2` and the browser target hold `Decimal` as every target does.

**Example:**

```vera
private fn decimal_demo(-> @Int)
  requires(true)
  ensures(@Int.result == 1)
  effects(pure)
{
  let @Decimal = decimal_add(decimal_from_int(100), decimal_from_int(3));
  if decimal_eq(@Decimal.0, decimal_from_int(103)) then { 1 } else { 0 }
}
```

### 9.7.3 Markdown

Markdown is the lingua franca of large language models: they read it and write it. A typed Markdown ADT makes document structure visible to the type system, enabling contracts that verify the structural properties of agent output.

Markdown is represented as two mutually defined ADTs: `MdBlock` for block-level elements (§9.3.6) and `MdInline` for inline-level content (§9.3.5). The two-level design makes illegal states unrepresentable. A heading cannot contain another heading at the type level.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data MdInline {
  MdText(String),
  MdCode(String),
  MdEmph(Array<MdInline>),
  MdStrong(Array<MdInline>),
  MdLink(Array<MdInline>, String),
  MdImage(String, String)
}
```

`MdInline` constructors:
- `MdText(@String)`: plain text run. The leaf node of all inline content.
- `MdCode(@String)`: inline code span. Essential for agent communication about code.
- `MdEmph(@Array<MdInline>)`: emphasis (italic). Contains recursive inline content.
- `MdStrong(@Array<MdInline>)`: strong emphasis (bold). Contains recursive inline content.
- `MdLink(@Array<MdInline>, @String)`: hyperlink, with display text (inline content) and target URL.
- `MdImage(@String, @String)`: image, with alt text and source URL.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data MdBlock {
  MdParagraph(Array<MdInline>),
  MdHeading(Nat, Array<MdInline>),
  MdCodeBlock(String, String),
  MdBlockQuote(Array<MdBlock>),
  MdList(Bool, Array<Array<MdBlock>>),
  MdThematicBreak,
  MdTable(Array<Array<Array<MdInline>>>),
  MdDocument(Array<MdBlock>)
}
```

`MdBlock` constructors:
- `MdParagraph(@Array<MdInline>)`: paragraph, with a sequence of inline content.
- `MdHeading(@Nat, @Array<MdInline>)`: heading, with level (1--6) as `Nat`, plus inline content. The level is a number rather than six separate constructors, allowing contracts like `@Nat.0 >= 1 && @Nat.0 <= 6`.
- `MdCodeBlock(@String, @String)`: fenced code block, with language tag and code body. Critical for agents working with source code.
- `MdBlockQuote(@Array<MdBlock>)`: block quote, containing recursive block content.
- `MdList(@Bool, @Array<Array<MdBlock>>)`: list, ordered (`true`) or unordered (`false`), each item containing block content.
- `MdThematicBreak`: horizontal rule, a nullary constructor.
- `MdTable(@Array<Array<Array<MdInline>>>)`: table, with rows of cells, each cell containing inline content. Tables are a GitHub Flavored Markdown extension, not strict CommonMark, but they are ubiquitous in agent communication and document conversion output.
- `MdDocument(@Array<MdBlock>)`: top-level document, with a sequence of blocks.

**Design note.** The following Markdown constructs are intentionally excluded per the one-canonical-form principle (§0.2.3). Each has a canonical equivalent in the ADT:

- **Raw HTML** (block and inline) is not safe for verification and not appropriate for agent-to-agent communication.
- **Link reference definitions** are not recognised: `md_parse` keeps the reference link and the definition as paragraph text. The canonical form is an inline link (`MdLink`).
- **Setext headings** are not recognised: the title and its underline parse as one paragraph. The canonical form is an ATX heading (`MdHeading`).
- **Indented code blocks** are not recognised: the indented lines parse as paragraph text. The canonical form is a fenced code block (`MdCodeBlock`).
- **Hard and soft line breaks** are collapsed into paragraph text; they are not structurally significant for agent communication.

**Parse and render operations:**

<!-- vera:skip-parse category="FRAGMENT" reason="md_parse signature (no body)" -->
```vera
public fn md_parse(@String -> @MdBlock)
  requires(true)
  ensures(true)
  effects(pure)
```

Parses a Markdown string into an `MdDocument`. Every string is a document: a line no other construct claims is a paragraph's, so no input is refused and the result is the block itself, not a `Result`. This is pure. It transforms one value to another with no side effects.

**Nesting** is bounded only by the heap, in `md_parse`, `md_render` and the three accessors below alike. A document of any depth that fits in memory parses, renders and answers each accessor, and one that does not stops the program with `heap_exhausted` (Chapter 12, Section 12.5.2); each function keeps the containers and spans still open in a list on the heap, so depth costs no call stack.

Every runtime produces the same `MdBlock` (§12.9.3), and the rules below are what makes that a checkable claim rather than a coincidence of two hand-written parsers. They pin the *grammar*, where the constructors above pin only the result: a document that parses to different ADTs on two hosts is a §12.9.3 violation even when the two render to the same text, because a program can `match` on a paragraph's children and count them.

**Character classes.** The grammar names its own, and MUST NOT be written in a host regex language's shorthands, which denote different sets in different hosts: `\s` matches Unicode whitespace in some and a different Unicode set in others, `\d` matches Unicode digits in some and `0`–`9` in others, and `.` excludes a carriage return in some and not others. A grammar written in shorthands is a different grammar on each host: the same pattern can read a CRLF document's heading on one host and refuse it on another.

- *whitespace* is one of space, tab, carriage return, line tabulation (U+000B), form feed (U+000C), never a line feed, which the line split consumes;
- *digit* is `0`–`9`;
- *any* is any character but a line feed.

Trimming, wherever these rules call for it, removes *whitespace* from both ends, not whatever a host's own string-trim function happens to remove.

**Block structure.** The parser walks lines in order, and each line is claimed by the FIRST construct below whose pattern matches it. The order is part of the grammar: a line two constructs could open belongs to the earlier one.

| # | construct | pattern (`ws` = *whitespace*, `any` = *any*) |
|---|---|---|
| 1 | blank line, skipped | the whole line is *whitespace* |
| 2 | `MdHeading` | `^(#{1,6})ws+(any*?)(?:ws+#+ws*)?$` ; level is the run of `#`, content is group 2 trimmed |
| 3 | `MdCodeBlock` | ``^(`{3,}\|~{3,})ws*(any*?)$`` ; it closes on `^<same char>{n,}ws*$` for the opener's length `n`, or at the end of input. An opener of backticks holds no other backtick: ```` ```a``b``` ```` is a paragraph holding a code span |
| 4 | `MdThematicBreak` | `^(?:---+\|\*\*\*+\|___+)ws*$` ; three or more of one character, with no interior *whitespace*, so `* * *` is a list, not a break |
| 5 | `MdBlockQuote` | `^>ws?(any*)` ; a following line with no marker continues the quote unless it opens a block (2, 3, 4, 5, 7 or 8) |
| 6 | `MdTable` | `^\|(any+)\|?ws*$` on the line AND `^\|[ws:]*-[-ws:\|]*\|?ws*$` on the next; body rows continue while the row pattern matches. A row without that separator line beneath it is not a table. A row is cut into cells at every `\|` with no `\` before it, and `\` before a `\|` writes the `\|` in the cell |
| 7 | `MdList` (unordered) | `^[-*+]ws+(any*)` ; `-`, `*` and `+` are the same marker |
| 8 | `MdList` (ordered) | `^(digit+)[.)]ws+(any*)` ; `.` and `)` are the same marker |
| 9 | `MdParagraph` | anything else, taking lines until a blank one or one matching 2, 3, 4, 5, 7 or 8 |

Rule 9's stopping set is exactly the patterns of the constructs that claim a line, which is what makes the walk terminate: a line no construct claims is a line the paragraph takes. (Rule 6 is absent from it because a table needs its second line, so its first line alone belongs to the paragraph.)

**A list item's continuation loses its marker's width.** A line under an item, indented by at least the width of the item's own marker and one space (two unordered, three for `1.`, four for `10.`), belongs to that item with exactly that many characters removed, not with all its leading whitespace removed. The excess is what distinguishes a third nesting level from a second: under `- a`, the line `  - b` is an item of a nested list and `    - c` is an item nested inside *that*.

**A blank line does not close an item** while the next non-blank line is indented by at least that width. `- a`, blank, `  b` is one item holding two paragraphs. A blank line inside an item loses the same number of leading spaces, or as many as it has. An item whose first line has no text after its marker ends at a blank line straight after it.

**A blank line does not close a list** while the next non-blank line is another item of the same kind. `- a`, blank, `- b` is one list of two items.

**Inline structure.** Within a heading, a paragraph, a quote's text or a table cell:

- **Text runs are maximal.** Adjacent characters that open no other node form ONE `MdText`, the characters of a delimiter that failed to open one included. Emitting one node per scan step produces a different ADT that renders to the same string, which is why this rule is stated rather than left to the implementation.
- **A code span closes at the next occurrence of its own run length.** An opening run of *n* backticks closes at the next *n* consecutive backticks. Where that occurrence is the leading *n* of a longer run, the opener MUST still close there and the remainder of the run stays literal text, so `` `x`` `` is a span holding `x` followed by a literal backtick. That is what makes the renderer's fence rule sufficient: a fence one backtick longer than the longest run inside the content cannot be entered early. If no such occurrence follows, the opening run is literal text. One leading and one trailing space are removed together when the fenced text is at least two characters long and both of its ends are spaces, so `` ` ` `` keeps its single space and `` `  ` `` is an empty span.
- **A delimiter run is measured before it is read.** A run of `*` or `_` two or more long opens `MdStrong` if a closing pair follows; the run's leftover delimiters are resolved after that span closes, a single leftover as an `MdEmph` reaching the next lone delimiter and a larger leftover as literal text. If no closing pair follows, the run is retried as an `MdEmph` opened by its FIRST character and closing on the next lone delimiter, which the run's own second character supplies. So a run of two or more with no partner yields an EMPTY emphasis and re-scans what is left, rather than falling back to literal text: `**unclosed` is `[MdEmph([]), MdText("unclosed")]` and `****unclosed` is two empty emphases followed by the text. Only a LONE unpaired delimiter is literal text.
- **A link or image label ends at its MATCHING bracket**, so `[a[b]c](url)` is one link.


<!-- vera:skip-parse category="FRAGMENT" reason="md_render" -->
```vera
public fn md_render(@MdBlock -> @String)
  requires(true)
  ensures(true)
  effects(pure)
```

Renders an `MdBlock` to a canonical Markdown string. Always succeeds. For every block the subset can write back, the round-trip property `md_parse(md_render(b)) == b` MUST hold: rendering then re-parsing preserves structure. Four shapes are outside it, each because the subset has no text for it: text that is itself markup, such as `MdText("# a")` or a text holding a line feed, which reads back as that markup because the subset has no escape for it outside a table cell; an empty code span, whose rendering reads back as literal text; a container with nothing in it to write (an `MdList` with no items or an `MdTable` with no rows renders to no lines, so it re-parses to no block); and two lists of one kind side by side, which read back as one list because a blank line does not close a list and the markers of a kind are one marker. (An empty `MdBlockQuote` and an empty list *item* are inside the property: each has a form, given below.) Every runtime produces the same string (§12.9.3).

Six rules carry that property. The first two follow from the ADT having no line-break node (see the design note above); the rest from each block and cell needing to be readable back as itself:

- **A paragraph is one line.** Its inline content is rendered without internal newlines. A parser collapses a paragraph's soft line breaks to spaces on the way in, so nothing survives to be re-emitted.
- **A container prefixes every line of every child.** A block quote writes `>` and a space before each rendered line, and a bare `>` for a blank one; a list item writes its marker before the first line and an equal-width indent before the rest, and nothing before a blank one. Prefixing only a child's first line would leave a fenced block's body, or a nested block's continuation, outside its container, and the next `md_parse` would read it as a sibling.
- **A container separates its children.** A block quote writes a bare `>` between adjacent children, as a document and a list item write a blank line between theirs. Without it two quoted paragraphs render as two adjacent quoted lines, which re-parse as one paragraph. An empty child still occupies its line: a `MdBlockQuote` with no children renders `>`, and a list item with no blocks renders its marker followed by a space, which is what the item patterns read back; a bare `-` is a paragraph. Rendering either as nothing deletes it, and in an ordered list renumbers every item after it. A container with nothing to render at all (a list with no items, a table with no rows) contributes no lines **and** no separator, because a separator standing for an absent block is a blank line the next parse cannot attribute to anything.
- **A code span is fenced longer than its content.** The fence is one backtick more than the longest backtick run inside the span, with a single padding space on each side when the content itself starts or ends with a backtick, or when it both starts and ends with a space; a parser strips one such pair, so the pad is what it removes instead of the content's own spaces. A fixed-width fence terminates on a run inside the content.
- **A code block is fenced longer than its content.** The fence is three backticks, or one more than the longest backtick run inside the code when that is more. When the language tag holds a backtick, which an opener of backticks cannot, the fence is of `~` by the same rule, with a space before the tag.
- **A cell's `|` is escaped.** Each `|` in a cell's text is written `\|`.

Together these MUST make `md_render` a fixed point: re-parsing and re-rendering its output returns the same bytes. A block with no text renders to no lines, which re-renders to no lines, and an empty code span renders to the same bytes again. Two of the four shapes above are outside it too: two lists of one kind side by side, which read back as one list and render with no blank line between the items the two met at; and text that is itself markup, where the block it reads back as has another canonical form, as `MdText("+ a")` reads back as a list and renders as `- a`.

The rules are visible from a value a program builds, which is where they
bite: a parser cannot produce an empty list item or a space-bounded code
span, so only a constructed `MdBlock` reaches them.

<!-- vera:run fn="quote_rules" stdout="> one\n>\n> ```sh\n> a\n> b\n> ```\n\n>" -->
```vera
-- A container prefixes every line of every child, separates adjacent
-- children with a bare '>', and still writes a line for an empty one.
public fn quote_rules(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  md_render(MdDocument([MdBlockQuote([MdParagraph([MdText("one")]), MdCodeBlock("sh", "a\nb")]), MdBlockQuote([])]))
}
```

Renders `> one`, `>`, `> ```sh`, `> a`, `> b`, `> ``` `, a blank line, and
`>`. The fenced block's body has the prefix on every line, the bare
`>` separates the quote's two children, and the empty quote still occupies
its own line.

<!-- vera:run fn="span_rules" stdout="``a`b`` `  x  `\n\n- " -->
```vera
-- A code span is fenced longer than its content, and padded when the
-- content would otherwise merge with the fence or lose its own spaces.
public fn span_rules(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  md_render(MdDocument([MdParagraph([MdCode("a`b"), MdText(" "), MdCode(" x ")]), MdList(false, [[]])]))
}
```

Renders ``` ``a`b`` `  x  ` ``` and then `- `: the first span's fence is
one backtick longer than the run inside it, the second is padded so the
parser's strip removes the pad rather than the content's own spaces, and
the empty item keeps its place as a marker and a space.

**Accessor functions for contracts:**

<!-- vera:skip-parse category="FRAGMENT" reason="md_has_heading" -->
```vera
public fn md_has_heading(@MdBlock, @Nat -> @Bool)
  requires(@Nat.0 >= 1 && @Nat.0 <= 6)
  ensures(true)
  effects(pure)
```

Returns `true` if the document contains a heading of the given level.

<!-- vera:skip-parse category="FRAGMENT" reason="md_has_code_block" -->
```vera
public fn md_has_code_block(@MdBlock, @String -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns `true` if the document contains a code block with the given language tag.

<!-- vera:skip-parse category="FRAGMENT" reason="md_extract_code_blocks" -->
```vera
public fn md_extract_code_blocks(@MdBlock, @String -> @Array<String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Extracts the code content from all code blocks with the given language tag. This is the key agent operation: extract code from documentation.

**Refinement type examples:**

Refinement types can express structural requirements on Markdown documents:

```vera
type HasTitle = { @MdBlock | md_has_heading(@MdBlock.0, 1) };
type HasVeraCode = { @MdBlock | md_has_code_block(@MdBlock.0, "vera") };
```

These predicates call pure functions, placing them in Tier 2 (extended, function calls in contracts). For small documents they may be verifiable by Z3 with function unrolling; for larger documents they fall to Tier 3 (runtime checks).

**Document conversion:**

Document conversion (PDF, Word, HTML, etc. to Markdown) is not part of the language specification. Vera provides the types; conversion uses the `IO` effect with host bindings that delegate to external tools:

<!-- vera:skip-parse category="FUTURE" reason="convert_to_markdown" -->
```vera
public fn convert_to_markdown(@String -> @Result<MdBlock, String>)
  requires(true)
  ensures(true)
  effects(<IO>)
```

The host runtime can import tools like MarkItDown or pandoc. The WASM module receives a clean `MdBlock` value through the host binding.

**Connection to the Inference effect:**

`Inference.complete()` (Section 9.5.5) returns `Result<String, String>`. Callers compose explicitly to get Markdown:

<!-- vera:template name="report-on-a-topic" sample="MdDocument([])"
private fn example(@String -> @MdBlock)
  requires(true)
  ensures(true)
  effects(<Inference>)
{
$fence
}
-->

<!-- vera:in template="report-on-a-topic" -->
```vera
let @Result<String, String> = Inference.complete(
  string_concat("Write a report about: ", @String.0)
);
match @Result<String, String>.0 {
  Ok(@String) -> md_parse(@String.0),
  Err(@String) -> MdDocument([MdParagraph([MdText(@String.0)])])
}
```

This follows the same pattern as JSON: `json_parse(Http.get(url))`, not a dedicated `get_json` operation. One way to do things (§0.2.3).

### 9.7.4 Html

HTML is the primary output format of web applications and the most common document format encountered by agents browsing the web. A typed HTML ADT makes document structure visible to the type system, enabling contracts that verify the structural properties of parsed web pages.

HTML is represented as a single ADT `HtmlNode` with four constructors:

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data HtmlNode {
  HtmlElement(String, Map<String, String>, Array<HtmlNode>),
  HtmlText(String),
  HtmlComment(String),
  HtmlDocument(Option<String>, Array<HtmlNode>)
}
```

`HtmlNode` constructors:
- `HtmlElement(@String, @Map<String, String>, @Array<HtmlNode>)`: an HTML element, with tag name, attribute map, and child nodes.
- `HtmlText(@String)`: text content.
- `HtmlComment(@String)`: an HTML comment, holding the text between `<!--` and `-->`.
- `HtmlDocument(@Option<String>, @Array<HtmlNode>)`: a whole document, holding its doctype, if it has one, and its top-level nodes in order. `html_parse` returns one: it is the node above the document's elements, as the HTML standard's document is. The doctype is the text after `<!DOCTYPE` and its whitespace, `Some("html")` for `<!DOCTYPE html>`. It is a field of the document and not a node, so no other node can hold one.

**How an element's content is read.** An element's name, in any mix of ASCII case, says how its content is read, and `html_parse` and `html_to_string` follow the one list (HTML §13.2.5, §13.3):

| Names | Content |
|---|---|
| `script`, `style`, `xmp`, `iframe`, `noembed`, `noframes` | *raw text*: characters alone, no tag, comment or reference recognised, read and written unchanged |
| `textarea`, `title` | *escapable raw text*: characters and references, no tag or comment recognised, written escaped |
| `plaintext` | raw text that no end tag ends, so a document that opens one is refused, and so is a tree that holds one |
| any other name | *markup*: elements, comments and text |

`noscript` holds markup, because no script runs here. An element whose content is raw text or escapable raw text is a *text element*.

**Parse and serialize operations:**

<!-- vera:skip-parse category="FRAGMENT" reason="html_parse" -->
```vera
public fn html_parse(@String -> @Result<HtmlNode, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Parses an HTML document into an `HtmlDocument`, by the rules below. There are no implied end tags, no inserted elements and no repair of misnested markup. A document the rules cannot read is an `Err` naming the first place they fail, never a tree the document does not spell out.

**Characters and positions.** Every character the rules name is ASCII. A character outside ASCII is ordinary content wherever the rules allow content (text, an attribute's name or value, a comment, a doctype) and is copied unchanged. A *position* is a byte offset, written in decimal. *Whitespace* is the six characters U+0009, U+000A, U+000B, U+000C, U+000D and U+0020. Text keeps every character it is given: there is no line-end normalisation and no removal of whitespace.

**Tokens.** The input is a sequence of the following, read from left to right, each beginning where the last ended, and each run of characters as long as it can be.

```ebnf
start_tag   = "<" NAME (SP+ attribute)* SP* "/"? ">"
attribute   = ATTR_NAME (SP* "=" SP* value)?
value       = '"' DQ_CHAR* '"' | "'" SQ_CHAR* "'" | UNQUOTED_CHAR+
end_tag     = "</" NAME SP* ">"
comment     = "<!--" COMMENT_TEXT "-->"
doctype     = "<!" D O C T Y P E WS+ DOCTYPE_CHAR* ">"
text        = (TEXT_CHAR | reference)+
reference   = "&#" DIGIT+ ";" | "&#" ("x" | "X") HEXDIGIT+ ";" | "&" ENTITY_NAME ";"
```

- `WS` is one whitespace character, and `SP` is one other than U+000B, which in a tag a browser reads as part of a name or a value, so a tag that holds one outside quotes is refused.
- `NAME` is an ASCII letter followed by ASCII letters, digits and `-`. It is read with its ASCII letters lower-cased, so `<DIV>` and `<div>` are one tag name.
- `ATTR_NAME` is one or more characters other than whitespace, `"`, `'`, `<`, `>`, `/` and `=`, read with its ASCII letters lower-cased.
- `DQ_CHAR` is any character but `"`, `SQ_CHAR` any character but `'`; `UNQUOTED_CHAR` is any character but whitespace, `"`, `'`, `=`, `<`, `>` and `` ` ``. A value's text is its characters with its references read as below; an attribute written without a value has the empty string as its value.
- `D O C T Y P E` is those seven letters in either case. `DOCTYPE_CHAR` is any character but `>`.
- `COMMENT_TEXT` is the characters up to the first `-->` that begins at or after the character following `<!--`, so `<!---->` is an empty comment. Where a browser would end the comment before that, the document is refused: the text does not start with `>` or `->`, and holds no `--!>`.
- `TEXT_CHAR` is any character but `<` and `&`, or a `<` that does not *begin markup*, or an `&` that does not begin a `reference`. A `<` begins markup when an ASCII letter, `/`, `!` or `?` follows it. So `a < b`, `a&b` and `<é>` are text.
- `ENTITY_NAME` is one or more ASCII letters and digits.

A `reference` is read as one or two characters:

- `&#` and decimal digits, or `&#x` or `&#X` and hexadecimal digits, then `;`, is the character of that value, leading zeros and any number of digits included, except that the value 0, a value past U+10FFFF and a surrogate (U+D800 to U+DFFF) are U+FFFD, and a value from 0x80 to 0x9F is the character the HTML standard's table of numeric character references gives it (0x80 is U+20AC, 0x99 is U+2122, and so on for the 27 values that table names; the five it does not name, 0x81, 0x8D, 0x8F, 0x90 and 0x9D, are themselves).
- `&` and an `ENTITY_NAME` and `;` is the character or characters the HTML standard's table of named character references gives that name followed by `;`. That table is fixed: the standard states that it will not be expanded or changed. Of its 2,231 entries, the 2,125 spelt with `;` are the ones read. A name the table does not have is text, its `&`, name and `;` unchanged, so `&bogus;` is the text `&bogus;`. A name written without its `;` is text too: `&copy` and `&amp` are not references.

**The tree.** The tokens are placed with a stack of open nodes, which starts holding the `HtmlDocument`.

- A `start_tag` appends an `HtmlElement` to the node at the top of the stack. Its attributes are a `Map<String, String>` in the order they are written. It is pushed onto the stack unless its name is a *void* name, `area`, `base`, `br`, `col`, `embed`, `hr`, `img`, `input`, `link`, `meta`, `param`, `source`, `track` or `wbr`, or the tag ends with `/>`: each of those is complete as written, with no children. So `<br>` and `<br/>` are both an empty `br`, and `<div/>` is an empty `div`. A browser takes no notice of the `/` in either place, so a text element, a `noscript`, a `select` and a `template` are refused with one: after `<style/>` a browser reads the document as the style's text.
- An `end_tag` closes the element at the top of the stack, and its name must be that element's name. An `end_tag` with a void name closes nothing, whatever is open.
- `text` appends an `HtmlText` holding its characters, with every reference read. Text is taken in maximal runs, so two `HtmlText` nodes are never adjacent. Text between the document's elements, whitespace included, is part of the document like any other text.
- A `comment` appends an `HtmlComment` holding its `COMMENT_TEXT`.
- A `doctype` is the document's doctype, and appends no node. Before it the document may hold whitespace text and comments alone, and a document has at most one. Those nodes are the document's first, as they are written, so the tree does not record that they stood before the doctype; and a text just before the doctype and one just after it are one `HtmlText`, since no node separates them.
- At the end of the input the stack must hold only the document, which is the result. So a document may hold any number of top-level elements, and a fragment of siblings, `<p>a</p><p>b</p>`, parses to a document holding two `p` elements. The empty string is a document with no nodes.

**Text elements.** After a text element's start tag, its content runs to the first *end tag of its name*: `</`, the name in any mix of ASCII case, and then U+0009, U+000A, U+000C, U+000D, U+0020, `/` or `>` (HTML §13.1.2.6). That `</` must begin the element's `end_tag`. The content is one `HtmlText`, or none when it is empty.

**What a browser would read as markup.** A document is refused where a browser would read a string the tree holds (a text element's text, a comment or an attribute's value) as markup, or decode a raw text. How a browser reads one can depend on the elements around it, and on whether scripts run. An element is *inside* another at any depth.

- A `script`'s text holds no `<script` followed by one of those seven characters that comes after a `<!--` with no `-->` ending it. After those two, a browser reads past the script's own end tag (HTML §4.12.1.3). A `-->` ends a `<!--` from its own two dashes on, so `<!-->` is ended at once. The old way of hiding a script, `<script><!-- ... --></script>`, is read.
- Inside a `noscript`, no comment, no text element's text and no attribute's value holds an end tag of `noscript`, as the document spells it. Where scripts run, a browser reads a `noscript` as raw text, and that end tag would end it.
- Inside an `svg` or a `math`, no text element's text holds a `<` that begins markup, and no raw text holds an `&` that *may begin a reference*: one that an ASCII letter, a digit or `#` follows. A browser reads those elements' content there as it reads any other element's (HTML §13.2.6.5), and reads a named reference without its `;` (HTML §13.2.5.77, §13.2.5.78). It reads text again inside a `foreignObject`, a `desc` and the standard's other integration points; these rules hold there too.
- Inside a `select`, the same two rules hold of every text element but `script` and `textarea`. HTML 5.2 (§8.2.5.4.16) has a browser ignore the other start tags there, and read what follows them as markup. The HTML standard no longer has that rule, and a browser that follows it reads the text as text; the document can reach one that does not.
- There is no `frameset`, and no `col` *directly in* a `template`: one whose parent is the `template`, `base`, `basefont`, `bgsound`, `link` and `meta` elements between them aside. After either, a browser ignores the start tags of most elements, text elements among them (HTML §13.2.6.4.12, §13.2.6.4.16, §13.2.6.4.18 to §13.2.6.4.21). A `col` in a `colgroup` is read.

The rules look at the characters and not at what they mean, so `a&&b` in a script inside an `svg` is refused and `a && b` is read.

**Failures.** A document that does not follow these rules is an `Err`, and the `Err` names the first place, reading from left to right, where it fails. A tag, a comment and a text element's text are each read to their end before they are judged, by the rows below in their order. `<n>` is the position of the first byte of the construct named, and `<x>` and `<y>` are tag names as read.

| Document | `Err` |
|---|---|
| an element still open at the end of the input | `html_parse: <x> at byte <n> is not closed` (the innermost open element, at its start tag) |
| an `end_tag` with a void name | `html_parse: </x> at byte <n> closes a void element, which has no end tag` |
| an `end_tag` with no element open | `html_parse: </x> at byte <n> has no open element to close` |
| an `end_tag` whose name is not the open element's | `html_parse: </x> at byte <n> does not close <y>, the open element` |
| the start tag of a `plaintext` element | `html_parse: <plaintext> at byte <n> can never be closed` |
| the start tag of a `frameset`, or of a `col` directly in a `template` | `html_parse: <x> at byte <n> makes a browser ignore the elements after it` |
| the start tag of a text element, a `noscript`, a `select` or a `template` that ends with `/>` | `html_parse: <x> at byte <n> is not closed by its "/>"` |
| a tag with no `>` before the end of the input | `html_parse: the tag at byte <n> is not closed` |
| a character the tag grammar does not allow where it stands (`<a / b>`, `<a x="1"y>`, `<o:p>`, U+000B) | `html_parse: unexpected "<c>" at byte <n> in a tag` |
| the same attribute name twice in one tag | `html_parse: the attribute <name> appears twice in the tag at byte <n>` |
| `</` not followed by an ASCII letter | `html_parse: "</" at byte <n> does not begin an end tag` |
| `<!` followed by neither `--` nor a doctype (`<![CDATA[`, `<!DOCTYPE>`) | `html_parse: "<!" at byte <n> begins neither a comment nor a doctype` |
| `<?` | `html_parse: "<?" at byte <n> begins a processing instruction, which HTML does not have` |
| a doctype inside an element, after an element or text that is not whitespace (a byte order mark is not), or after another doctype | `html_parse: the doctype at byte <n> is not at the start of the document` |
| a doctype with no `>` before the end of the input | `html_parse: the doctype at byte <n> is not closed` |
| a comment whose text starts with `>` or `->`, or that holds `--!>` before its `-->` | `html_parse: "<t>" at byte <n> ends a comment early`, `<t>` being the one of those three that stands first |
| a comment with no `-->` | `html_parse: the comment at byte <n> is not closed` |
| `<script` after a `<!--` in a script | `html_parse: "<script" at byte <n> follows "<!--" in a script, which hides the script's end tag` |
| an end tag of `noscript` in an attribute's value, a comment or a text element's text inside a `noscript` | `html_parse: "</noscript" at byte <n> ends the open <noscript> early` |
| a `<` that begins markup in the text of a text element inside an `svg` or a `math`, or of one but `script` and `textarea` inside a `select` | `html_parse: "<" at byte <n> begins markup in the text of <x> inside <svg>, <math> or <select>` |
| an `&` that may begin a reference in a raw text in those places | `html_parse: "&" at byte <n> may begin a reference in the text of <x> inside <svg>, <math> or <select>` |
| `&#` not followed by digits and `;`, or `&#x` not followed by hexadecimal digits and `;` | `html_parse: "&#" at byte <n> does not begin a numeric reference ending in ";"` |

In the unexpected-character sentence `<c>` is the character itself when it is printable ASCII, and otherwise its code point in Vera's string escape form (`\u{E9}`, `\u{1}`). Each sentence is the whole `Err` string, and `html_parse` returns no other `Err`.

<!-- vera:skip-parse category="FRAGMENT" reason="html_to_string" -->
```vera
public fn html_to_string(@HtmlNode -> @String)
  requires(vera_html_writable(@HtmlNode.0))
  ensures(true)
  effects(pure)
```

Writes a tree as HTML:

- `HtmlDocument(doctype, nodes)` is `<!DOCTYPE `, the doctype's text and `>` when it has one, then its nodes written in order.
- `HtmlText(s)` is `s` with `&`, `<` and `>` written as `&amp;`, `&lt;` and `&gt;`, except that the text of an element whose content is raw text is written unchanged.
- `HtmlComment(s)` is `<!--`, then `s`, then `-->`.
- `HtmlElement(name, attrs, children)` is `<`, the name, and for each attribute in the map's order a space, its name, `="`, its value with `&`, `<`, `>` and `"` written as `&amp;`, `&lt;`, `&gt;` and `&quot;`, and `"`; then `>`. An element with a void name and no children ends there. Any other element continues with its children written in order and then `</`, the name and `>`, so a void-named element a program builds with children is written with an end tag, which `html_parse` refuses, rather than losing the children.

Names are written as they are held. The void names are compared byte for byte, so an element a program names `BR` is not void.

`html_to_string` writes only a tree in which nothing the tree holds is read as markup it is not: every name is read as one whole name, no text ends its element, no attribute value ends its attribute and no comment or doctype ends early, so nothing breaks out of the place it is written. That is its `requires`, over `vera_html_writable`, a function of the library's own (Section 9.1.2), and it holds when all of these hold:

- An `HtmlDocument` is the tree itself, never a node inside another, and its doctype holds no `>`.
- Every element's name is a `NAME`, in either case, and none is `plaintext`, `frameset` or a `col` directly in a `template`. Every attribute's name is an `ATTR_NAME`, in either case.
- Every child of a text element is an `HtmlText`. A tokenizer would read any other child as the element's text.
- An element's raw text, its texts written one after another, holds no end tag of the element's name. Such a text would end the element, and a parser would read what follows it as markup. A text of `textarea` or `title` is written escaped, so it cannot.
- A comment's text does not start with `>` or `->`, and holds no `-->` and no `--!>`. Each would end the comment early.
- A comment and an element's raw text follow the rules `html_parse` holds them to inside a `noscript`, an `svg`, a `math` and a `select`, and a `script`'s raw text its own (above). An attribute's value and a text of `textarea` or `title` are written escaped, so they do. Every name in these rules is read in any mix of ASCII case.

A call on a tree that fails one of them, such as `HtmlElement("a", map_insert(map_new(), "x\"y", "1"), [])`, `HtmlElement("script", map_new(), [HtmlText("x</script>")])` or `HtmlElement("textarea", map_new(), [HtmlElement("b", map_new(), [])])`, is a precondition violation at the call. It is checked at run time where the verifier cannot prove it, and no text is written for it. A near miss is written as it is held: `</scriptx`, `</ script`, `< /script>` and `</style>` do not end a `script`.

**The round trip.** For every document `html_parse` accepts, with the tree `t`, `html_to_string` accepts `t`, and `html_parse(html_to_string(t))` is `Ok(t)`. The string can differ from the document: names are written in lower case, values in double quotes, references as the characters they stand for, and the doctype first.

A tree a program builds that `html_to_string` accepts is read back as the same tree when it is an `HtmlDocument` that `html_parse` could return. One is not when a name is not in lower case, two attribute names differ only in case, a void-named element has children, an `HtmlText` is empty or stands next to another, or a doctype starts with whitespace. A tree that is not an `HtmlDocument` is read back inside one.

A browser that reads what `html_to_string` writes as a document reads no string in it as markup, and can still build another tree from it. A program that puts the string inside other markup answers for the elements around it. It ends a `p` when another starts, moves misplaced table content, drops a line end just after `<textarea>` or `<pre>`, reads U+000D as U+000A, and drops or replaces U+0000.

**Query and extraction operations:**

<!-- vera:skip-parse category="FRAGMENT" reason="html_query" -->
```vera
public fn html_query(@HtmlNode, @String -> @Result<Array<HtmlNode>, String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns every element in the tree, the node itself included, that the selector matches, in document order (a node before its children, children in order), each once. The selector's grammar:

```ebnf
selector  = WS* compound (WS+ compound)* WS*
compound  = IDENT | "." IDENT | "#" IDENT | "[" IDENT "]"
```

`WS` is one whitespace character. `IDENT` is one or more characters that are ASCII letters, digits, `-` or `_`, or are not ASCII. `x` matches an element whose name is exactly `x`; `.x` one whose `class` attribute, split at runs of whitespace, holds `x`; `#x` one whose `id` attribute is exactly `x`; `[x]` one that has an attribute named exactly `x`. Names compare byte for byte, so `A` does not match an element `html_parse` read as `a`. A selector of several compounds, `c1 c2 ... ck`, matches an element that `ck` matches when it has ancestors within the tree, each a proper ancestor of the next, that `c1`, ..., `c(k-1)` match: whitespace is the descendant combinator. Only an `HtmlElement` is matched: an `HtmlDocument` is never a result, though its elements are searched. A selector the grammar does not read is an `Err`, never an empty array:

| Selector | `Err` |
|---|---|
| empty, or only whitespace | `html_query: the selector is empty` |
| `.`, `#` or `[` not followed by an `IDENT`, or `[` and an `IDENT` not followed by `]` | `html_query: "<c>" at byte <n> is not followed by a name` |
| any other character the grammar does not allow where it stands (`>`, `*`, `:`, `,`, a second simple selector in one compound) | `html_query: unexpected "<c>" at byte <n> in the selector` |

`<n>` is the position of `<c>` in the selector, and `<c>` is written as in `html_parse`'s sentences (`\u{1}`, `\u{7F}`). Each sentence is the whole `Err` string, and `html_query` returns no other `Err`.

<!-- vera:skip-parse category="FRAGMENT" reason="html_text" -->
```vera
public fn html_text(@HtmlNode -> @String)
  requires(true)
  ensures(true)
  effects(pure)
```

The concatenation, in document order, of every `HtmlText` in the tree, the node itself included. Comments and the doctype contribute nothing; the text of `script` and `style` elements is included.

<!-- vera:skip-parse category="FRAGMENT" reason="html_attr" -->
```vera
private fn html_attr(@HtmlNode, @String -> @Option<String>)
  requires(true)
  ensures(true)
  effects(pure)
```

Returns the value of the named attribute if the node is an `HtmlElement` with that attribute present. Returns `None` for any other node, `html_parse`'s `HtmlDocument` included, and for a missing attribute.

The five functions are pure Vera functions in the standard library's source (Section 9.1.2), compiled into a module that reaches them. Trees nest to any depth and a document of any length is read while the program has memory for them. Each function's time and memory grow linearly with the size of what it reads: the document for `html_parse`, the tree for `html_to_string` and `html_text`, and the tree times the number of compounds for `html_query`.

**Design note.** The `HtmlNode` ADT is intentionally simple compared to a full DOM. It captures the structural essence of HTML documents without modelling CSS, JavaScript, or DOM events. The parser reads the HTML a program or a careful author writes: every element closed and each attribute written once. A browser also reads markup that omits end tags or misnests them, by repairs that depend on which elements are involved. A document that relies on those repairs is refused, with the place it fails, rather than read into a tree that two readers would draw differently.

## 9.8 Abilities

> **Status: Implemented.** Four built-in abilities (`Eq`, `Ord`, `Hash`, `Show`) are fully compilable, each for the types Section 9.8.1 lists. `Eq` derivation is **structural** ([#773](https://github.com/aallan/vera/issues/773)): a simple enum, or an ADT every field of which is itself `Eq` (an `Eq` primitive, `String` included and compared by content, or a nested `Eq` ADT, compared recursively, including recursive types), supports `Eq` automatically. Fields with no `Eq` semantics (`Array`, `Map`, host handles) make the ADT non-derivable. `Show` and `Hash` derive **structurally** for composite types too ([#911](https://github.com/aallan/vera/issues/911)): ADT, `Tuple`, `Option`, `Result`, and `Array`, recursing into each field/element by its own `show`/`hash` (see §9.8.2), including directly-recursive ADTs (`List<T>`, `Tree<T>`), which lower to a generated self-calling helper ([#924](https://github.com/aallan/vera/issues/924)). The built-in `Ordering` ADT (`Less`, `Equal`, `Greater`) is available for `Ord`'s `compare` operation.

Vera supports restricted abilities for constraining type variables in generic functions. To support practical generic programming (sorting, hashing, serialisation), type variables need constraints. Vera adopts restricted abilities rather than full typeclasses:

<!-- vera:skip-check category="ILLUSTRATIVE" code="E185 E185" reason="the built-in Eq and Ord abilities' interfaces, shown as declarations beside a use; a program declaring either is refused" -->
```vera
ability Eq<T> {
  op eq(T, T -> Bool);
}

ability Ord<T> {
  op compare(T, T -> Ordering);
}

public forall<T where Eq<T>> fn contains(@Array<T>, @T -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  exists(@Nat, array_length(@Array<T>.0), fn(@Nat -> @Bool) effects(pure) {
    eq(@Array<T>.0[@Nat.0], @T.0)
  })
}
```

Key design points:

1. **No higher-kinded types.** No `Functor`, `Monad`, or `Applicative`. Abilities are first-order only: `Eq<T>`, not `Mappable<F>` where `F` is a type constructor. This preserves decidable type checking and prevents the abstraction hierarchy that makes code harder for LLMs to generate correctly.

2. **Built-in abilities** are auto-derivable for ADTs composed of types that already support them: `Eq`, `Hash`, `Encode`, `Decode`, `Show`; `Ord` is not (§9.8.1). If all fields of an ADT support `Eq`, the ADT supports `Eq` automatically. Four abilities are built-in: `Eq`, `Ord`, `Hash`, and `Show`; `Encode` and `Decode` are not implemented.

3. **User-defined abilities** may be declared, first-order like the built-in ones, but no declaration implements an ability for a type, so no type satisfies one: a call to a user-declared ability's operation and a `where` constraint naming one are checker errors (**E340**). Abilities as implemented are the constraints the four built-in abilities satisfy.

4. **`ability` declarations** look like `effect` declarations (using `op` for operations), keeping the language syntactically consistent.

5. **Constraint syntax** uses `forall<T where Ability<T>>`, consistent with the placeholder noted in Chapter 2, Section 2.7.1. A constraint holds for every type the generic is instantiated at: the checker holds it against the type arguments it infers at each call, and at each call those instances make in turn, and refuses a type that does not satisfy it at the call that chooses it (**E613**), naming the chain of instances from that call. An ability operation, `==` or `!=` on a value of a type parameter that carries no constraint is held to the same rule in each instance, and refused at the same call.

This design draws on Roc's abilities (no HKTs by design, auto-derivable) and Gleam's validation that useful languages need not have typeclasses.

Ability **operation** names form one namespace across every ability in scope, the built-in abilities included: a bare call `size(x)` names the operation and not its ability. A second declaration of an operation name, in the same ability or another, is refused (**E184**, §8.5.5). A user ability named after a built-in ability, or an operation named after a built-in ability's operation, is refused as well (**E185**): code generation compiles `eq`, `compare`, `hash` and `show` against the built-in whatever a declaration says.

An ability's operation is called bare: at a type that satisfies the ability, or through a `where` constraint in a generic body, where code generation compiles it for each instantiation. A qualifier names an effect, so a qualified call such as `Eq.eq(1, 1)` is a checker error (**E340**), and its fix is the bare call, `eq(1, 1)`.

### 9.8.1 Built-in Abilities

Four abilities are built into the language. Each is auto-satisfied for primitive types and (where noted) for ADTs composed of satisfying types. The declarations below show their interfaces; the abilities are in scope in every program, and a program that declares one of them is refused (**E185**).

<!-- render_lists:begin ability-types -->
- `Eq`: `Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte` and `Unit`; a data type each of whose fields has a type that satisfies `Eq`.
- `Ord`: `Int`, `Nat`, `Float64`, `String` and `Byte`.
- `Hash`: `Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte` and `Unit`; `Array` or `Tuple` of types that satisfy `Hash`; a data type each of whose fields has a type that satisfies `Hash`.
- `Show`: `Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte`, `Unit` and `Decimal`; `Array` or `Tuple` of types that satisfy `Show`; a data type each of whose fields has a type that satisfies `Show`.
<!-- render_lists:end ability-types -->

A refinement satisfies what the type it refines does. No other type satisfies an ability: a function type satisfies none, and neither does a `Map` or a `Set`, so a data type with a field of one, `Json` for example, derives none.

**Eq\<T\>**: equality comparison.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E185" reason="the built-in Eq ability's interface; a program declaring it is refused" -->
```vera
ability Eq<T> {
  op eq(T, T -> Bool);
}
```

Operation: `eq(@T, @T -> @Bool)`. Returns `true` if the two values are structurally equal.

An ADT whose constructors contain only Eq-satisfying field types satisfies it by derivation (§9.8.2). Simple enums (all-nullary constructors) always satisfy Eq.

**Ord\<T\>**: ordering comparison.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E185" reason="the built-in Ord ability's interface; a program declaring it is refused" -->
```vera
ability Ord<T> {
  op compare(T, T -> Ordering);
}
```

Operation: `compare(@T, @T -> @Ordering)`. Returns `Less`, `Equal`, or `Greater`.

The `Ordering` ADT is a built-in type:

<!-- vera:skip-check category="ILLUSTRATIVE" code="E158" reason="the prelude's own declaration of a reserved name, shown as the compiler injects it (#1469)" -->
```vera
public data Ordering {
  Less,
  Equal,
  Greater
}
```

The types that satisfy it are the orderable types, on which the ordering operators `<` / `>` / `<=` / `>=` are defined (Chapter 4, Section 4.5). On each of them `compare` is a total order: for every `a` and `b` exactly one of `Less`, `Equal` and `Greater` is returned, `compare(a, b)` is `Less` exactly where `compare(b, a)` is `Greater`, and `Less` and `Equal` are each transitive. On `Int`, `Nat`, `Byte` and `String` it is the three-way if-chain `a < b ? Less : (a == b ? Equal : Greater)` (Chapter 6, Section 6.4).

On `Float64` it is the same chain over the numbers, `-0.0` and `0.0` `Equal`, with every NaN one value that sorts after every number: `compare(nan(), x)` is `Greater` and `compare(x, nan())` is `Less` for every `x` that is not a NaN, and `compare(a, b)` is `Equal` for any two NaNs, whatever their bit patterns. This is the order a `Map` or `Set` key is compared in (Section 9.4.3). `compare` and `==` therefore differ on a NaN alone: `compare(nan(), nan())` is `Equal` where `nan() == nan()` is `false`, and `<` and `>` stay IEEE 754's comparisons, `false` with a NaN operand (Section 4.5). Sort `Float64` values with `compare`, not with `<`: `array_sort_by` over `[3.0, nan(), 1.0, 2.0]`, with a comparator that returns `compare` of its two arguments, puts the NaN last, and `show` of the result is `[1.0, 2.0, 3.0, nan]` ([#1978](https://github.com/aallan/vera/issues/1978)).

A user-defined ADT is **not** Ord-derivable (unlike `Eq` / `Hash` / `Show`, which derive structurally for composite types). It has no defined total order, and neither does `Bool`. `compare` on a non-orderable operand (any ADT, or `Bool`) is rejected at check time with E242, mirroring the E143 rejection of a direct `<` on the same operand ([#921](https://github.com/aallan/vera/issues/921)).

**Hash\<T\>**: hashing.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E185" reason="the built-in Hash ability's interface; a program declaring it is refused" -->
```vera
ability Hash<T> {
  op hash(T -> Int);
}
```

Operation: `hash(@T -> @Int)`. Returns a deterministic integer hash of the value, the same in every run: a `String`'s is FNV-1a over its UTF-8 bytes. Two values `eq` calls equal hash alike. A `Float64` is hashed in the canonical form a `Map` key is (Section 9.4.3), `-0.0` as `0.0` and every NaN as one NaN, so `hash(-0.0) == hash(0.0)` and every NaN has one hash whatever its bit pattern; a composite's derived hash (Section 9.8.2) hashes each `Float64` field or element the same way, so `hash(Some(-0.0)) == hash(Some(0.0))` ([#1978](https://github.com/aallan/vera/issues/1978)). The keyed hash a `Map` or `Set` gives a `String` key (Section 9.4.3) is the collection's own and does not change it.

A composite type whose fields or elements all satisfy `Hash` satisfies it by derivation (§9.8.2). `hash` of a type that does not satisfy `Hash` is a checker error (**E244**): `Decimal` does not, and neither does a composite that holds one.

**Show\<T\>**: string representation.

<!-- vera:skip-check category="ILLUSTRATIVE" code="E185" reason="the built-in Show ability's interface; a program declaring it is refused" -->
```vera
ability Show<T> {
  op show(T -> String);
}
```

Operation: `show(@T -> @String)`. Returns a human-readable string representation.

A composite type whose fields or elements all satisfy `Show` satisfies it by derivation (§9.8.2). `show` of a type that does not satisfy `Show` is a checker error (**E244**). `show(@Decimal)` is backed by `decimal_to_string` (§9.7.2).

`show(@Byte)` is backed by `byte_to_string` and prints the byte's value in decimal, `"0"` to `"255"`, as `show(@Nat)` prints a number ([#509](https://github.com/aallan/vera/issues/509)).

`show(@Float64)` is backed by `float_to_string` and prints its text: the shortest decimal that reads back as the value, `"0.0"` for either zero, and `"nan"`, `"inf"` and `"-inf"` for the non-finite classes (§9.6.11, [#857](https://github.com/aallan/vera/issues/857), [#1978](https://github.com/aallan/vera/issues/1978)), with the same bytes in both the Python and browser runtimes. It never traps.

### 9.8.2 ADT Auto-Derivation

For `Eq`, ADTs are automatically derivable when all constructor fields are Eq-satisfying types. The compiler generates structural equality: compare tags first, then compare fields pairwise.

Simple enums (ADTs with only nullary constructors) always satisfy `Eq`. Equality reduces to tag comparison.

ADTs with `String` fields derive `Eq` by content, and nested-ADT fields recurse into the nested ADT's own equality, including recursive and mutually-recursive types ([#773](https://github.com/aallan/vera/issues/773)). `Array`, `Map`, `Set`, host-handle, function, and tuple fields are non-derivable. `==` / `!=` (and the `eq` ability operation) is the surface spelling of `Eq`, so a non-Eq-derivable operand (a function value, an `Array` / `Map` / `Set` / `Tuple`, or a composite with such a field) is rejected at check time with E243 ([#928](https://github.com/aallan/vera/issues/928)), mirroring the E242 rejection of `compare` / ordering on a non-orderable operand. An `Eq` constraint over a non-derivable type on the generic path is likewise rejected, with E613 at the call that instantiates it.

`Show` and `Hash` also derive **structurally** for composite types ([#911](https://github.com/aallan/vera/issues/911)): user ADTs, `Tuple`, `Option`, `Result`, and `Array`, recursing into each field/element by its own `show`/`hash`.

`show` renders a composite value using its constructor syntax:

| Type | Rendering |
|------|-----------|
| ADT nullary constructor | `Ctor` (bare name) |
| ADT with fields | `Ctor(f0, f1, …)`, each field by its own `show` |
| `Tuple` | `(a, b, …)` |
| `Option` | `Some(x)` / `None` |
| `Result` | `Ok(x)` / `Err(e)` |
| `Array` | `[e0, e1, …]` (empty: `[]`) |

Fields are separated by `, ` (comma + space). A `String` field renders as its raw content (no surrounding quotes), consistent with `show` on a `String` being the identity. Nesting recurses to arbitrary finite depth (ADT-of-ADT, `Option`-of-`Tuple`, `Array`-of-composite).

`hash` on a composite is deterministic: it seeds with the constructor tag (or, for an `Array`, its length) and folds each field/element hash in FNV-style, so distinct constructors and distinct field values hash differently.

A directly self-referential recursive ADT (`List<T>`, `Tree<T>`) `show`/`hash`es via a **generated self-calling helper function** ([#924](https://github.com/aallan/vera/issues/924)): one `$show_<type>` / `$hash_<type>` per recursive type, recursing over the finite value at run time (mirroring how structural `Eq` derives one `$eq_<type>` helper). A composite whose element/field types still cannot be resolved at the `show`/`hash` site (for example a *generic* mutually-recursive ADT whose type argument is buried in a nested generic field, `Grove(Rose<T>, Forest<T>)`, the same type-argument-recovery limitation `Eq` shares) is skipped rather than mis-rendered.

### 9.8.3 Compilation Strategy

Ability operations are compiled via two mechanisms:

1. **AST-level rewriting** (Pass 1.6): `eq(a, b)` is rewritten to `a == b`. `compare(a, b)` is a call: `a` is evaluated once, then `b` once, as every call's arguments are (Chapter 4, Section 4.11), and the if-chain `if a < b then Less else if a == b then Equal else Greater` is then read over the two values, or, on `Float64` operands, `if a < b then Less else if a == b then Equal else if b == b then Greater else if a == a then Less else Equal` (a NaN is the one value not equal to itself, §9.8.1). An operand that performs an effect performs it once, whatever the result ([#2004](https://github.com/aallan/vera/issues/2004)). This reuses existing comparison codegen, and the verifier reasons over the same chain (Chapter 6, Section 6.4).

2. **WASM-level dispatch**: `show(x)` and `hash(x)` are dispatched at WASM generation time based on the inferred type of the argument, routing to type-specific implementations (e.g., `int_to_string` for Int, FNV-1a for String hashing). For a composite argument the dispatch recurses over the value's layout (tag at offset 0, then each field at its concrete offset), rendering / folding each field by its own `show`/`hash`, the same structural traversal `Eq` uses.

## 9.9 Limitations

The standard library and built-in effects have the following limitations, each tracked as a GitHub issue:

<!-- render_lists:begin limitations -->
| Limitation | Issue |
|-----------|-------|
| No date or time handling beyond `IO.time` (no ISO 8601 parsing, formatting, or arithmetic) | [#233](https://github.com/aallan/vera/issues/233) |
| No cryptographic primitives (hashing, HMAC) | [#235](https://github.com/aallan/vera/issues/235) |
| No CSV parsing or generation | [#236](https://github.com/aallan/vera/issues/236) |
| `Http`: fixed request headers, no custom header support; `Http`: response status codes are not accessible; `Http`: no per-request timeout control; `Http`: browser runtime uses deprecated synchronous XMLHttpRequest; `Http`: GET and POST only, no PUT, PATCH, or DELETE | [#351](https://github.com/aallan/vera/issues/351) |
| `Inference.complete`: `max_tokens` and `temperature` are not configurable; `Inference`: no `embed` operation (vector embeddings); `Inference`: no user-defined handlers (`handle[Inference]` is rejected); Host imports cannot return `Array<Float64>` (`alloc_result_ok_float_array` infrastructure) | [#370](https://github.com/aallan/vera/issues/370) |
<!-- render_lists:end limitations -->
