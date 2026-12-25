# Examples

This document walks through Vera's key features with working code examples. Every example links to a runnable file in the `examples/` directory. For the complete language reference, see [SKILL.md](SKILL.md).

## Contracts the compiler proves

`requires(@Int.1 > 0)` means this function cannot be called with a divisor that is not positive, so its division can neither divide by zero nor overflow. `vera verify` checks every call site to prove the precondition holds: a divisor the verifier can witness as not positive is refused with an `E501` error and a counterexample, and only a divisor it can neither prove positive nor witness otherwise falls to a runtime guard (`E532`).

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

> [`examples/safe_divide.vera`](examples/safe_divide.vera): run with `vera run examples/safe_divide.vera --fn safe_divide -- 3 10`

## Refinement types: constraints at the type level

A type can hold a predicate. `PosInt` is an integer the compiler has proved is positive, not any `Int`. `NonEmptyArray` is an array the compiler has proved is non-empty. Indexing into it is safe by construction.

<!-- vera:run fn="safe_divide" args="10 2" stdout="5" -->
```vera
type PosInt = { @Int | @Int.0 > 0 };
type Percentage = { @Int | @Int.0 >= 0 && @Int.0 <= 100 };
type NonEmptyArray = { @Array<Int> | array_length(@Array<Int>.0) > 0 };

public fn safe_divide(@Int, @PosInt -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 / @PosInt.0
}

private fn head(@NonEmptyArray -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @NonEmptyArray.0[0]
}
```

> [`examples/refinement_types.vera`](examples/refinement_types.vera): run with `vera run examples/refinement_types.vera --fn test_refine`

## Algebraic data types and pattern matching

User-defined types with recursive structure. `decreases(@List<Int>.0)` is a termination proof: the compiler verifies that the argument shrinks on every recursive call.

<!-- vera:no-run category="non-scalar-entry" reason="its exported functions take List parameters" -->
```vera
private data List<T> {
  Nil,
  Cons(T, List<T>)
}

public fn sum(@List<Int> -> @Int)
  requires(true)
  ensures(true)
  decreases(@List<Int>.0)
  effects(pure)
{
  match @List<Int>.0 {
    Nil -> 0,
    Cons(@Int, @List<Int>) -> @Int.0 + sum(@List<Int>.0)
  }
}
```

> [`examples/list_ops.vera`](examples/list_ops.vera): run with `vera run examples/list_ops.vera --fn test_list`

## Effects: explicit state, no hidden mutation

Vera is pure by default. State changes must be declared as effects. `effects(<State<Int>>)` says this function reads and writes an integer. The `ensures` clause specifies exactly how the state changes. A handler provides the state itself. `run_counter` handles the effect, so it is pure.

<!-- vera:run fn="run_counter" stdout="3" -->
```vera
public fn increment(@Unit -> @Unit)
  requires(true)
  ensures(new(State<Int>) == old(State<Int>) + 1)
  effects(<State<Int>>)
{
  let @Int = get(());
  put(@Int.0 + 1);
  ()
}

public fn run_counter(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    put(0);
    put(get(()) + 1);
    put(get(()) + 1);
    put(get(()) + 1);
    get(())
  }
}
```

> [`examples/effect_handler.vera`](examples/effect_handler.vera): run with `vera run examples/effect_handler.vera --fn run_counter`

## Exceptions as effects

The `Exn<E>` effect models exceptions with a typed error value. Unlike most languages, exceptions are explicit in the type signature and must be handled by the caller. The handler catches the thrown value and returns a fallback, so `safe_div` is pure because the effect has been discharged.

<!-- vera:run fn="safe_div" args="10 0" stdout="-1" -->
```vera
private fn checked_div(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  if @Int.1 == 0 then { throw(0 - 1) } else { @Int.0 / @Int.1 }
}

public fn safe_div(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] {
    throw(@Int) -> { @Int.0 }
  } in {
    checked_div(@Int.0, @Int.1)
  }
}
```

> [`examples/effect_handler.vera`](examples/effect_handler.vera): run with `vera run examples/effect_handler.vera --fn safe_div -- 10 0`

## String interpolation and async

`IO.print` is an effect operation. The `\(@Int.0)` syntax interpolates values into strings, auto-converting primitive types. `effects(<IO, Async>)` declares both IO and async effects; the compiler rejects any call to this function from a context that does not permit both.

<!-- vera:run fn="main" stdout="roundtrip(42) = 42" -->
```vera
private fn roundtrip(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0)
  effects(<Async>)
{
  let @Future<Int> = async(@Int.0);
  await(@Future<Int>.0)
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO, Async>)
{
  let @Int = roundtrip(42);
  IO.print("roundtrip(42) = \(@Int.0)");
  ()
}
```

> [`examples/async_futures.vera`](examples/async_futures.vera): run with `vera run examples/async_futures.vera`

The scalar `async(@Int.0)` above evaluates **eagerly**: `Future<T>` has `T`'s representation with no runtime overhead, and `await` unwraps it in place. A direct whitelisted Http call under `async` (`async(Http.get(url))` or `async(Http.post(url, body))` with a call-free argument) runs **concurrently** in the native runtime: each request is issued on a host worker thread at the `async(...)` point, so firing several then awaiting them overlaps the round-trips. Every other shape stays eager, and the browser runtime is always eager (spec-conformant).

```vera
private fn fetch_both(@String, @String -> @Bool)
  requires(true)
  ensures(true)
  effects(<Http, Async>)
{
  let @Future<Result<String, String>> = async(Http.get(@String.1));
  let @Future<Result<String, String>> = async(Http.get(@String.0));
  let @Result<String, String> = await(@Future<Result<String, String>>.1);
  let @Result<String, String> = await(@Future<Result<String, String>>.0);
  true
}
```

> [`examples/async_http_fanout.vera`](examples/async_http_fanout.vera): run with `vera run examples/async_http_fanout.vera` (requires network). It folds the two `Result` outcomes into a status code whose `0..3` range `vera verify` discharges statically.

## Recursion as iteration

Vera has no `for` or `while` loops; iteration is recursion. The `loop` function calls itself with `@Nat.0 + 1` until it reaches the bound. This is the standard Vera pattern for counted iteration.

`fizzbuzz` is `effects(pure)`, so the verifier can reason about it with SMT. `loop` has `effects(<IO>)` because it prints. `main` calls `loop` and also has `effects(<IO>)`. The effect annotations propagate up the call chain but never contaminate the pure classifier.

The contract `requires(@Nat.0 <= @Nat.1)` on `loop` ensures the function is only called with valid bounds. Since the recursive call passes `@Nat.0 + 1` where `@Nat.0 < @Nat.1`, the precondition is maintained at every step.

<!-- vera:run fn="fizzbuzz" args="15" stdout="FizzBuzz" -->
```vera
public fn fizzbuzz(@Nat -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Nat.0 % 15 == 0 then {
    "FizzBuzz"
  } else {
    if @Nat.0 % 3 == 0 then {
      "Fizz"
    } else {
      if @Nat.0 % 5 == 0 then {
        "Buzz"
      } else {
        "\(@Nat.0)"
      }
    }
  }
}

private fn loop(@Nat, @Nat -> @Unit)
  requires(@Nat.0 <= @Nat.1)
  ensures(true)
  decreases(@Nat.1 - @Nat.0)
  effects(<IO>)
{
  IO.print(string_concat(fizzbuzz(@Nat.0), "\n"));
  if @Nat.0 < @Nat.1 then {
    loop(@Nat.1, @Nat.0 + 1)
  } else {
    ()
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  loop(100, 1)
}
```

> [`examples/fizzbuzz.vera`](examples/fizzbuzz.vera): run with `vera run examples/fizzbuzz.vera`

## Typed Markdown

Vera has a built-in Markdown document type. `md_parse` produces a typed `MdBlock` tree; `md_has_heading` and `md_extract_code_blocks` query its structure. This is for agent workflows where an LLM produces structured output and the contract system validates its shape.

<!-- vera:run fn="main" stdout="Has titleCode blocks: 1" -->
```vera
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Result<MdBlock, String> = md_parse("# Hello\n\n```vera\n42\n```");
  match @Result<MdBlock, String>.0 {
    Ok(@MdBlock) -> {
      if md_has_heading(@MdBlock.0, 1) then {
        IO.print("Has title")
      } else {
        IO.print("No title")
      };
      let @Array<String> = md_extract_code_blocks(@MdBlock.0, "vera");
      IO.print("Code blocks: \(array_length(@Array<String>.0))");
      ()
    },
    Err(@String) -> { IO.print(@String.0); () }
  };
  ()
}
```

> [`examples/markdown.vera`](examples/markdown.vera): run with `vera run examples/markdown.vera`

## JSON: structured data interchange

Vera has a built-in `Json` ADT. `json_parse` parses a JSON string into a typed `Json` value; `json_get`, `json_array_get`, and `json_has_field` query its structure. Pattern matching on `JString`, `JNumber`, `JBool`, etc. extracts typed values with compiler-enforced exhaustiveness.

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

> [`examples/json.vera`](examples/json.vera): run with `vera run examples/json.vera`

## HTTP: network I/O as an algebraic effect

`Http.get` and `Http.post` are effect operations returning `Result<String, String>`. The `<Http>` effect is declared in the signature, making network access explicit. A `handle[Http]` is refused at check (`E340`), so the effect is declared and propagated but not mocked. Compose with `json_parse` for typed API responses.

```vera
private fn fetch_title(@String -> @Result<String, String>)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<Http>)
{
  let @Result<String, String> = Http.get(@String.0);
  match @Result<String, String>.0 {
    Ok(@String) ->
      match json_parse(@String.0) {
        Ok(@Json) ->
          match json_get(@Json.0, "title") {
            Some(@Json) -> Ok(json_stringify(@Json.0)),
            None -> Err("missing title field")
          },
        Err(@String) -> Err(@String.0)
      },
    Err(@String) -> Err(@String.0)
  }
}
```

> [`examples/http.vera`](examples/http.vera): run with `vera run examples/http.vera` (requires network)

## HTML: strict parsing and CSS selector queries

`html_parse` reads an HTML document into a typed `HtmlNode` tree. The parser is strict: a document with an element left open, or closed out of order, is an `Err` naming the tag and its byte offset, never a guessed tree. Query elements with CSS selectors, extract text, and read attributes. `html_query` returns a `Result`: a selector it does not read is `Err`.

```vera
private fn count_links(@HtmlNode -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  match html_query(@HtmlNode.0, "a") {
    Ok(@Array<HtmlNode>) -> array_length(@Array<HtmlNode>.0),
    Err(@String) -> 0
  }
}
```

> [`examples/html.vera`](examples/html.vera): run with `vera run examples/html.vera`

## LLM inference as an algebraic effect

`Inference.complete` sends a prompt to an LLM and returns the completion. The `<Inference>` effect is declared in the signature, so a function typed `effects(pure)` cannot call an LLM. The runtime picks the provider from environment variables.

```vera
private fn classify_sentiment(@String -> @Result<String, String>)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<Inference>)
{
  let @String = string_concat(
    "Classify the sentiment as Positive, Negative, or Neutral: ",
    @String.0);
  Inference.complete(@String.0)
}
```

> [`examples/inference.vera`](examples/inference.vera): run with `VERA_ANTHROPIC_API_KEY=sk-ant-... vera run examples/inference.vera`

## SQL: injection is a compile-time error

The `<DB>` effect runs SQL against a relational database (SQLite, chosen by `VERA_DB_URL`; in-memory by default). The query string must be a **literal**; runtime values reach the database only through `?` placeholders and the params array. Rows come back as `Array<Array<Option<String>>>`: a SQL `NULL` is a `None` cell, distinct from an empty string, and reading a cell goes through `Option`, so the `NULL` case must be matched or explicitly defaulted (`option_unwrap_or`) before the text can be used.

<!-- vera:no-run category="fixture" reason="queries a users table the block does not create" -->
```vera
public fn find_user(@String -> @Result<Array<Array<Option<String>>>, String>)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<DB>)
{
  DB.query("SELECT name, email FROM users WHERE name = ?", [Some(@String.0)])
}
```

Building the query from the parameter instead, as `DB.query(string_concat("SELECT ... WHERE name = '", @String.0), [])` does, fails to compile:

```text
[E207] Error at main.vera, line 6, column 12:

  The SQL argument to 'query' must be a string literal or a concatenation of
  literals, not a runtime-derived value.

  A SQL string assembled from a runtime value — a slot, a function result, or
  a \(expr) interpolation — is the SQL injection vector.  Vera makes it a
  compile-time error: the query text is fixed at compile time and all runtime
  data flows through the ? placeholders and the params array.
```

> [`examples/sqlitedb.vera`](examples/sqlitedb.vera): run with `VERA_DB_URL=sqlite:///examples/sqlitedb.sqlite vera run examples/sqlitedb.vera`

## Conway's Game of Life: putting it all together

A real Vera program: 80×22 grid, three classic patterns interacting, recursive `run_loop` driven by `<IO>` for animation timing.

`next_cell` states Conway's B3/S23 transition rule as a *formal specification* in its `ensures` clause. The verifier discharges it at Tier 1 by symbolic substitution of the body, so an edit that breaks the rule fails verification before it can run.

`step` uses nested `array_mapi` over `array_mapi`, capturing the whole grid into the closure so each cell's transition can read its eight neighbours via `count_neighbors`.  This is the canonical iterative shape, with no manual recursion over indices.

`render` builds the entire frame (banner + grid) as a single string and emits it in one `IO.print`, prefixed with `\u{001B}[H` to home the cursor.  The frame overwrites the previous one in place; `IO.sleep(100)` between frames paces the animation at 10 fps.

```vera
-- Conway's B3/S23 transition rule, formally specified in `ensures`.
private fn next_cell(@Bool, @Nat -> @Bool)
  requires(true)
  ensures(@Bool.result == (@Bool.0 && (@Nat.0 == 2 || @Nat.0 == 3) || !@Bool.0 && @Nat.0 == 3))
  effects(pure)
{
  if @Bool.0 then {
    @Nat.0 == 2 || @Nat.0 == 3
  } else {
    @Nat.0 == 3
  }
}
```

> [`examples/life.vera`](examples/life.vera): run with `vera run examples/life.vera`
