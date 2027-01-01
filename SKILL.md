---
name: vera-language
description: Write programs in the Vera programming language. Use when asked to write, edit, debug, or review Vera code (.vera files). Vera is a statically typed, purely functional language with algebraic effects, mandatory contracts, and typed slot references (`@T.n`) instead of variable names.
---

# Vera Language Reference

Vera is a programming language designed for LLMs to write. It uses typed slot references instead of variable names, requires contracts on every function, and makes all effects explicit.

## Installation

Vera requires Python 3.11 or later. Node.js 22+ is optional: the browser parity tests and the Node.js harness (`vera/browser/harness.mjs`) run on it, and `vera compile --target browser` does not need it.

**Recommended: install from the GitHub source checkout.** The checkout is the full environment this file teaches from: alongside the compiler and the `vera` CLI it has the bundled `examples/`, the conformance suite in `tests/conformance/` (minimal working programs, named by spec chapter and feature), and the specification in `spec/`:

```bash
git clone https://github.com/aallan/vera.git && cd vera
python -m venv .venv && source .venv/bin/activate   # Windows: .venv\Scripts\activate
python -m pip install -e .
```

For an editable source install with the language server, use `python -m pip install -e ".[lsp]"`; see [LSP_SERVER.md](LSP_SERVER.md). Verify the install end to end with the bundled example:

```bash
vera check examples/hello_world.vera    # prints "OK: examples/hello_world.vera"
vera run examples/hello_world.vera      # prints "Hello, World!"
```

**Toolchain only: install the released `veralang` distribution from PyPI.** This installs the `vera` command and all runtime dependencies (Lark parser, Z3 solver, wasmtime), but **not** the examples, conformance programs, or specification, which exist only in the checkout:

```bash
python -m venv .venv && source .venv/bin/activate   # Windows: .venv\Scripts\activate
python -m pip install veralang
vera version
```

For the language server on this route, install `python -m pip install "veralang[lsp]"`.

If you are working on the compiler itself, install development dependencies too:

```bash
python -m pip install -e ".[dev]"
```

> **Platform support**: [README §Supported platforms](README.md#supported-platforms) lists the platforms and Python versions CI tests on, the ones that are out of scope (where install fails at dependency resolution), the workarounds, and the data behind the baseline.
>
> **For agents running in a sandbox** (Claude.ai, Code Interpreter, container-based execution environments, etc.): the steps above work. Sandboxes typically have Python, `git`, `pip`, and outbound network access, which is all Vera needs. **Run the install commands and verify with `vera run examples/hello_world.vera` before concluding that Vera "isn't available." Do not assume the sandbox lacks the toolchain; try it.**
>
> `pip install vera` installs a *different* package from PyPI (an ERAV citizen-science library, unrelated to this Vera). Use the `veralang` distribution or the GitHub source clone shown above; both install the `vera` command.

## Toolchain

See [TOOLCHAIN.md](TOOLCHAIN.md) for the CLI cookbook: driving the toolchain to write, verify, test, run, and debug Vera, plus the `builtins`/`effects`/`errors` introspection commands.

```bash
vera check file.vera              # Parse and type-check (or "OK")
vera check --json file.vera       # Type-check with JSON diagnostics
vera check --quiet file.vera      # Type-check, suppress success output (errors still shown)
vera typecheck file.vera          # Same as check (explicit alias)
vera verify file.vera             # Type-check and verify contracts via Z3
vera verify --json file.vera      # Verify with JSON diagnostics
vera verify --quiet file.vera     # Verify, suppress success output (errors still shown)
vera verify --timeout-ms 60000 file.vera  # Per-query Z3 budget in ms (default 10000; env VERA_Z3_TIMEOUT_MS)
vera compile file.vera                    # Compile to .wasm binary
vera compile --wat file.vera              # Print WAT text (human-readable WASM)
vera compile --json file.vera             # Compile with JSON diagnostics
vera compile --target browser file.vera   # Compile + emit browser bundle (wasm + JS + html)
vera compile --target wasi-p2 file.vera   # Emit a WASI Preview 2 component (IO+Random only)
vera compile --target wasi-p2 --world server file.vera  # wasi:http server component (wasmtime serve)
vera run file.vera                # Compile and execute (calls main)
vera run file.vera --fn f -- 42         # Call function f with Int argument
vera run file.vera --fn f -- 3.14       # Call function f with Float64 argument
vera run file.vera --fn f -- true       # Call function f with Bool argument
vera run file.vera --fn f -- "hello"    # Call function f with String argument
vera run --json file.vera         # Run with JSON output
vera serve file.vera              # Serve handle(Request -> Response) over HTTP (default :8000)
vera serve --port 8080 file.vera  # Serve on a specific port
vera test file.vera               # Contract-driven testing via Z3 + WASM
vera test --json file.vera        # Test with JSON output
vera test --trials 50 file.vera   # Limit trials per function (default 100)
vera test --distrust file.vera    # Also execute proved functions; a failed proved check refutes the proof (E703)
vera test file.vera --fn f        # Test a single function
vera parse file.vera              # Print the parse tree
vera ast file.vera                # Print the AST (parse + transform; no type check)
vera ast --json file.vera         # Print the AST as JSON
vera fmt file.vera                # Format to canonical form (stdout)
vera fmt --write file.vera        # Format in place
vera fmt --check file.vera        # Check if already canonical
vera version                      # Print the installed version (also --version, -V)
vera lsp                          # Serve LSP over stdio: live diagnostics, hover, slot goto,
                                  #   hole completion + agent proof-delta methods (LSP_SERVER.md)
vera builtins [--json]            # List the built-in function registry (no file needed)
vera effects [--json]             # List the effect and ability registry (no file needed)
vera errors [--json]              # List the diagnostic-code registry (no file needed)
pytest tests/ -v                  # Run the test suite
```

`vera run file.vera --fn f -- ...` reads each argument by its parameter's declared type, as `parse_int`, `parse_nat`, `parse_float64` and `parse_bool` read text: `-5`, `1.5e3` and `true`, never `1_000`, `inf`, `TRUE` or `1` for a `Bool`. A `Byte` is a whole number from 0 to 255 and a `String` is the text itself. A parameter of any other type (an `Array`, an `Option`, a `data` value, a function) cannot be written on the command line (E909), so call that function from a `main` that builds the value.

Errors are natural language instructions explaining what went wrong and how to fix it. Feed them back into your context to correct the code.

`vera test` generates Z3 inputs for `Int`, `Nat`, `Bool`, `Byte`, `String`, and `Float64` parameters. The decision is made on each parameter's **resolved** type, not its spelling: a type alias or refinement that resolves to one of those six is generated for like any other, so a parameter spelled `@Count` under `type Count = Nat;` is not skipped for its parameter type, and an alias-spelled `requires` still constrains the inputs. (Trials are what a *Tier 3* contract gets; a signature the verifier proves reports `VERIFIED (Tier 1)` instead, unless `vera test --distrust` runs it too, and one with only trivial contracts is skipped as `trivial contracts only`.) A parameter resolving to an ADT or a function type is skipped with a message naming that resolved type: `type MaybeCount = Option<Nat>` skips with `cannot generate Option<Nat> inputs`. A generic function is skipped as `generic function` before its parameter types are considered at all, so a `forall<T>` signature never reports a per-parameter reason even when every parameter is generable. A generable signature is also skipped when a `requires` conjunct, or a refined parameter's predicate, is outside the SMT layer's decidable fragment, since Z3 could not constrain the generated inputs by it; the skip names the conjunct (`cannot generate inputs satisfying `` `string_length(@String.0) > 0` ``), because running trials the precondition never shaped would report the function's own entry-guard trap as a broken contract. `string_length` over a parameter is the usual trigger (Vera counts UTF-8 bytes and Z3's string theory has no byte-length operator), so compare a `string_length` against a literal where you want the function trialled. `Float64` inputs come from the verifier's own IEEE 754 model, so `vera test` can generate NaN, ±∞ and subnormals where the precondition admits them. A run of 100 trials does not promise one of each, and a passing run does not show that an infinity was tried; to try the special values, test a function whose `requires` admits only them. Strings are capped at 50 characters.

### Browser compilation

`vera compile --target browser` produces a ready-to-serve browser bundle:

```bash
vera compile --target browser file.vera            # Output to file_browser/
vera compile --target browser file.vera -o dist/   # Output to dist/
```

This generates three files: `module.wasm` (the compiled binary), `runtime.mjs` (self-contained JavaScript runtime with all host bindings), and `index.html` (loads and runs the program). Serve the output directory with any HTTP server (`python -m http.server`) and open `index.html`; ES module imports require HTTP, not `file://`.

The JavaScript runtime provides browser-appropriate implementations: `IO.print` writes to the page, `IO.read_line` reads the input it is given or uses `prompt()`, `IO.stderr` captures into a separate buffer, `IO.time` uses `Date.now()`, `IO.sleep` busy-waits (it blocks the main thread, so keep it short in the browser), file IO returns `Result.Err`, and `IO.read_char` reads the input it is given and otherwise returns `Result.Err`, since the browser runtime has no JSPI suspend/resume support. `Http` runs, backed by `XMLHttpRequest`; `Inference` and `DB` return `Err` from every operation, since their credentials would be readable from page source. State, contracts, JSON and Markdown work identically to the Python runtime.

#### IO model: terminal vs browser

The two targets differ at the IO boundary, and writing for one target without thinking about the other produces a program that compiles cleanly to both but only *runs* meaningfully on one:

- **Terminal target** assumes a synchronous IO loop: `IO.sleep(120)` blocks the program for 120 ms, ANSI escape codes (`"\u{1B}[2J\u{1B}[H"` to clear screen + home cursor) drive cursor and colour, and the program drives its own pacing.
- **Browser target** assumes "Vera = pure simulation core, JS = timing and rendering driver".  `IO.sleep` still works numerically but busy-waits on the main thread (freezing the tab); ANSI escape codes render as literal control bytes in the DOM rather than mutating a virtual screen; `IO.print` writes to the page, but the program has no way to *yield* between writes.

The recommended pattern for browser-targeted Vera programs is to **expose pure update functions** (`@Model, @Input -> @Model`, with `Model` and `Input` data types of your own) that JavaScript drives via `requestAnimationFrame`, with Vera computing the next state and JS handling timing + DOM updates.  Two runtime gaps make the pattern harder to use; both are tracked on [#603](https://github.com/aallan/vera/issues/603):

- implement `IO.sleep` against the WebAssembly JavaScript Promise Integration (JSPI) proposal so the WASM call suspends on `setTimeout` instead of busy-waiting.
- interpret a minimal ANSI escape subset in the browser runtime so terminal-style programs (clear-screen, cursor-home, colour) render unchanged.

Terminal Vera programs (animation via `IO.sleep` + cursor control via ANSI) need either a terminal target or a separate browser-shaped variant.  The design point ("pure core, effects at the boundary") is unchanged; only the boundary differs between targets.

### WASI Preview 2 compilation

`vera compile --target wasi-p2` emits a binary WebAssembly *component* that runs under any stock wasip2 host with no Vera bindings: `wasmtime run file.wasm` runs it.  A program with a `handle[Exn<E>]` or a `handle[State<T>]` needs `wasmtime run -W exceptions=y file.wasm`, and the same option on `wasmtime serve`.  The target covers the **IO and Random host families only**; a program using any other host family (Http, Inference, Async, DB) is rejected with a diagnostic naming the family.  A `State<T>` cell is a global of the module, not a host family, so a program with `State` runs in both worlds.  JSON, Markdown, HTML, `Decimal`, the regular expressions and the maths functions are not host families: they are the module's own code, so a program that uses them runs.  `Map` and `Set` are not host families: the module carries their operations, so both worlds run every instance code generation builds; a `Map` or `Set` with an `Array` key, value or element is refused at check (`E135`).  `vera run --target wasi-p2 file.vera` executes the component under the built-in wasip2 host with the usual output/trap reporting.  Divergences inherent to WASI 0.2 (exit codes collapse to 0/1; no structured trap frames) are documented in [spec chapter 13](spec/13-wasi.md).  `--world server` packages a `handle(Request -> Response)` program (the `<HttpServer>` effect) as a `wasi:http/incoming-handler` component that stock `wasmtime serve` runs. Headers work via in-guest String maps; of the IO operations that world implements `IO.print`, `IO.stderr`, `IO.time` and `IO.sleep`, and rejects stdin (`IO.read_line`, `IO.read_char`), the filesystem (`IO.read_file`, `IO.write_file`, `IO.read_bytes`, `IO.write_bytes`), `IO.args`, `IO.get_env` and `IO.exit` (spec §13.7).

To run the WASM directly in Node.js:

```bash
node --experimental-wasm-exnref vera/browser/harness.mjs module.wasm
```

### JSON diagnostics

Use `--json` on `check` or `verify` for machine-readable output:

```json
{"ok": true, "file": "...", "diagnostics": [], "warnings": []}
```

On error, each diagnostic includes `severity`, `description`, `location` (`file`, `line`, `column`), `source_line`, `rationale`, `fix`, `spec_ref`, and `error_code`. The `verify --json` output also includes a `verification` summary (`tier1_verified`, `tier3_runtime` and `total` counts, `assumptions` (the number of unverified `assume` statements, each a W003), and the `timeout_ms` budget the run used) and an `obligations` array, one entry per obligation with `kind`, `status`, `description`, `location` and, when present, `error_code`. The counts are derived from `status`: `verified` counts as Tier 1, `tier3` and `timeout` as Tier 3, and `violated` and `tier3_unguarded` in neither, since each surfaces as a diagnostic instead.

### Error codes

Every diagnostic has a stable code grouped by compiler phase. Every `W` code is a warning; most `E` codes are errors, and a few are warnings (the Tier 3 notes `E520` to `E525`, and the disclosures `E504`, `E506`, `E539`, `E540` and `E543`):

- **W001**: Typed hole (`?`); reports the expected type and available bindings (warning, not error)
- **W002**: `async()` argument evaluates eagerly: its effects fall outside the commutative set (`Http`), so the future is computed sequentially at the `async()` site rather than concurrently (warning, not error)
- **W003**: Unverified assumption: an `assume` statement is taken on trust, not proved (warning, not error)
- **W004**: `vera verify` found a runtime check in the compiled module that no verification record accounts for: the check still runs, and the summary omits it (warning, not error)
- **W005**: `vera verify` did not reconcile the runtime checks, because the program holds typed holes and code generation compiles nothing until they are filled (warning, not error)
- **E001–E009**: Parse errors (missing contracts, unexpected tokens, malformed slot references, bad string escapes)
- **E011–E015**: Import errors (circular import, unresolvable import, a module that fails to parse, a module path that names two files, a file imported by two paths)
- **E020, E021, E023**: Malformed comments: unterminated `{-` (E020) or `/*` (E021), or a `/*` nested inside another (E023; only `{- -}` nests). Each names the delimiter at fault and how to close it.
- **E024**: A source file that is not UTF-8: the byte that does not decode, its offset, line and column, and the `iconv` command that converts the file to UTF-8 (an imported module's E024 is located in the module)
- **E030–E032**: Contract syntax: an `old()`/`new()` argument that is not an effect reference (E030, E031), or a contract clause written after `effects` (E032)
- **E040**: A pipe whose right operand is not a call: `a |> b` needs `b` to be a call with an argument list, such as `a |> f()`
- **E041**: A float literal too large for `Float64`: its nearest `Float64` is not finite (309 or more digits before the point); write `infinity()` where infinity is meant
- **E010**: Transform errors (internal)
- **E1xx**: Type check: core + expressions (type mismatches, slot resolution, operators, declarations, termination)
- **E2xx**: Type check: calls (unresolved functions, argument mismatches, module calls, ability operations)
- **E3xx**: Type check: control flow (if/match, patterns, effect handlers)
- **E5xx**: Verification (contract violations, undecidable fallbacks, primitive-operation safety incl. arithmetic overflow, premise satisfiability, and E541: a runtime-check claim `vera verify` found no check for in the compiled module)
- **E6xx**: Codegen (unsupported features, name collisions, typed holes block compilation); **E699** is an internal compiler error
- **E7xx**: Testing (contract violations, input generation, execution errors, a proof a test run refutes)
- **E8xx**: Run: a program's own failure while it runs (**E800**, a runtime trap: its `trap_kind`, the source backtrace and the kind's fix)
- **E9xx**: Command: the command line's own refusals, not a property of the program (a file not found, an option a command does not take or a value it does not accept, a function `--fn` cannot call, arguments that do not fit the function, a port in use, a missing optional dependency, an output path that cannot be written)

In diagnostic messages, a `?` inside a printed type (`Array<?>`, `Map<String, ?>`) marks a component the checker could not infer. That is a rendering marker for an unknown type, not the typed-hole expression `?` (W001) you write in source.

Common codes you'll encounter:
- **W001**: Typed hole: fill `?` with an expression of the stated type
- **E130**: Unresolved slot reference (`@T.n` has no matching binding)
- **E121**: Function body type does not match return type
- **E200**: Unresolved function call
- **E300**: If condition is not Bool
- **E001**: Missing contract block (requires/ensures/effects)
- **E614**: Program contains typed holes; compile rejected until holes are filled

## Function Structure

Every function has this exact structure. No part is optional except `decreases` and `where`. Visibility (`public` or `private`) is mandatory on every top-level `fn` and `data` declaration.

<!-- vera:skip-parse category="FRAGMENT" reason="Function signature template with @ParamType placeholders" -->
```vera
private fn function_name(@ParamType1, @ParamType2 -> @ReturnType)
  requires(precondition_expression)
  ensures(postcondition_expression)
  decreases(measure_expression)
  effects(effect_row)
{
  body_expression
}
```

The order is fixed: every contract clause first (`requires`, `ensures` and `decreases`, in any order among themselves), then exactly one `effects` clause, then the body.  `requires` and `ensures` may each appear more than once, and repeated clauses are conjoined; a function has at most one `decreases` (`E194`).  A contract clause
written after `effects` is a parse error (`E032`) naming the move.
(`invariant` is a `data` declaration's clause, not a function's.)

Complete example:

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

### Nullary and Unit-taking functions

Vera accepts two equivalent shapes for functions that take no meaningful argument:

<!-- vera:run fn="a" stdout="42" -->
```vera
public fn a(-> @Int)        requires(true) ensures(true) effects(pure) { 42 }
public fn b(@Unit -> @Int)  requires(true) ensures(true) effects(pure) { 42 }
```

At every call site the arity must match the declaration: `a()` calls the nullary form, `b(())` passes a `Unit` value to the Unit-taking form. They cannot be mixed: `a(())` and `b()` are both type errors. Use the nullary form for constants and computations that have no conceptual input; use the Unit-taking form when you want to match the shape of a combinator that expects a `fn(T -> U)` (the callee side of `apply_fn`, see below). Write `main` as `main(@Unit -> @Unit)` with `effects(<IO>)`, the shape spec §5.11 requires; the toolchain does not enforce it, and runs a `main` of any signature.

### Stored function values and `apply_fn`

Functions passed as arguments or stored in `let` bindings use the type form `fn(T -> U) effects(...)`: plain types, no `@`, and the `effects` clause is required. To invoke such a stored value, use `apply_fn`:

```vera
type IntToInt = fn(Int -> Int) effects(pure);

private fn use_fn(@IntToInt, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  apply_fn(@IntToInt.0, @Int.0)
}
```

`apply_fn(f, x)` is the only way to call a function stored as a value; direct application syntax (`f(x)`) is reserved for declared names. The prelude uses this pattern for `option_map`, `option_and_then`, `result_map` etc., where the mapping function is a parameter. See `examples/closures.vera` and `tests/conformance/ch05_closures.vera` for worked examples.

## Function Visibility

Every top-level `fn` and `data` declaration **must** have an explicit visibility modifier. There is no default visibility -- omitting it is an error.

- `public` -- the declaration is visible to other modules that import this one. Only `public` functions are exported as WASM entry points (callable via `vera run`), and one whose row names `State<T>` is not (`E914`). Use for library APIs, exported functions, and program entry points.
- `private` -- the declaration is only visible within the current file/module. Private functions compile but are not WASM exports. Use for internal helpers.

<!-- vera:run fn="exported_api" args="3" stdout="3" -->
```vera
public fn exported_api(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn internal_helper(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + 1
}

public data Color {
  Red,
  Green,
  Blue
}

private data InternalState {
  Ready,
  Done(Int)
}
```

For generic functions, visibility comes before `forall`:

```vera
private forall<T> fn identity(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}
```

Visibility does **not** apply to: type aliases (`type Foo = ...`), effect declarations (`effect E { ... }`), module declarations, or import statements. Functions inside `where` blocks also do not take visibility.

Multiple `requires` and `ensures` clauses are allowed. They are conjunctive (AND'd together):

```vera
private fn clamp_to_range(@Int, @Int, @Int -> @Int)
  requires(@Int.1 <= @Int.0)
  ensures(@Int.result >= @Int.1)
  ensures(@Int.result <= @Int.0)
  effects(pure)
{
  if @Int.2 < @Int.1 then {
    @Int.1
  } else {
    if @Int.2 > @Int.0 then {
      @Int.0
    } else {
      @Int.2
    }
  }
}
```

## Slot References (`@T.n`)

**De Bruijn slot ordering is the most common source of bugs in Vera programs.** Before writing contracts, `ensures` clauses, or body expressions that involve multiple parameters of the same type, run `vera check --explain-slots` to confirm which index maps to which parameter. Do not rely on intuition.

Vera has no variable names. Every binding is referenced by type and index. See [`DE_BRUIJN.md`](DE_BRUIJN.md) for the academic background, deeper examples, and the commutative-operations trap.

<!-- vera:skip-parse category="ILLUSTRATIVE" code="E005" reason="the form of a slot reference, with placeholder names" -->
```vera
@Type.index
```

- `@` is the slot reference prefix (mandatory)
- `Type` is the exact type of the binding, starting with uppercase
- `.index` is the zero-based De Bruijn index (0 = most recent binding of that type)

### Parameter ordering

Parameters bind left-to-right. The **rightmost** parameter of a given type is `@T.0`:

```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.1)
  effects(pure)
{
  @Int.0 + @Int.1
}
-- @Int.0 = second parameter (rightmost Int)
-- @Int.1 = first parameter (leftmost Int)
```

### Mixed types

Each type has its own index counter:

```vera
private fn repeat(@String, @Int -> @String)
  requires(@Int.0 >= 0)
  ensures(true)
  effects(pure)
{
  string_repeat(@String.0, @Int.0)
}
-- @String.0 = first parameter (only String)
-- @Int.0 = second parameter (only Int)
```

### Let bindings push new slots

```vera
private fn example(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = @Int.0 * 2;     -- @Int.0 here refers to the parameter
  let @Int = @Int.0 + 1;     -- @Int.0 here refers to the first let (param * 2)
  @Int.0                      -- refers to the second let (param * 2 + 1)
}
```

### `@T.result`

Only valid inside `ensures` clauses. Refers to the function's return value:

```vera
private fn absolute(@Int -> @Nat)
  requires(@Int.0 > -9223372036854775808)
  ensures(@Nat.result >= 0)
  effects(pure)
{
  if @Int.0 >= 0 then {
    @Int.0
  } else {
    -@Int.0
  }
}
```

The `requires` excludes `-9223372036854775808`, whose magnitude `2^63` no `@Nat` holds.

### Index is mandatory

`@Int` alone is not a valid reference. Always write `@Int.0`, `@Int.1`, etc.

### Debugging slot indices with --explain-slots

**Always run `vera check --explain-slots` before writing contracts or function calls that
involve multiple parameters of the same type.** This is the single most reliable way to avoid
De Bruijn ordering mistakes.

```bash
vera check --explain-slots your_file.vera
```

Output:

```text
Slot environments (index 0 = last occurrence in signature):

  fn divide(@Int, @Int -> @Int)
    @Int.0  parameter 2 (last @Int)
    @Int.1  parameter 1 (first @Int)
```

`where`-block helpers get their own table, indented under their parent:

```text
  fn is_even(@Nat -> @Bool)
    @Nat.0  parameter 1 (only @Nat)
    where fn is_odd(@Nat -> @Bool)
      @Nat.0  parameter 1 (only @Nat)
```

**Read this table before writing any contract or recursive call.** The ordering only matters
when a function has multiple parameters of the same type, and that is when bugs occur.

Example: for `fn divide(@Int, @Int -> @Int)` with the body `@Int.0 / @Int.1`, the contract `requires(@Int.1 != 0)` guards the *first* parameter (the divisor). Confirm this by checking the table: `@Int.1 = parameter 1
(first @Int)`.

**Workflow:**
1. Write the function signature.
2. Run `vera check --explain-slots` to get the slot table.
3. Use the table to write contracts and body expressions with correct `@T.n` indices.
4. If `vera check` reports E130 (unresolved slot), read the `Available bindings:` table in its own fix text. It lists the slot bindings in scope *at that reference* with their `@T.n`,
   including the `let` and `match`-arm ones the signature table cannot show. The table renders
   at most twelve rows and then `; … and K more`, so a scope wider than that shows its first
   twelve bindings and names how many it withheld. `@T.result` is not a slot binding, so it
   never appears there, not even inside `ensures`.

The `--json` flag also works: `vera check --explain-slots --json` emits a `slot_environments`
array, useful when processing diagnostics programmatically.

## Types

### Primitive types

- `Bool`: `true`, `false`
- `Int`: signed 64-bit integer; `+`, `-`, `*`, `abs` and `INT_MIN / -1` trap on overflow, and each has a verifier obligation (E528). Negating an `@Int` is obligated like `0 - x`, so a function that writes `-@Int.0` either excludes `INT_MIN` with a precondition (`requires(@Int.0 > -9223372036854775808)`) or carries a run-time check that traps there. `/` and `%` are Euclidean: the remainder is never negative, so `-7 / 2` is `-4`, `-7 % 2` is `1` and `x % 2 == 1` holds for every odd `x`; `Float64` `%` follows the same rule (`-7.5 % 2.0` is `0.5`). An integer `a % b` is a `Nat` whatever its operands' types, so `let @Nat = @Int.0 % @Int.1` needs no conversion, and `a % b - c % d` is a `Nat` subtraction with an underflow obligation (E502) and a run-time trap: where the difference may be negative, bind one remainder at `@Int` first (`let @Int = a % b;`), or in a contract or refinement predicate write `nat_to_int(a % b) - c % d`. An array literal takes its first element's type, so `[@Int.0 % 2, 0 - 27]` is an `Array<Nat>` and refuses the negative element (E503): write `nat_to_int(@Int.0 % 2)` there
- `Nat`: natural number, the non-negative half of the 64-bit `Int` (`0` to `2^63 - 1`)
- `Float64`: 64-bit IEEE 754 floating-point
- `Byte`: unsigned 8-bit integer (0–255)
- `String`: text
- `Unit`: singleton type, value is `()`. Zero-size and **declaration-only**: a `@Unit` parameter (function or handler-clause op) is legal but reading it (`@Unit.0`) is a checker error (E182), so write the literal `()` instead; and a `let` of a zero-size type (`let @Unit = put(5);`) is a checker error (E183), so call the expression as a statement (`put(5);`). Applies to anything with no runtime representation, including `Future<Unit>`.
- `Never`: bottom type (used for non-terminating expressions like `throw`)

**`Int` and `Nat` are interchangeable in both directions.**  `@Nat <: @Int` is a formal subtyping rule at the *type* level (use a `@Nat` anywhere `@Int` is expected, no `nat_to_int` call), and `@Int <: @Nat` is permitted by the type checker with a verifier-discharged obligation (`@Int.0 >= 0`).  So `array_length` (declared `@Int`) flows into `@Nat` positions without explicit conversion; the verifier proves non-negativity from context or falls back to a runtime check.  Only narrowing has a *value*-level obligation: a `@Nat` is the non-negative half of the i64 an `@Int` is, so widening is the identity, and narrowing requires `>= 0` (`E503`/`E504`).  Runtime guards and verifier obligations correspond at every closure depth (nested closure returns included).  Every `@Int` -> `@Nat` narrowing at a PATTERN BIND or a BOUNDARY is runtime-guarded.  One ARGUMENT site is not, and is disclosed instead: `string_slice`, whose `@Nat` index arguments code generation does not guard because the builtin CLAMPS them to `[0, len]`, so a negative becomes a valid `0` and no invalid `@Nat` propagates.  An index the verifier refutes, such as `string_slice(@String.0, -1, 2)`, is the `E503` error every narrowing gives; one it can neither prove nor refute is disclosed with the `E504` warning.  An array element and a `Map` value take the SIGN guard at their store too.  The refinement PREDICATE (`E505`/`E506`) is a different obligation over an arbitrary predicate rather than a sign, and it is guarded at every construction-position component (a constructor field, a tuple component, an array element, a `Map` value) and at the `State` write boundaries, by the same lowering the pattern binds use.  It stays unguarded only where no guard can be lowered at all: a refinement whose BASE is itself a refinement (the guard would drop the inner membership predicate), or one whose base ERASES at run time.  At an internal bind that is disclosed with an `E506` warning; at a function BOUNDARY it is refused outright with `E618`, because there the verifier would otherwise be promising a runtime check it cannot deliver.  Every other site is guarded: the pattern binds at any depth, the function and closure boundaries, the generic-instantiated constructor field, the conversion builtins, a BUILT-IN effect operation's argument, and, of the two write boundaries, the `Exn` `throw` payload, which takes the refinement-predicate guard beside the sign guard.  A user-declared effect operation's argument is never reached: a row naming the effect, and a qualified call of the operation where no row names it, are refused at check (`E340`); a bare call is `E217`.  **Do not** insert `nat_to_int` defensively; `@Nat` already flows to `@Int`. Keep a value that may be negative as `@Int`, or use `int_to_nat` (which returns `Option`) when an explicit narrowing must handle the failure case.  See spec §2.2.1 for the formal rule.

### Composite types

<!-- vera:skip-parse category="FRAGMENT" reason="Composite type examples, bare type expressions" -->
```vera
@Array<Int>                              -- array of ints
@Array<Option<Int>>                      -- array of ADT (compound element type)
@Array<String>                           -- array of strings
@Tuple<Int, String>                      -- tuple
@Option<Int>                             -- Option type (Some/None)
@Map<String, Int>                        -- key-value map (keys: Eq + Hash)
@Set<Int>                                -- unique elements, insertion order (Eq + Hash)
@Decimal                                 -- exact decimal arithmetic
@Json                                    -- JSON data (parse/query/serialize)
@HtmlNode                                -- HTML document node (parse/query/serialize)
fn(Int -> Int) effects(pure)              -- function type
{ @Int | @Int.0 > 0 }                   -- refinement type
```

### Array literals

Write `[1, 2, 3]` for a populated array and `[]` for an empty one. Where the surrounding type names the array type, that is the element type, and each element is checked against it as an argument is against its parameter (so `let @Array<Byte> = [1, 200];` holds bytes); where nothing names it, the element type is the join of the elements whatever order they come in, and an integer literal takes its type from the elements beside it as a literal argument does at a generic call (`[@Nat.0, -1]` is an `Array<Nat>` whose `-1` is refused, `E503`, in either order; declare `@Array<Int>` to hold both):

<!-- vera:skip-parse category="FRAGMENT" reason="Array literal examples, bare let bindings (#513)" -->
```vera
let @Array<Int> = [1, 2, 3];              -- populated: annotation determines type
let @Array<Bool> = [true, false];          -- populated, any element type
let @Array<Int> = [];                      -- empty: annotation determines type
let @Array<Array<Int>> = [[1, 2], [3, 4]]; -- nested arrays
let @Array<Json> = [JNumber(1.0), JNull];   -- ADT elements
```

Empty arrays **must** appear in a position with a known type: a `let` binding with a type annotation, a function argument whose parameter type is known, or the branch of a match arm whose type is fixed by another arm. An empty literal with no surrounding type context is a type error. When the element type is polymorphic in the context (e.g. returning `Array<T>` from a `forall<T>` function body), annotate the `let` or thread through a concrete instantiation.

`[` and `]` are context-disambiguated: in expression position (`let @Array<Int> = []`) they delimit an array literal; in postfix position (`@Array<Int>.0[@Int.0]`) they are the index operator (see the operator precedence table at the bottom of this file). The parser resolves the two by lookahead; there is no ambiguity you need to work around.

### Tuples

Tuples are constructed with the `Tuple(...)` constructor and destructured with the same shape inside `match`:

<!-- vera:skip-parse category="FRAGMENT" reason="Tuple construction + destructuring example, bare let + match" -->
```vera
let @Tuple<Int, String> = Tuple(42, "hello");
match @Tuple<Int, String>.0 {
  Tuple(@Int, @String) -> @Int.0   -- => 42
}
```

`Tuple` is an upper-case constructor; there is no special tuple-literal syntax (no `(1, 2, 3)` form). There is no empty tuple: `Tuple<>` is a parse error, `Tuple()` is refused (`E216`), and the zero-size type is `Unit`. The name is reserved in both the data and the constructor namespace: `data Tuple { ... }` and `data Box { Tuple(Bool) }` are each rejected at `vera check` with **E158** (see below), because the compiler recognises `Tuple` by name when it renders and lays out a value. A `type Tuple = ...` alias is E158 too, as every reserved type name is.

### Type aliases

```vera
type PosInt = { @Int | @Int.0 > 0 };
type Name = String;
```

An alias is **opaque as the head** of a slot name and **transparent inside type arguments**
(spec §3.8.1). A parameter written `@PosInt` is referenced `@PosInt.0`, never `@Int.0`; the two are separate namespaces. A parameter written `@Option<Name>` binds `Option<String>`, so it
is referenced `@Option<String>.0`. When in doubt, run `vera check --explain-slots`: it prints
the resolved name of every parameter.

## Data Types (ADTs)

```vera
private data Color {
  Red,
  Green,
  Blue
}

private data List<T> {
  Nil,
  Cons(T, List<T>)
}
```

> `Option<T>`, `Result<T, E>`, `Ordering`, and `UrlParts` are provided by the standard prelude and available in every program without explicit `data` declarations. Their names are reserved: a `data` declaration, a `type` alias or a type parameter named after one is refused at check (E158), so write `data Maybe<T>`, not `data Option<T>`.

With an invariant *(not implemented; use a refinement type instead, shown below)*:

<!-- vera:skip-check category="FUTURE" code="E130" reason="the data invariant clause is not implemented yet (#686), so vera check reports E130" -->
```vera
private data Positive invariant(@Int.0 > 0) {
  MkPositive(Int)
}
```

The `invariant(...)` clause on `data` declarations is specified but does not work in the reference compiler: every documented form fails with `[E130] no <DataName> bindings in scope`.  Express the same constraint with a refinement type:

```vera
type Positive = { @Int | @Int.0 > 0 };
```

## Pattern Matching

<!-- vera:skip-check category="INCOMPLETE" code="E136 E322 E322 E322" reason="matches on Color, declared in the Data Types block above" -->
```vera
private fn to_int(@Color -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Color.0 {
    Red -> 0,
    Green -> 1,
    Blue -> 2
  }
}
```

Patterns can bind values:

```vera
private fn unwrap_or(@Option<Int>, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Option<Int>.0 {
    None -> @Int.0,
    Some(@Int) -> @Int.0
  }
}
```

Available patterns: constructors (`Some(@Int)`), nullary constructors (`None`, `Red`), literals (`0`, `"x"`, `true`), wildcard (`_`).

Match must be exhaustive.

## Conditional Expressions

<!-- vera:skip-parse category="FRAGMENT" reason="If/else expression example" -->
```vera
if @Bool.0 then {
  expr1
} else {
  expr2
}
```

Both branches are mandatory. Braces are mandatory. Each branch is always multi-line (closing brace on its own line).

## Block Expressions

Blocks contain statements followed by a final expression:

<!-- vera:skip-parse category="FRAGMENT" reason="Block expression example" -->
```vera
{
  let @Int = @Int.0 + 1;
  let @String = int_to_string(@Int.0);
  IO.print(@String.0);
  @Int.0
}
```

Statements end with `;`. The final expression (no `;`) is the block's value.

## Typed Holes

**When you do not know the right expression to write, use `?` rather than guessing.** A typed hole tells you immediately what type is needed and what bindings are available, which is faster than writing the wrong thing and debugging the type error.

<!-- vera:no-run category="typed-hole" reason="it holds a typed hole, which vera run refuses (E614)" -->
```vera
public fn double(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  ?
}
```

`vera check` reports a `W001` warning (not an error):

```text
warning: [W001] Warning at double.vera, line 4, column 3:

      ?
      ^

  Typed hole: expected Int.

  ? is a placeholder for an incomplete expression. The compiler reports the expected type and available bindings so the hole can be filled in.

  Fix:

    Replace ? with an expression of type Int. Available bindings: @Int.0: Int.

  See: Chapter 4, Section 4.17 "Typed Holes"
```

The program type-checks successfully (`ok: true`); holes are warnings, not errors. This means you can check the *rest* of a function for type errors while one expression is still incomplete.

`vera check --json` includes hole warnings in the `warnings` array with the full expected type and binding context, making them machine-readable for agent workflows.

**Programs with holes cannot be compiled.** `vera compile` and `vera run` reject any program containing `?` with an `E614` error.

### Workflow

Use holes to build programs incrementally:

<!-- vera:no-run category="typed-hole" reason="it holds a typed hole, which vera run refuses (E614)" -->
```vera
public fn safe_div(@Int, @Int -> @Option<Int>)
  requires(true) ensures(true) effects(pure)
{
  if ? then {       -- W001: expected Bool. Bindings: @Int.0: Int; @Int.1: Int
    Some(?)         -- W001: expected Int.  Bindings: @Int.0: Int; @Int.1: Int
  } else {
    None
  }
}
```

Check this, read the `W001` fix hints, then fill in the holes:

<!-- vera:skip-parse category="FRAGMENT" reason="Typed hole fill-in example, bare if/else expression" -->
```vera
  if @Int.0 != 0 then {
    Some(@Int.1 / @Int.0)
  } else {
    None
  }
```

### Multiple holes

Multiple holes in one program each produce their own `W001` warning with independent context. You can fill them one at a time and re-check between iterations.

### Conformance

See `tests/conformance/ch03_typed_holes.vera` for a minimal working example.

## Iteration

Vera has no `for` or `while` loops. Iteration is always expressed as tail-recursive functions. The standard pattern for counted iteration:

<!-- vera:skip-check category="INCOMPLETE" code="E200" reason="calls fizzbuzz, defined in the Iteration with IO example below" -->
```vera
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
```

Here `@Nat.0` is the counter (De Bruijn index 0 = most recent, i.e. the second parameter) and `@Nat.1` is the limit (the first parameter). The contract `requires(@Nat.0 <= @Nat.1)` ensures the counter never exceeds the limit, and since the recursive call passes `@Nat.0 + 1` where `@Nat.0 < @Nat.1`, the precondition is maintained at every step. The function prints, then either recurses with an incremented counter or returns `()`.

The measure `decreases(@Nat.1 - @Nat.0)` is the number of steps left. It shrinks by one on every recursive call and never goes below zero, which is what proves the loop ends; the `requires` is what makes the subtraction safe at entry. Every recursive function needs a measure, whatever its effect row, `<IO>` included (see [decreases](#decreases-termination)). A loop that is not meant to end declares `Diverge` instead.

Call with the limit first and counter second: `loop(100, 1)`.

## Closures and captured bindings

Anonymous functions are written `fn(@ParamType1, @ParamType2 -> @ReturnType) effects(effect_row) { body_expression }`. They are first-class values and can be passed to higher-order built-ins (`array_map`, `array_filter`, `array_fold`, `array_any`, `array_find`, `array_sort_by`, …) or stored in `let` bindings.

<!-- vera:skip-parse category="FRAGMENT" reason="Closure example, bare let bindings with array_map (#513)" -->
```vera
let @Array<Int> = [1, 2, 3, 4, 5];
let @Array<Int> = array_map(
  @Array<Int>.0,
  fn(@Int -> @Int) effects(pure) { @Int.0 * 2 }
);
-- Result: [2, 4, 6, 8, 10]
```

Inside the closure body, `@Int.0` is the closure's own parameter (index 0 = most recent binding). This matches how slot indices work in top-level `fn` declarations.

**Declare a closure's parameter and result at the types its position states.** A `fn(@Pos -> @Int)` or `fn(@Nat -> @Int)` closure where `fn(Int -> Int)` is expected (passed to `array_map` over an `Array<Int>`, bound by a `let`, stored in a field) is refused (E190), and so is a `fn(@Int -> @Int)` where `fn(Int -> Nat)` or `fn(Int -> Pos)` is: a closure declared `-> @Int` guarantees no `Nat`. Two refinements of one base fit only where they state the same predicate: whether one implies the other is the verifier's to decide, of a value, and a function type's positions hold none. Write `fn(@Int -> @Int) effects(pure) { let @Pos = @Int.0; ... }` for a parameter, or give the position the narrower type (an `Array<Pos>` makes `array_map`'s element type `Pos`); write `fn(@Int -> @Nat)` for a result, whose return is then checked.

### Capturing outer bindings

**Closures can capture any outer binding**: primitives (`Int`, `Nat`, `Bool`, `Byte`, `Float64`), pair types (`String`, `Array<T>`), single-pointer ADTs (`Option<T>`, `Result<T, E>`, user-defined `data` types, `Decimal`), and the containers (`Map<K, V>`, `Set<T>`).

Outer bindings are available at higher De Bruijn indices: the closure's own parameters are pushed on top of the slot stack, so outer `@T` bindings shift up by the number of inner `@T` parameters.

<!-- vera:run fn="sum_plus_offset" stdout="306" -->
```vera
-- WORKS: capturing a primitive @Int.
public fn sum_plus_offset(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Int = 100;                      -- outer binding: @Int.0 = 100
  let @Array<Int> = [1, 2, 3];
  array_fold(
    @Array<Int>.0,
    0,
    -- array_fold's closure shape is fn(@Acc, @Elem -> @Acc) — accumulator
    -- first.  By the rightmost = .0 rule, that puts the element at .0
    -- and the accumulator at .1 inside the body.
    fn(@Int, @Int -> @Int) effects(pure) {
      -- Inside this closure body, two @Int params are in scope:
      --   @Int.0 = element (most recent, the iterator's current value)
      --   @Int.1 = accumulator
      --   @Int.2 = outer `let @Int = 100`  (captured — primitive, OK)
      @Int.1 + @Int.0 + @Int.2
    }
  )
}
-- 0+1+100 + 2+100 + 3+100 = 306
```

The rule when capture IS safe: count the closure's own `@T` parameters, and the outermost captured `@T` binding sits at that index. A closure with no `@Int` parameters of its own would see the outer `let @Int` as `@Int.0`; a closure with two `@Int` parameters sees it as `@Int.2`. Types are independent: a closure's `@Int` parameter does not shift outer `@String` bindings.

Use `vera check --explain-slots file.vera` if you need the resolved index table printed for a specific function (including closures).

### Capturing a pair-typed value

Capturing a `String` or `Array<T>` works the same way as capturing any other outer binding; the closure-struct layout serialises both halves of the (ptr, len) pair, so `array_length` / `string_length` / element-access all see the captured value correctly inside the closure body.

<!-- vera:skip-parse category="FRAGMENT" reason="Pair-type capture example (post-#535), bare let-in-closure" -->
```vera
-- Capture an outer Array<Int> and read its length inside the closure.
let @Array<Int> = [10, 20, 30];        -- captured (outer) @Array<Int>.0 = this
let @Array<Int> = [1, 2, 3];           -- iterated (inner) @Array<Int>.0 = this
                                       --             outer shifts to .1
array_fold(
  @Array<Int>.0,
  0,
  fn(@Int, @Int -> @Int) effects(pure) {
    -- Inside the closure: @Int.0 = element, @Int.1 = acc.
    -- @Array<Int>.1 refers to the OUTER (captured) array.
    @Int.1 + @Int.0 + nat_to_int(array_length(@Array<Int>.1))
  }
)
-- 0+1+3 + 2+3 + 3+3 = 15
```

The same applies to `String` captures.  ADT captures (`Option<T>`, `Result<T, E>`, user `data` types, `Json`, `HtmlNode`, `MdBlock`, `Decimal`, `Map<K, V>`, `Set<T>`) work too; they are single-i32 pointers that the closure-struct layout handles directly.

### When to use recursion instead

Closures cover pure, self-contained transformations and simple captured constants. Prefer a top-level recursive function when any of these hold:

- The body needs an effect row other than `pure` that does not match the combinator's expected effect signature.
- The body needs to early-return or short-circuit in a way the combinator does not provide (`array_find` / `array_any` / `array_all` short-circuit; `array_map` / `array_fold` do not).
- The iteration shape is not one-pass left-to-right (e.g. you need to look ahead, or process in reverse while mutating a different data structure).
- Termination requires a `decreases` clause that proves non-trivial progress; closures cannot carry `decreases`.

For counted iteration with IO, use the recursive `loop` pattern from the Iteration section above; for array transformations, use the array combinators with closures.

### Nested closures

Closures inside closure bodies work end to end: the natural 2D `array_map(rows, fn(row) { array_map(cols, fn(col) { ... }) })` shape compiles, validates, and runs at any return type. Captures from the outer scope flow through nested closures correctly for every type that can be captured at the top level (primitives, pair types, ADTs, opaque handles). Three or more levels of nesting work the same way; the lifting pass uses a worklist that handles arbitrary depth.

<!-- vera:run fn="build_grid" reason="returns Array, which vera run prints as a heap address" -->
```vera
public fn build_grid(@Unit -> @Array<Array<Int>>)
  requires(true) ensures(true) effects(pure)
{
  -- 2D array of products via nested array_map.
  array_map(
    array_range(0, 3),
    fn(@Int -> @Array<Int>) effects(pure) {
      array_map(
        array_range(0, 3),
        fn(@Int -> @Int) effects(pure) { @Int.0 + @Int.1 }
      )
    }
  )
}
```

## Built-in Functions

### Naming convention

All built-in functions follow predictable naming patterns. When guessing a function name you have not seen, apply these rules:

| Pattern | When | Examples |
|---------|------|----------|
| `domain_verb` | Most functions | `string_length`, `array_append`, `regex_match`, `md_parse` |
| `source_to_target` | Type conversions | `int_to_float`, `float_to_int`, `nat_to_int` |
| `domain_is_predicate` | Boolean predicates | `float_is_nan`, `string_is_digit` |
| Prefix-less | Math universals and float constants only | `abs`, `min`, `max`, `floor`, `ceil`, `round`, `sqrt`, `pow`, `sign`, `clamp`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `log`, `log2`, `log10`, `pi`, `e`, `nan`, `infinity` |

**String operations always use `string_` prefix**: `string_contains`, `string_starts_with`, `string_split`, `string_join`, `string_strip`, `string_upper`, `string_lower`, `string_replace`, `string_index_of`, `string_char_code`, `string_from_char_code`, `string_chars`, `string_graphemes`, `string_lines`, `string_words`, `string_reverse`, `string_trim_start`, `string_trim_end`, `string_pad_start`, `string_pad_end`, `string_capitalize`, and the predicates `string_is_digit`, `string_is_alpha`, `string_is_alphanumeric`, `string_is_whitespace`, `string_is_upper`, `string_is_lower`. **Predicates use `domain_is_`**: `float_is_nan`, `string_is_digit`. **JSON typed accessors use `json_as_` and `json_get_` prefixes**: `json_as_string`/`number`/`bool`/`int`/`array`/`object` for Layer-1 coercions; `json_get_string`/`number`/`bool`/`int`/`array` for Layer-2 compound field accessors. **Type conversions use `source_to_target`**, each side a domain: `int_to_float` (not `to_float`), `float_to_int`, `int_to_nat`, `int_to_string` (not `to_string`). Math functions (`abs`, `min`, `max`, etc.) and float constants (`nan`, `infinity`) need no prefix, because they are universally understood mathematical names. **The parsers are `parse_type`**: `parse_int`, `parse_nat`, `parse_float64` and `parse_bool`, each returning a `Result`. `async` and `await`, the two functions of the `Async` effect, have no domain either. The domains are `array`, `base64`, `bool`, `byte`, `bytes`, `decimal`, `float`, `html`, `int`, `json`, `map`, `md`, `nat`, `option`, `regex`, `result`, `set`, `string` and `url`. **Names use American spelling** (`string_capitalize`), as Python does.

**If `vera check` reports an unresolved function name, apply these patterns to derive the correct name before giving up.** The convention is strict and consistent, so the right name is always derivable. Do not invent names that do not follow the pattern; they will not exist.

### Option and Result Combinators

The standard prelude provides `Option<T>` and `Result<T, E>` along with combinator functions that are always available:

<!-- vera:skip-parse category="FRAGMENT" reason="Option/Result combinator usage examples, bare calls" -->
```vera
-- Option: unwrap with default
option_unwrap_or(Some(42), 0)           -- returns 42
option_unwrap_or(None, 0)               -- returns 0

-- Option: transform the value inside Some
option_map(Some(10), fn(@Int -> @Int) effects(pure) { @Int.0 + 1 })
-- returns Some(11)

-- Option: chain fallible operations (flatmap)
option_and_then(Some(5), fn(@Int -> @Option<Int>) effects(pure) {
  if @Int.0 > 0 then { Some(@Int.0 * 2) } else { None }
})
-- returns Some(10)

-- Result: unwrap with default
result_unwrap_or(Ok(42), 0)             -- returns 42
result_unwrap_or(Err("oops"), 0)        -- returns 0

-- Result: transform the Ok value
result_map(Ok(10), fn(@Int -> @Int) effects(pure) { @Int.0 + 1 })
-- returns Ok(11)
```

These are generic functions that follow the `domain_verb` naming convention. They are automatically injected and undergo normal monomorphization. Their names are reserved, as every built-in's is: a function of your own with one of these names (or any other prelude function's, such as `json_get` or `html_attr`), at the top level or in a `where` block, is refused at `vera check` with E151. Pick a distinct name (`json_get_custom`, say).

### Array operations

<!-- vera:skip-parse category="FRAGMENT" reason="Array built-in examples, bare calls" -->
```vera
array_length(@Array<Int>.0)             -- returns Int (the array length, flows to either Nat or Int positions)
array_append(@Array<Int>.0, @Int.0)     -- returns Array<Int> (new array with element appended)
array_range(@Int.0, @Int.1)             -- returns Array<Int> (integers [start, end)); requires end - start < 268435456
array_concat(@Array<Int>.0, @Array<Int>.1)  -- returns Array<Int> (merge two arrays)
array_slice(@Array<Int>.0, @Int.0, @Int.1)  -- returns Array<Int> (elements [start, end))
array_map(@Array<Int>.0, fn(@Int -> @Int) effects(pure) { ... })     -- returns Array<Int>
array_filter(@Array<Int>.0, fn(@Int -> @Bool) effects(pure) { ... }) -- returns Array<Int>
array_fold(@Array<Int>.0, 0, fn(@Int, @Int -> @Int) effects(pure) { @Int.1 + @Int.0 }) -- returns Int
array_mapi(@Array<Int>.0, fn(@Int, @Nat -> @Int) effects(pure) { ... }) -- returns Array<Int> (map with index)
array_reverse(@Array<Int>.0)                                         -- returns Array<Int> (element order reversed)
array_find(@Array<Int>.0, fn(@Int -> @Bool) effects(pure) { ... })   -- returns Option<Int> (first match)
array_any(@Array<Int>.0, fn(@Int -> @Bool) effects(pure) { ... })    -- returns Bool (at least one match)
array_all(@Array<Int>.0, fn(@Int -> @Bool) effects(pure) { ... })    -- returns Bool (every element matches)
array_flatten(@Array<Array<Int>>.0)                                  -- returns Array<Int> (one level)
array_sort_by(@Array<Int>.0, fn(@Int, @Int -> @Ordering) effects(pure) { ... }) -- returns Array<Int>
```

`array_map` / `array_mapi` are generic: the element type can change (e.g. `array_map(@Array<Int>.0, fn(@Int -> @String) ...)`).
`array_fold` is generic: the accumulator type can differ from the element type.
`array_mapi` passes the zero-based index as a `@Nat` second argument; use this rather than hand-rolling a recursive accumulator with an index counter.
`array_find` short-circuits on the first match; `array_any` and `array_all` do the same and observe the standard vacuous-truth convention on empty input (`any([], _) == false`, `all([], _) == true`).
`array_sort_by`'s comparator returns `@Ordering` (`Less` / `Equal` / `Greater`); insertion sort, stable.

`array_sort<T> where Ord<T>`, `array_contains<T> where Eq<T>`, and `array_index_of<T> where Eq<T>` (operations that would dispatch on the element type's built-in ability) are not implemented; use `array_sort_by` with an explicit comparator, or `array_any` / `array_find` with an equality predicate.

### Map operations

`Map<K, V>` is a key-value collection. A key type is one of these, or a refinement or an alias of one:

<!-- render_lists:begin key-types -->
- `Int`, `Nat`, `Bool`, `Float64`, `String` or `Byte`.
<!-- render_lists:end key-types -->

Any other key type (an ADT, an `Option`, a `Tuple`, `Decimal`, `Json`) is rejected at check time with E135, wherever it is chosen: in a type you write, in one the checker infers (`map_insert(map_new(), Some(1), 1)`), and at the call that gives a generic function's `K` its type. Key by a `String` or a number that identifies the value instead, such as an identifier field. `show(x)` identifies `x` only where every part of it is an `Int`, `Nat`, `Bool`, `Byte` or `Unit`: a `String` inside a value is shown unquoted, so two different values can have one text. Values may be any type with a runtime representation but an `Array`: a zero-size value type (`Unit`, or a `Future` wrapping one) and an `Array` value are rejected with E135 too. All operations are pure: insert and remove return new maps, sharing what they do not change, so an insert costs the depth of the map's trie, not its size. `map_keys` and `map_values` return the keys and values in insertion order: a key inserted again keeps its first position, and a removed key loses it. `-0.0` and `0.0` are one key, and so are any two NaNs; a key is stored as given, so the one inserted first is the one `map_keys` returns.

<!-- vera:skip-parse category="FRAGMENT" reason="Map built-in examples, bare calls" -->
```vera
map_insert(map_new(), "hello", 42)                  -- returns Map<String, Nat>
map_insert(@Map<String, Nat>.0, "world", 7)         -- returns Map<String, Nat> (new map with entry added)
map_get(@Map<String, Nat>.0, "hello")               -- returns Option<Nat> (Some(42) or None)
map_contains(@Map<String, Nat>.0, "hello")          -- returns Bool
map_remove(@Map<String, Nat>.0, "hello")            -- returns Map<String, Nat> (new map without key)
map_size(@Map<String, Nat>.0)                       -- returns Int (number of entries)
map_keys(@Map<String, Nat>.0)                       -- returns Array<String>
map_values(@Map<String, Nat>.0)                     -- returns Array<Nat>
```

> `map_new()` takes no arguments. Its key and value types come from where it is used: the arguments of `map_insert(map_new(), k, v)`, or the type of a `let`. Using `option_unwrap_or(map_get(...), default)` is the idiomatic way to extract values with a fallback.

### Set operations

`Set<T>` is a collection of unique elements, which `set_to_array` returns in insertion order. An element type is one a `Map` key may be, and any other is rejected at check time with E135 (see Map operations). All operations are pure: add and remove return new sets.

<!-- vera:skip-parse category="FRAGMENT" reason="Set built-in examples, bare calls" -->
```vera
set_add(set_add(set_new(), "hello"), "world")       -- returns Set<String>
set_contains(@Set<String>.0, "hello")               -- returns Bool (true)
set_remove(@Set<String>.0, "hello")                 -- returns Set<String> (new set without element)
set_size(@Set<String>.0)                            -- returns Int
set_to_array(@Set<String>.0)                        -- returns Array<String>
```

> `set_new()` is a zero-argument generic function. Nest it inside `set_add(set_new(), elem)` so that type inference can resolve the element type. Adding a duplicate element is a no-op (sets enforce uniqueness).

### Decimal operations

`Decimal` provides exact decimal arithmetic for financial and precision-sensitive applications. It is a sign, a number of any length and an exponent, and it is opaque: a program makes and reads one with the functions below, and never matches on it. All operations are pure, and give the same answer on every target.

<!-- vera:skip-parse category="FRAGMENT" reason="Decimal built-in examples, bare calls" -->
```vera
decimal_from_int(42)                                -- returns Decimal (exact conversion)
decimal_from_float(3.14)                            -- returns Decimal (the shortest decimal that reads back as it); requires a finite argument
decimal_add(@Decimal.0, @Decimal.1)                 -- returns Decimal (addition, exact)
decimal_sub(@Decimal.0, @Decimal.1)                 -- returns Decimal (subtraction, exact)
decimal_mul(@Decimal.0, @Decimal.1)                 -- returns Decimal (multiplication, exact)
decimal_neg(@Decimal.0)                             -- returns Decimal (negation, exact)
decimal_abs(@Decimal.0)                             -- returns Decimal (absolute value, exact)
decimal_round(@Decimal.0, 2)                        -- returns Decimal (round to N places, a tie away from zero)
decimal_eq(@Decimal.0, @Decimal.1)                  -- returns Bool (equality)
decimal_compare(@Decimal.0, @Decimal.1)             -- returns Ordering (Less/Equal/Greater)
decimal_to_string(@Decimal.0)                       -- returns String
decimal_to_float(@Decimal.0)                        -- returns Float64 (potentially lossy)
```

`decimal_from_string` and `decimal_div` return `Option<Decimal>`; use `option_unwrap_or` or `match` to extract the value. `decimal_compare` returns `Ordering`; use `match` to dispatch on `Less`, `Equal`, `Greater`.

Addition, subtraction, multiplication, negation and absolute value keep every digit: `10^28 + 1` is `10000000000000000000000000001`. Division alone rounds, to 28 significant digits with a tie away from zero, as `round` and `decimal_round` take one (`10000000000000000000000000005 / 10` is `1000000000000000000000000001`), so `1 / 3` is `0.3333333333333333333333333333`; round a result for display with `decimal_round`. A result whose adjusted exponent is outside `±999999999999999999`, or with more digits than memory holds (a sum of `1E+100000000000000000` and `1` is written at exponent `0`), stops the program: the range as a contract violation that states it, the digits as `heap_exhausted` (spec §9.7.2).

### JSON operations

`Json` is a built-in ADT for structured data interchange. Parse JSON strings, query fields and array elements, and serialize back to strings. All operations are pure.

The `Json` type has six constructors: `JNull`, `JBool(Bool)`, `JNumber(Float64)`, `JString(String)`, `JArray(Array<Json>)`, `JObject(Map<String, Json>)`. It is provided by the standard prelude, so no `data` declaration is needed.

A `JNumber` is finite by its type: its field is the refinement `{ @Float64 | !float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0) }`, since JSON has no NaN or infinity. A literal (`JNumber(1.5)`) needs nothing. A computed `Float64` needs a guard, `if float_is_nan(@Float64.0) || float_is_infinite(@Float64.0) then { JNull } else { JNumber(@Float64.0) }`, or a `requires` stating the predicate; otherwise `vera verify` refuses the construction with E505, and an unverified run stops there with a refinement violation.

**What `json_parse` accepts.** Exactly RFC 8259-valid text that decodes to finite numbers and strings of Unicode scalar values (spec §9.7.1). Anything else is `Err`, at the parse. Both functions are the standard library's own Vera code, compiled into your module, so the result and every `Err` message are the same on every runtime: natively, in the browser and under `--target wasi-p2`. Depth is bounded by memory, not the call stack. Two consequences bear on the `Err` arm:

- A **non-finite number** never parses, however it is written. The constants `NaN`, `Infinity` and `-Infinity` are not JSON at all; a number that merely *overflows*, like `1e999`, is syntactically fine and still refused, because what it decodes to is an infinity. Underflow is different: `1e-999` gives you `0` and parses. If a producer you do not control emits any of these, fix the producer or pre-process the text; there is no flag to admit them.
- A **lone surrogate** escape (`\ud800` with no matching partner) never parses either: its decoded value is not a Unicode scalar, and a Vera `String` is. A *matched* pair is ordinary: `"\ud83d\ude00"` parses and gives you the astral character.

Everything else that fails is a syntax error. Each `Err` is one of the sentences in spec §9.7.1's refusals table, naming the byte offset (from 0) where the text stops being JSON: `json_parse("[1,]")` is `Err("json_parse: expected a value at byte 3")`. A repeated key keeps its first position and takes its last value.

`json_stringify` prints one form: no whitespace, members in insertion order, numbers in ECMAScript's shortest form (`1`, not `1.0`). It is total: every `Json` value prints, because no `JNumber` holds a NaN or an infinity.

<!-- vera:skip-parse category="FRAGMENT" reason="JSON parse/stringify/get examples, bare calls" -->
```vera
json_parse("{\"name\":\"Vera\"}")               -- returns Result<Json, String>
json_stringify(@Json.0)                          -- returns String (JSON text)
json_get(@Json.0, "name")                        -- returns Option<Json> (field lookup)
json_has_field(@Json.0, "name")                  -- returns Bool
json_keys(@Json.0)                               -- returns Array<String> (object keys)
json_array_get(@Json.0, 0)                       -- returns Option<Json> (element at index)
json_array_length(@Json.0)                       -- returns Int (array length, 0 if not array)
json_type(@Json.0)                               -- returns String ("null"/"bool"/"number"/"string"/"array"/"object")
```

Pattern match on `Json` constructors to extract values:

<!-- vera:skip-parse category="FRAGMENT" reason="JSON match expression example, bare expression" -->
```vera
match json_parse("{\"x\":42.7}") {
  Err(@String) -> Err(@String.0),
  Ok(@Json) -> match json_get(@Json.0, "x") {
    None -> Err("missing x"),
    Some(@Json) -> match @Json.0 {
      JNumber(@Float64) -> Ok(@Float64.0),
      _ -> Err("x is not a number")
    }
  }
}
```

#### Typed accessors (Layer 1 and Layer 2)

For the common case of "unwrap `Option<Json>` and match on a specific constructor", use the typed accessors instead of the two-level match above:

<!-- vera:skip-parse category="FRAGMENT" reason="JSON typed accessor examples (#366), bare calls" -->
```vera
-- Layer 1: Json -> Option<T>.  Some when the constructor matches.
json_as_string(@Json.0)   -- Option<String>
json_as_number(@Json.0)   -- Option<Float64>
json_as_bool(@Json.0)     -- Option<Bool>
json_as_int(@Json.0)      -- Option<Int>     (Some(42) for 42.0; None for 42.7, and outside Int's range)
json_as_array(@Json.0)    -- Option<Array<Json>>
json_as_object(@Json.0)   -- Option<Map<String, Json>>

-- Layer 2: json_get + json_as_* composed (the common pattern).
json_get_string(@Json.0, "name")   -- Option<String>
json_get_number(@Json.0, "score")  -- Option<Float64>
json_get_bool(@Json.0, "active")   -- Option<Bool>
json_get_int(@Json.0, "age")       -- Option<Int>
json_get_array(@Json.0, "tags")    -- Option<Array<Json>>
```

`json_as_int` gives `Some(n)` exactly when the JSON value is a number equal to the `Int` `n`, and `None` otherwise. It never traps and never converts (no clamp, no truncation, no NaN to 0), so `json_get_int` gives `None` for `{"score": 82.5}`. To drop a fraction, write the conversion: `json_get_number`, then `float_to_int`. `float_to_int` traps on a number outside the range of `Int`, such as `1e30` (spec §9.6.11), so where a document may hold one, test the number or clamp it first. `None` means either that the value is not a number or that no `Int` equals it; to tell these apart, match on the JSON value first. A JSON number is a `Float64`, so an integer above 2^53 in JSON text is rounded when the text is parsed, before `json_as_int` reads it.

The Layer-2 accessors return `None` both when the field is missing AND when the field is present but of the wrong type, which is what most API-consuming code wants. With `json_get_number`, the two-level match above becomes one match. For every document the two give the same `Ok`, or both give an `Err`; the short one has a single message for a missing `x` and for an `x` that is not a number:

<!-- vera:skip-parse category="FRAGMENT" reason="JSON Layer-2 compound accessor example, bare match" -->
```vera
match json_parse("{\"x\":42.7}") {
  Err(@String) -> Err(@String.0),
  Ok(@Json) -> match json_get_number(@Json.0, "x") {
    Some(@Float64) -> Ok(@Float64.0),
    None -> Err("x missing or not a number")
  }
}
```

`json_get_int` reads a whole number, so this match gives `Ok(42)`. For `{"x":42.7}` it would give its last `Err`:

<!-- vera:template name="int-or-error" sample="Ok(0)"
private fn example(@Unit -> @Result<Int, String>)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="int-or-error" -->
```vera
match json_parse("{\"x\":42}") {
  Err(@String) -> Err(@String.0),
  Ok(@Json) -> match json_get_int(@Json.0, "x") {
    Some(@Int) -> Ok(@Int.0),
    None -> Err("x missing or not an Int")
  }
}
```

### String operations

<!-- vera:skip-parse category="FRAGMENT" reason="String built-in examples, bare calls" -->
```vera
string_length(@String.0)                -- returns Nat
string_concat(@String.0, @String.1)     -- returns String
string_slice(@String.0, @Nat.0, @Nat.1) -- returns String (start, end: byte positions on character boundaries)
string_char_code(@String.0, @Int.0)     -- returns Nat (ASCII code at index)
string_from_char_code(@Nat.0)           -- returns String (one ASCII character); requires code < 128
string_repeat(@String.0, @Nat.0)        -- returns String (repeated N times); requires string_length(s) * n < 2147483648
parse_nat(@String.0)                    -- returns Result<Nat, String>
parse_int(@String.0)                    -- returns Result<Int, String>
parse_float64(@String.0)                -- returns Result<Float64, String>
parse_bool(@String.0)                   -- returns Result<Bool, String>
base64_encode(@String.0)                -- returns String (RFC 4648)
base64_decode(@String.0)                -- returns Result<String, String> (Err unless the bytes are UTF-8)
base64_encode_bytes(@Array<Byte>.0)     -- returns String (RFC 4648, over bytes)
base64_decode_bytes(@String.0)          -- returns Result<Array<Byte>, String>
string_to_bytes(@String.0)              -- returns Array<Byte> (the string's UTF-8 bytes)
bytes_to_string(@Array<Byte>.0)         -- returns Result<String, String> (UTF-8 decode)
url_encode(@String.0)                   -- returns String (RFC 3986 percent-encoding)
url_decode(@String.0)                   -- returns Result<String, String> (Err unless the bytes are UTF-8)
url_parse(@String.0)                    -- returns Result<UrlParts, String> (RFC 3986 decomposition)
url_join(@UrlParts.0)                   -- returns String (reassemble URL from UrlParts)
md_parse(@String.0)                     -- returns MdBlock (parse Markdown)
md_render(@MdBlock.0)                   -- returns String (render to canonical Markdown)
md_has_heading(@MdBlock.0, @Nat.0)      -- returns Bool (check if heading of level exists)
md_has_code_block(@MdBlock.0, @String.0) -- returns Bool (check if code block of language exists)
md_extract_code_blocks(@MdBlock.0, @String.0) -- returns Array<String> (extract code by language)
html_parse(@String.0)                  -- returns Result<HtmlNode, String> (parse HTML)
html_to_string(@HtmlNode.0)            -- returns String (serialize to HTML)
html_query(@HtmlNode.0, @String.0)     -- returns Result<Array<HtmlNode>, String> (CSS selector query)
html_text(@HtmlNode.0)                 -- returns String (extract text content)
html_attr(@HtmlNode.0, @String.0)      -- returns Option<String> (get attribute value)
regex_match(@String.0, @String.1)      -- returns Result<Bool, String> (test if pattern matches)
regex_find(@String.0, @String.1)       -- returns Result<Option<String>, String> (first match)
regex_find_all(@String.0, @String.1)   -- returns Result<Array<String>, String> (all matches)
regex_replace(@String.0, @String.1, @String.2) -- returns Result<String, String> (replace first match)
async(@T.0)                            -- returns Future<T> (requires effects(<Async>))
await(@Future<T>.0)                    -- returns T (requires effects(<Async>))
int_to_string(@Int.0)                   -- returns String (integer to decimal)
bool_to_string(@Bool.0)                 -- returns String ("true" or "false")
nat_to_string(@Nat.0)                   -- returns String (natural to decimal)
byte_to_string(@Byte.0)                 -- returns String (the value in decimal, "0" to "255")
float_to_string(@Float64.0)             -- returns String (shortest that reads back: 0.1, 0.30000000000000004, 42.0, 1e-7, 1e+21; 0.0 for -0.0; nan/inf/-inf)
string_strip(@String.0)                 -- returns String (trim whitespace)
```

#### String interpolation

<!-- vera:skip-parse category="FRAGMENT" reason="String interpolation examples, bare expressions" -->
```vera
"hello \(@String.0)"               -- embeds a String value
"x = \(@Int.0)"                    -- auto-converts Int to String
"a=\(@Int.1), b=\(@Int.0)"        -- multiple interpolations
"\(@String.0)"                     -- interpolation-only (no literal text)
"len=\(string_length(@String.0))"  -- function call inside interpolation
```

Expressions inside `\(...)` are auto-converted to String for types: Int, Nat, Bool, Byte, Float64. A `Byte` prints its number in decimal (`65`, not `A`); use `string_from_char_code` for the character of an ASCII code. Other types produce error E148. Expressions cannot contain string literals (use `let` bindings instead).

#### String search

<!-- vera:skip-parse category="FRAGMENT" reason="String search built-in examples, bare calls" -->
```vera
string_contains(@String.0, @String.1)  -- returns Bool (substring test)
string_starts_with(@String.0, @String.1) -- returns Bool (prefix test)
string_ends_with(@String.0, @String.1)   -- returns Bool (suffix test)
string_index_of(@String.0, @String.1)    -- returns Option<Nat> (first occurrence)
```

`string_contains` checks whether the needle appears anywhere in the haystack. `string_starts_with` and `string_ends_with` test prefix and suffix matches. `string_index_of` returns `Some(i)` with the byte offset of the first match, or `None` if not found. An empty needle always matches (returns `true` or `Some(0)`).

#### String transformation

<!-- vera:skip-parse category="FRAGMENT" reason="String transformation built-in examples, bare calls" -->
```vera
string_upper(@String.0)                         -- returns String (every character's upper case)
string_lower(@String.0)                         -- returns String (every character's lower case)
string_replace(@String.0, @String.1, @String.2) -- returns String (replace all)
string_split(@String.0, @String.1)              -- returns Array<String> (split by delimiter)
string_join(@Array<String>.0, @String.0)        -- returns String (join with separator)
```

`string_upper` and `string_lower` map every script by Unicode's full mappings, read no locale, and may change the length: `string_upper("Straße")` is `"STRASSE"`, and `string_lower("ΟΔΟΣ")` is `"οδος"` (a `Σ` that ends a word is `ς`). Take a position from the mapped string, never from the one it was made from. `string_replace` substitutes all non-overlapping occurrences; an empty needle returns the original string unchanged. `string_split` returns an array of segments; an empty delimiter returns a single-element array. `string_join` concatenates array elements with the separator between each pair.

#### String utilities and character classification

<!-- vera:skip-parse category="FRAGMENT" reason="String utility / classifier signatures (#470, #471), bare calls" -->
```vera
-- Splits (bridge to the array combinators)
string_chars(@String.0)                            -- returns Array<String> (one character each)
string_graphemes(@String.0)                        -- returns Array<String> (what a reader sees as one character)
string_lines(@String.0)                            -- returns Array<String> (\n, \r\n, \r)
string_words(@String.0)                            -- returns Array<String> (split at runs of white space)

-- Transformations
string_reverse(@String.0)                          -- returns String (characters reversed)
string_trim_start(@String.0)                       -- returns String (without its leading white space)
string_trim_end(@String.0)                         -- returns String (without its trailing white space)
string_pad_start(@String.0, @Nat.0, @String.1)     -- returns String (left-pad to length by one ASCII character)
string_pad_end(@String.0, @Nat.0, @String.1)       -- returns String (right-pad to length by one ASCII character)

-- Capitalization: the first character title case, the rest lower case
string_capitalize(@String.0)                       -- returns String

-- Classifiers (every character; false for empty)
string_is_digit(@String.0)                         -- returns Bool (decimal digits of any script)
string_is_alpha(@String.0)                         -- returns Bool (Alphabetic)
string_is_alphanumeric(@String.0)                  -- returns Bool (either of the two)
string_is_whitespace(@String.0)                    -- returns Bool (White_Space)
string_is_upper(@String.0)                         -- returns Bool (an upper-case letter, none lower or title case)
string_is_lower(@String.0)                         -- returns Bool (a lower-case letter, none upper or title case)
```

`string_chars` is the canonical bridge from `String` to `Array<String>`; combine it with `array_map`, `array_filter`, `array_fold` to thread per-character logic through the array combinators (a character is a code point of one to four bytes; `string_to_bytes` gives the bytes). `string_graphemes` splits into extended grapheme clusters (Unicode Standard Annex #29), so a letter with its accents, a flag or a family of emoji is one element: `array_length(string_chars("e\u{301}"))` is 2 and `array_length(string_graphemes("e\u{301}"))` is 1. `string_lines` splits at `\n`, `\r\n` and `\r` alone, and a trailing one does not add an empty segment. `string_words` splits at runs of white space and discards empty segments.

The fill of `string_pad_start` and `string_pad_end` is one ASCII character: `string_pad_start("7", 3, "0")` is `"007"`, and a fill of two characters, an empty fill and a fill such as `"é"` are refused (E501 for a literal). If the input is already at least `n` bytes, the input is returned unchanged.

**A built-in's call on known values is computed.** Where every argument of a pure built-in over `Bool`, `Int`, `Nat`, `Byte` and `String` is a literal, a `let` of one, or a built-in's call or an operator on those, `vera verify` runs the compiled built-in and uses its value: `assert(nat_to_string(42) == "42")` is proved, `string_slice("é x", 0, 2)` meets its precondition, and `string_slice("é x", 0, 1)` is E501. A parameter, an `if`, a `match`, a block, a slot that a pattern or a destructuring binds, a `let` of a refined type, an effect's result, an interpolated string and a user function's result are not known, so a claim that rests on a built-in's call over one is checked at run time. The limits for each call are in spec §6.4.2. A built-in's call whose precondition no value of its arguments meets is E501 wherever it is written, in a branch that never runs too (`if 1 > 2 then { string_char_code("abc", 4) } else { 0 }`, and the same call on `@Nat.0 + 3`): correct the call, or delete the branch. One with a part the verifier cannot state is checked at run time, as `string_slice("é x", 1, @Nat.0)` is. Any other goal is held to its guard: after `let @String = ""; let @Nat = string_length(@String.0);`, the division in `if @Nat.0 > 0 then { 100 / @Nat.0 } else { 0 }` is proved.

**A result's size is a precondition.** No heap holds 2^31 bytes, so `string_repeat(s, n)` requires `string_length(s) * n < 2147483648`, `string_pad_start` and `string_pad_end` require `n < 2147483648` beside their one-character `fill`, and `array_range(start, end)` (eight bytes an element) requires `end - start < 268435456`. Each is obligated at the call like `clamp`'s `lo <= hi`: a literal count is decided, a parameter count nothing bounds is E501 (`string_repeat("-", @Nat.0)` needs `requires(@Nat.0 < 2147483648)` on the caller, `array_range(0, @Int.0)` needs `requires(@Int.0 < 268435456)`), and a string the verifier cannot state is E532 and checked at run time. A call outside it stops with a contract violation; no count is ever reduced modulo 2^32.

`string_capitalize` puts the first character in title case and the rest in lower case: `string_capitalize("aBC dEF")` is `"Abc def"`. The first four classifiers are true when the string is non-empty and **every** character is in the class, so `string_is_digit("1abc")` is `false`. `string_is_upper` is true when the string has an upper-case letter and no lower-case or title-case one, so `string_is_upper("A1")` is `true`; `string_is_lower` is its mirror. Every classifier returns `false` for the empty string.

The classes, the case mappings, the clusters and the white space `string_strip`, the trims and `string_words` take are Unicode's, in one version for every target (spec §9.6.22).

<!-- render_lists:begin unicode-version -->
The version is Unicode 18.0.0.
<!-- render_lists:end unicode-version -->

Nothing normalizes: `"é"` as one character and as `e` with U+0301 are two different strings. `string_is_digit(s)` does **not** mean `parse_nat(s)` succeeds, since the parsers read `0` to `9` alone and `string_is_digit("٣")` is `true`: match on the parse's `Result`. To compare text by its ASCII letters alone, as an HTTP header's name is compared, do not use `string_lower`, which also maps other letters into ASCII (`string_lower("\u{212A}")`, the Kelvin sign, is `"k"`).

String functions use the heap allocator (`$alloc`). Memory is managed automatically by a conservative mark-sweep garbage collector; there is no manual allocation or deallocation. All four parse functions return `Result<T, String>`: `parse_nat`, `parse_int`, `parse_float64`, and `parse_bool`. They return `Ok(value)` on valid input and `Err(msg)` on empty or invalid input. Each strips ASCII white space (space, tab, `\n`, `\v`, `\f`, `\r`, and no other character) from both ends, and then reads its grammar exactly (spec §9.6.15): `parse_int` reads `[+-]? digit+`; `parse_nat` reads the same, a `-` only before a zero (`parse_nat("+7")` is `7`, `parse_nat("-0")` is `0`, `parse_nat("-1")` is an `Err`); `parse_float64` reads `-? digit+ ("." digit+)? ([eE] [+-]? digit+)?`, so `"1e-7"` and `"2.5E+3"` parse while `"+1.0"`, `".5"` and `"5."` are errors, and returns the `Float64` nearest the decimal (rounded once, a tie to even), so `parse_float64(float_to_string(x))` is `x` for every finite `x`; a decimal whose nearest `Float64`, by that one rounding, is not finite (from `2^1024 - 2^970` up in magnitude) is `Err("out of range")`, so a decimal a little above the largest `Float64` that still rounds to it parses as it. `parse_bool` is strict: only `"true"` and `"false"` (lowercase) are valid. `base64_encode` encodes a string to standard Base64 (RFC 4648); `base64_decode` returns `Result<String, String>`, failing on invalid length or characters, or on decoded bytes that are not UTF-8 (`Err("invalid UTF-8 at byte N")`). `url_encode` percent-encodes a string for use in URLs (RFC 3986), leaving unreserved characters (`A-Z`, `a-z`, `0-9`, `-`, `_`, `.`, `~`) unchanged; `url_decode` returns `Result<String, String>`, failing on a malformed `%XX` sequence (`Err("invalid percent-encoding")`), or on decoded bytes that are not UTF-8 (`Err("invalid UTF-8 after percent-decoding")`); a malformed sequence is reported first, and `+` is itself, not a space. `url_parse` decomposes a URL into its RFC 3986 components, returning `Result<UrlParts, String>` where `UrlParts(scheme, authority, path, query, fragment)` is a built-in ADT with five String fields; it returns `Err("missing scheme")` if no `:` is found. `url_join` reassembles a `UrlParts` value into a URL string. `UrlParts` is in every program, so match on it directly (`UrlParts(@String, @String, @String, @String, @String) -> ...`) with no local declaration.

#### Bytes

An `Array<Byte>` holds bytes, one to an element. `string_to_bytes` gives a string's UTF-8 bytes, and `bytes_to_string` decodes bytes to a string: `Ok` for well-formed UTF-8, otherwise `Err("invalid UTF-8 at byte N")`, where `N` is the offset of the first byte of the first sequence that is not well formed. `base64_encode_bytes` and `base64_decode_bytes` are Base64 (RFC 4648) over bytes, so a payload that is not text, such as an image, decodes to what it is. `IO.read_bytes` and `IO.write_bytes` read and write a file's bytes unchanged.

<!-- vera:run fn="main" stdout="6 bytes, aMOpbGxv, héllo" -->
```vera
private fn decoded(@Array<Byte> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match bytes_to_string(@Array<Byte>.0) {
    Ok(@String) -> @String.0,
    Err(@String) -> @String.0
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Array<Byte> = string_to_bytes("héllo");
  IO.print(string_concat(int_to_string(array_length(@Array<Byte>.0)), " bytes, "));
  IO.print(string_concat(base64_encode_bytes(@Array<Byte>.0), ", "));
  match base64_decode_bytes("aMOpbGxv") {
    Ok(@Array<Byte>) -> IO.print(decoded(@Array<Byte>.0)),
    Err(@String) -> IO.print(@String.0)
  }
}
```

### Markdown operations

<!-- vera:skip-parse category="FRAGMENT" reason="md_parse / md_render signatures, bare calls" -->
```vera
md_parse(@String.0)                     -- returns MdBlock
md_render(@MdBlock.0)                   -- returns String
md_has_heading(@MdBlock.0, @Nat.0)      -- returns Bool
md_has_code_block(@MdBlock.0, @String.0) -- returns Bool
md_extract_code_blocks(@MdBlock.0, @String.0) -- returns Array<String>
```

`md_parse` parses a Markdown string into a typed `MdBlock` document tree. Every string is a document, so it returns the `MdDocument(...)` itself, not a `Result`: use it directly, with no `match` on `Ok`. `md_render` converts an `MdBlock` back to canonical Markdown text. `md_has_heading` checks whether the document contains a heading at the given level, which its `requires` holds to 1–6: `vera verify` refuses a call whose level can be out of range (`E501`). Where it cannot tell, as for a closure's parameter, it warns (`E532`) and the level is checked at run time. Guard a computed level with `if @Nat.0 >= 1 && @Nat.0 <= 6 then { ... } else { ... }`. `md_has_code_block` checks for a fenced code block with the given language tag (use `""` for untagged blocks). `md_extract_code_blocks` returns an array of code content strings for all blocks matching the language.

Two built-in ADTs represent the Markdown document structure:

**MdInline**: inline content within blocks:
- `MdText(String)`: plain text
- `MdCode(String)`: inline code
- `MdEmph(Array<MdInline>)`: emphasis (*italic*)
- `MdStrong(Array<MdInline>)`: strong (**bold**)
- `MdLink(Array<MdInline>, String)`: link with text and URL
- `MdImage(String, String)`: image with alt text and source

**MdBlock**: block-level content:
- `MdParagraph(Array<MdInline>)`: paragraph
- `MdHeading(Nat, Array<MdInline>)`: heading with level (1–6)
- `MdCodeBlock(String, String)`: fenced code block (language, code)
- `MdBlockQuote(Array<MdBlock>)`: block quote
- `MdList(Bool, Array<Array<MdBlock>>)`: list (ordered?, items)
- `MdThematicBreak`: horizontal rule
- `MdTable(Array<Array<Array<MdInline>>>)`: table (rows of cells)
- `MdDocument(Array<MdBlock>)`: top-level document

All Markdown functions are pure and available without imports. Pattern match on `MdBlock` and `MdInline` constructors to traverse the document tree.

### HTML operations

`HtmlNode` is a built-in ADT for parsing and querying HTML documents. Parse HTML strings, query elements with CSS selectors, and extract text content. All operations are pure.

<!-- vera:skip-parse category="FRAGMENT" reason="HTML built-in examples (html_parse/html_query/etc.), bare calls" -->
```vera
html_parse(@String.0)                    -- returns Result<HtmlNode, String> (parse HTML)
html_to_string(@HtmlNode.0)             -- returns String (serialize to HTML)
html_query(@HtmlNode.0, @String.0)      -- returns Result<Array<HtmlNode>, String> (CSS selector query)
html_text(@HtmlNode.0)                  -- returns String (extract text content)
html_attr(@HtmlNode.0, @String.0)       -- returns Option<String> (get attribute value)
```

`html_parse` is strict: it never repairs a document. Every element that is not void is closed by its own end tag, in order, so `<p>a`, `<b><i>x</b></i>` and `<ul><li>a</ul>` are each an `Err` that says what is wrong, where: `html_parse: <p> at byte 0 is not closed`. It returns an `HtmlDocument`, the node above the document's top-level nodes, which holds the doctype (`Some("html")`) and every top-level element, comment and text, whitespace included. So `html_parse("<p>a</p>")` is `Ok(HtmlDocument(None, [HtmlElement("p", ...)]))`: use `html_query` to reach an element rather than matching on the result. Names are lower-cased, references are read (`&amp;`, `&#x41;`, and every named one spelt with its `;`), and the text of `script`, `style`, `xmp`, `iframe`, `noembed` and `noframes` is kept as written. A document is also an `Err` where a browser would read one of its strings as markup, as with `<style/>` or a `<b>` in a `title` inside an `svg` (spec §9.7.4 lists them). Real pages often leave end tags out, so handle the `Err`.

`html_query` reads a selector of compounds separated by whitespace, each a tag name (`div`), a class (`.classname`), an ID (`#id`) or an attribute's presence (`[href]`); whitespace is the descendant combinator, so `div p` finds a `p` at any depth inside a `div`. It returns the matching elements in document order, the node itself included, and a selector outside that grammar (`a > b`, `a.b`, `*`, `:hover`, an empty one) is `Err` with a sentence naming the character and its byte offset, never an empty array. `html_text` concatenates all text content in document order, excluding comments. `html_to_string` writes the text of `script`, `style`, `xmp`, `iframe`, `noembed` and `noframes` unchanged and escapes every other text. Whatever `html_parse` returns, it writes, and parsing that string gives the same tree. For a tree the program builds it has a precondition, which spec §9.7.4 states: nothing the tree holds may be read as markup it is not. A name outside HTML's grammar, a `script` whose text holds `</script>`, a comment holding `-->`, a doctype holding `>`, a child of `script`, `style`, `textarea`, `title`, `xmp`, `iframe`, `noembed` or `noframes` that is not text, a `plaintext` or `frameset` element, a `col` directly in a `template`, an `HtmlDocument` inside another node, or, inside an `svg`, `math` or `select`, a `style` or other raw text holding a tag or a reference (`&lt;`) stops the program at the call. The verifier cannot decide that precondition, so `vera verify` warns `E532` at every `html_to_string` call. `html_attr` returns `None` for non-element nodes or missing attributes. A document can nest to any depth.

**HtmlNode constructors:**

- `HtmlElement(String, Map<String, String>, Array<HtmlNode>)`: element (tag name, attributes, children)
- `HtmlText(String)`: text content
- `HtmlComment(String)`: HTML comment
- `HtmlDocument(Option<String>, Array<HtmlNode>)`: a whole document (doctype, top-level nodes), which `html_parse` returns

<!-- vera:skip-parse category="FRAGMENT" reason="HTML constructor match expression, bare expression" -->
```vera
let @Result<HtmlNode, String> = html_parse("<div><a href=\"url\">link</a></div>");
match @Result<HtmlNode, String>.0 {
  Ok(@HtmlNode) -> {
    match html_query(@HtmlNode.0, "a") {
      Ok(@Array<HtmlNode>) -> IO.print(int_to_string(array_length(@Array<HtmlNode>.0))),
      Err(@String) -> IO.print(@String.0)
    }
  },
  Err(@String) -> IO.print(@String.0)
}
```

All HTML functions are pure and available without imports. Pattern match on `HtmlNode` constructors to traverse the document tree.

### Regular expressions

<!-- vera:skip-parse category="FRAGMENT" reason="Regex built-in examples, bare calls" -->
```vera
regex_match(@String.0, @String.1)                -- returns Result<Bool, String>
regex_find(@String.0, @String.1)                 -- returns Result<Option<String>, String>
regex_find_all(@String.0, @String.1)             -- returns Result<Array<String>, String>
regex_replace(@String.0, @String.1, @String.2)   -- returns Result<String, String>
```

All four take the input string first and the pattern second; `regex_replace` takes the replacement third. A pattern or a replacement the language below does not have is `Err(msg)`, the message naming the byte and what to write; there is no trap and no pattern that takes exponential time. Matching takes time proportional to the input's length times the ways the pattern has open at each character: over letters `[a-z]+@` has two open and `[a-z]{1,64}@` has 65, so write a count only where the count matters. `regex_replace` adds the length of its replacement and of its result, and each `\0` to `\9` in the replacement copies the whole of what it names. The functions are the module's own code, so every target gives the same result (spec §9.6.20).

**The pattern language** is small and is not Python's or JavaScript's:

- `a`, `é`, `.` (any character but a line feed), `[a-z_]`, `[^a-z]`, `(...)` (always a numbered group), `x|y`, `^`, `$`, `\b`, `\B`.
- `*`, `+`, `?`, `{n}`, `{n,}`, `{n,m}`, all greedy, counts to 1000 (nested counts multiply, and the product is held to 1000 too).
- `\d`, `\w` and `\s` and their capitals, which are **ASCII** sets: `é` is not `\w`.
- `\` before one of `\ . ^ $ | ? * + ( ) [ ] { }` is that character; inside a class, before one of `\ ] [ ^ -`, wherever it stands: `[\w.\-]`, never `[\w.-]`. In a Vera string literal each `\` is written `\\`.

**Refused** (each `Err` says what to write instead): lazy `*?` and possessive `*+` quantifiers, `(?:...)`, `(?i)` and every other `(?`, lookaround, backreferences, `\n` or `\t` in the pattern (write the character: `"\n"` in the Vera string), an escape that is not needed (`\-` outside a class, `[\.]`), an unescaped `]`, `{` or `}` outside a class, an unescaped `-`, `^` or `[` inside one, `{0,1}` for `?`, and an empty pattern or alternative. `^` and `$` match only at the input's start and end, never at a line's.

`regex_match` tests whether the pattern matches anywhere in the input (substring match, not full-string). `regex_find` returns the first matching substring wrapped in `Option`. `regex_find_all` returns all non-overlapping matches as an `Array<String>`, always the full match strings (group 0), even when the pattern contains capture groups; an empty match beside the match before it is not one. `regex_replace` replaces only the **first** match; in its replacement `\\0` is the match, `\\1` to `\\9` a group (empty when the group took no part) and `\\\\` a backslash, as written in a Vera string literal, and `$` is an ordinary character.

<!-- vera:skip-parse category="FRAGMENT" reason="Regex Result matching example, bare expression" -->
```vera
let @Result<Bool, String> = regex_match("hello123", "\\d+");
match @Result<Bool, String>.0 {
  Ok(@Bool) -> if @Bool.0 then { IO.print("found digits") } else { IO.print("no digits") },
  Err(@String) -> IO.print(string_concat("Error: ", @String.0))
}
```

All regex functions are pure and available without imports.

### Numeric operations

<!-- vera:skip-parse category="FRAGMENT" reason="Numeric built-in examples, bare calls" -->
```vera
abs(@Int.0)                         -- returns Nat (absolute value)
min(@Int.0, @Int.1)                 -- returns Int (smaller of two)
max(@Int.0, @Int.1)                 -- returns Int (larger of two)
floor(@Float64.0)                   -- returns Int (round down)
ceil(@Float64.0)                    -- returns Int (round up)
round(@Float64.0)                   -- returns Int (nearest, a tie away from zero)
sqrt(@Float64.0)                    -- returns Float64 (square root)
pow(@Float64.0, @Int.0)             -- returns Float64 (exponentiation)
```

`abs` returns `Nat` because absolute values are non-negative. `floor`, `ceil`, and `round` convert `Float64` to `Int`; they trap as `float_conversion` on NaN, an infinity, or a value outside the `Int` range `[-2^63, 2^63)`. `round` takes a tie away from zero: `round(2.5)` is `3` and `round(-2.5)` is `-3`. `pow` takes an `Int` exponent; negative exponents produce reciprocals (`pow(2.0, -1)` is `0.5`). The integer builtins (`abs`, `min`, `max`) are fully verifiable by the SMT solver (Tier 1). The float builtins fall to Tier 3 (runtime).

### Logarithmic, trigonometric, and numeric utility functions

<!-- vera:skip-parse category="FRAGMENT" reason="Math built-in examples (log/trig/constants/clamp), bare calls" -->
```vera
log(@Float64.0)                     -- natural logarithm (base e)
log2(@Float64.0)                    -- base-2 logarithm
log10(@Float64.0)                   -- base-10 logarithm
sin(@Float64.0)                     -- sine (radians)
cos(@Float64.0)                     -- cosine (radians)
tan(@Float64.0)                     -- tangent (radians)
asin(@Float64.0)                    -- inverse sine, returns [-π/2, π/2]
acos(@Float64.0)                    -- inverse cosine, returns [0, π]
atan(@Float64.0)                    -- inverse tangent, returns (-π/2, π/2)
atan2(@Float64.0, @Float64.1)       -- quadrant-correct angle from (y, x)
pi()                                -- 3.141592653589793
e()                                 -- 2.718281828459045
sign(@Int.0)                        -- returns Int: -1, 0, or 1
clamp(@Int.0, @Int.1, @Int.2)       -- clamp(v, lo, hi) -> Int; requires lo <= hi
float_clamp(@Float64.0, @Float64.1, @Float64.2)  -- Float64 clamp; requires lo <= hi
```

The log and trig functions are FDLIBM 5.3, compiled into the module (spec §9.6.10): a call gives the same bits on every host, but for the sign and payload of a `NaN` result, which WebAssembly leaves to the engine. They follow FDLIBM's stated cases: `NaN` for out-of-domain inputs (e.g. `log(-1.0)`, `asin(2.0)`), and no trap. The logarithms' zero pole is not a domain error: `log(0.0)` / `log2(0.0)` / `log10(0.0)` return `-Infinity`. `log2` of a power of two is its exponent exactly. The argument order for `atan2` is `(y, x)`, matching POSIX / Python / JavaScript: `atan2(1.0, 1.0)` is `π/4`. `sign` and `clamp` are inlined as WAT: no host call computes their value. `pi()` and `e()` are the same numbers to `vera verify`, so `ensures(@Float64.result > 3.0)` over `pi()` is proved. `clamp` and `float_clamp` require `lo <= hi`, a declared precondition obligated at each call like a `requires`. `vera verify` reports E501 where a counterexample exists: `clamp(5, 10, 0)`, or bounds that are parameters nothing orders, which need a `requires(@Int.1 <= @Int.0)` (for `clamp(@Int.2, @Int.1, @Int.0)`) or an `if` that orders them. Where it cannot decide the order (bounds from `Random`, say), it reports E532, a warning, and accepts the call. Every call is checked when it runs: a reversed interval stops the program with a contract violation. A NaN bound fails `float_clamp`'s precondition; a NaN value within valid bounds returns NaN. `pi()` and `e()` inline as `f64.const` constants. The log and trig functions fall to Tier 3 verification (the solver has no model of them).

### Type conversions

<!-- vera:skip-parse category="FRAGMENT" reason="Type conversions, bare calls" -->
```vera
int_to_float(@Int.0)                -- returns Float64 (int to float)
float_to_int(@Float64.0)           -- returns Int (truncation toward zero)
nat_to_int(@Nat.0)                 -- returns Int (the identity: every Nat is an Int)
int_to_nat(@Int.0)                 -- returns Option<Nat> (None if negative)
byte_to_int(@Byte.0)              -- returns Int (zero-extension)
int_to_byte(@Int.0)               -- returns Option<Byte> (None if out of 0..255)
```

Vera has no implicit numeric conversions; use these functions to convert between numeric types. `int_to_float` and `byte_to_int` are widening conversions that always succeed (a `@Byte` is `0..255`, always in i64 range). `nat_to_int` widens `@Nat → @Int` as the identity, the same no-op as the implicit `@Nat → @Int` coercion, so it is never needed for widening. `float_to_int` truncates toward zero and traps on NaN, an infinity, or a value outside the range of `Int`. `int_to_nat` and `int_to_byte` are checked narrowing conversions that return `Option`; pattern match on the result to handle the failure case. The verifier reads `byte_to_int` and `nat_to_int` as the identity (Tier 1), and knows the value of `int_to_float` and `float_to_int` for a constant argument (Tier 1), except that a `float_to_int` constant with no `Int` result is refused (`E529`, spec §6.4.3); a contract that needs the value for any other argument, or the result of `int_to_nat` or `int_to_byte`, is Tier 3 (runtime). No proof uses the range of a `Byte` ([#2136](https://github.com/aallan/vera/issues/2136)): over `byte_to_int(@Byte.0)`, `ensures(@Int.result <= 255)` is checked at run time (E522), and `ensures(@Int.result <= 100)`, which a `Byte` breaks, is E500. The predicate of a refined `Byte` is treated alike: a claim that only it proves is checked at run time.

`Byte` is excluded from arithmetic operators (`+`, `-`, `*`, `/`, `%`, unary `-`) at type-check time: `@Byte.0 + @Byte.1` produces `E140`. For byte-level math, convert to `Int` via `byte_to_int`, do the arithmetic in `@Int`, and convert back via `int_to_byte` if needed. Direct `@Byte` arithmetic (with verified underflow + overflow guards) is an open design question, [#564](https://github.com/aallan/vera/issues/564); the convention keeps the verifier's range-checking story focused on `@Nat` (where only underflow can occur).

### Float64 predicates

<!-- vera:skip-parse category="FRAGMENT" reason="Float64 predicate and constant examples, bare calls" -->
```vera
float_is_nan(@Float64.0)           -- returns Bool (true if NaN)
float_is_infinite(@Float64.0)      -- returns Bool (true if ±infinity)
nan()                              -- returns Float64 (quiet NaN)
infinity()                         -- returns Float64 (positive infinity)
```

`float_is_nan` and `float_is_infinite` test for IEEE 754 special values. `nan()` and `infinity()` construct them; use `0.0 - infinity()` for negative infinity. All four are Tier 1: the verifier models `Float64` as IEEE 754 binary64 (spec §6.3.1), so it proves `float_is_nan(nan())` and `float_is_infinite(0.0 - infinity())`. No float literal is infinity: a literal whose nearest `Float64` is not finite, from `2^1024 - 2^970` up (309 digits before the point), is refused (E041), so write `infinity()` where infinity is meant. A non-zero literal too small for `Float64` is accepted and rounds, to `0.0` below half the smallest subnormal.

**Float postconditions are near the solver's ceiling.** Contract predicates over `@Float64` are discharged against Z3's IEEE-754 sort, which costs roughly an order of magnitude more solver time than the integer equivalent of the same shape: a two-branch absolute difference runs to several seconds where the `@Int` version takes a fraction of one. Shapes that land near the default per-query budget (10 s) are therefore host-sensitive: the same program can report Tier 1 on a fast machine and Tier 3 on a slow or busy one. When a float contract falls to Tier 3, re-run it with a larger budget (`vera verify --timeout-ms 60000 file.vera`, or `VERA_Z3_TIMEOUT_MS` for a whole session) before concluding anything: a claim that proves with more time needed time, while one that stays Tier 3 at any budget is standing behind something the solver cannot see through at all, such as `sqrt` or `asin`. Only the second kind is a reason to restate the contract.

**Redeclaring a built-in effect is an error (E152)**: an `effect IO { ... }` block (or `State<T>`, `Exn<E>`, `Http`, `Random`, `Inference`, `DB`, `Diverge`, `Async`, `HttpServer`) is rejected at `vera check`, whether or not its operation signatures match the built-in. The operations come with the effect row: write `effects(<IO>)` on the function and call `IO.print(...)`. Beyond one canonical form, the block cannot be honoured: code generation routes a qualified `IO.op(...)` by its qualifier and operation name alone, to the fixed host import they select or, for `IO.read_file` and `IO.write_file`, to the standard library's definition over the byte operations, and never reads the declaration, so a divergent signature would compile to invalid WebAssembly that traps at `run`. Give a different effect a distinct name (e.g. `Logger`).

**Redefining a built-in is an error (E151)**: a function whose name matches a built-in (e.g. `abs`, `array_length`, `clamp`, `int_to_string`) is rejected at `vera check`. Built-ins are always in scope as the single canonical definition, so a second one is both redundant (one canonical form) and, for the verifier-modelled built-ins, silently unsound: the verifier would reason with the built-in's model while codegen runs your body. Call the built-in directly (no import needed), or give your function a distinct name (e.g. `magnitude`) for different behaviour. The prelude's own functions (`option_map`, `option_and_then`, `option_unwrap_or`, `result_map`, `result_unwrap_or`, `json_*`, `html_attr`) are reserved the same way, in every file and for a `where` helper too: the prelude is a module whose names are reserved, so `fn json_get(...)` is refused and renaming it (`json_get_custom`) is the fix.

**Declaring a data type with a built-in type's name is an error (E158)**: `data Array { ... }`, `data Map { ... }`, `data Set { ... }`, `data Future { ... }` and `data Tuple { ... }` are rejected at `vera check`, with any number of type parameters, at the entry file and inside a module alike. The compiler recognises `Future` and `Tuple` *by name* throughout code generation (how a value is rendered, compared and laid out), so a declaration of one could not be told apart from the built-in: under a `data Tuple`, `show(MkShadow(7))` would print `(7)`, dropping the constructor name. A declaration of `Array`, `Map` or `Set` with the built-in's number of type parameters is the same type as the built-in to the type checker, so a built-in value would be accepted where the declaration's is expected and read through the wrong layout. It is the same rule that reserves built-in function names (E151) and built-in effect names (E152). For `Future` and `Tuple` it also covers a **constructor** name inside any ADT (`data Box { Tuple(Bool) }` is also E158, because code generation flattens constructor layouts by name and the user's would displace the built-in carrier's); a constructor may still be called `Array`, `Map`, `Set` or `Decimal`. The prelude's data types (`Option`, `Result`, `Ordering`, `UrlParts`, `Json`, `HtmlNode`, `Decimal`, `MdBlock`, `MdInline`, `Request`, `Response`) and the built-in type names are reserved at every binder that declares a type name: a `data` declaration, a `type` alias (`type Decimal = Int;`) and a type parameter (`forall<Array>`) of one of those names are each E158, in the entry file and in a module. A constructor may still share a prelude constructor's name (`data Box { Less(Bool) }` is legal). Rename the declaration (`data Money`, not `data Decimal`), or use the built-in directly.

The reserved names, in full, from `vera.prelude` (the one source):

<!-- render_lists:begin reserved-names -->
- A function or a `where` helper (`E151`): `acos`, `asin`, `atan`, `atan2`, `base64_decode`, `cos`, `decimal_abs`, `decimal_add`, `decimal_compare`, `decimal_div`, `decimal_eq`, `decimal_from_float`, `decimal_from_int`, `decimal_from_string`, `decimal_mul`, `decimal_neg`, `decimal_round`, `decimal_sub`, `decimal_to_float`, `decimal_to_string`, `html_attr`, `html_parse`, `html_query`, `html_text`, `html_to_string`, `io_read_char`, `io_read_file`, `io_read_line`, `io_write_file`, `json_array_get`, `json_array_length`, `json_as_array`, `json_as_bool`, `json_as_int`, `json_as_number`, `json_as_object`, `json_as_string`, `json_get`, `json_get_array`, `json_get_bool`, `json_get_int`, `json_get_number`, `json_get_string`, `json_has_field`, `json_keys`, `json_parse`, `json_stringify`, `json_type`, `log`, `log10`, `log2`, `md_extract_code_blocks`, `md_has_code_block`, `md_has_heading`, `md_parse`, `md_render`, `option_and_then`, `option_map`, `option_unwrap_or`, `random_bool`, `random_float`, `random_int`, `regex_find`, `regex_find_all`, `regex_match`, `regex_replace`, `result_map`, `result_unwrap_or`, `sin`, `string_capitalize`, `string_chars`, `string_graphemes`, `string_is_alpha`, `string_is_alphanumeric`, `string_is_char_boundary`, `string_is_digit`, `string_is_lower`, `string_is_upper`, `string_is_whitespace`, `string_lower`, `string_reverse`, `string_strip`, `string_trim_end`, `string_trim_start`, `string_upper`, `string_words`, `tan`, `url_decode`.
- A `data` declaration, a `type` alias or a type parameter (`E158`): `Array`, `Decimal`, `Future`, `HtmlNode`, `Json`, `Map`, `MdBlock`, `MdInline`, `Option`, `Ordering`, `Request`, `Response`, `Result`, `Set`, `Tuple`, `UrlParts`.
<!-- render_lists:end reserved-names -->

**Names beginning `vera_` belong to the library (E154)**: do not name a function, a `where` helper or an effect or ability operation `vera_...`, and do not call one; the library's internal functions live there, a program cannot reach them by name, and the rule is the function-name form of the reserved `Vera` type prefix (`veranda_count` and `vera` are ordinary names).

**Two declarations may not share a constructor name (E159)**: within one file, two `data` declarations may not both declare a constructor of the same name: `private data A1 { Pair(Int, Int) }` beside `private data A2 { Pair(Bool, Bool) }` is rejected at `vera check`, located at the second declaration and naming the first. Constructor names are resolved by name alone, so one namespace cannot hold two. It is the single-file sibling of E157 (two imports). Taking a *prelude* constructor's name is a different shape and stays legal (the prelude's type and function names are reserved, its constructor names are not), as is shadowing an *imported* constructor (§8.5.2).

**Reserved function names (E153)**: four groups of identifier cannot be a function name. `old` and `new` are contract state forms, so `old(...)` / `new(...)` always parses as a reference to an effect's before/after state (Chapter 7, Section 7.9.2) and never as a call. `assert`, `assume`, `forall`, `exists`, `match`, `if`, `let`, `fn`, `true` and `false` are keywords the lexer admits as a name after `fn` but reads as the keyword everywhere else, so `match(3)` in a body does not parse as a call either. `resume` is not a keyword and a declaration does parse, but inside every handler clause body `resume` is the resumption operator, so a function of that name would give one spelling two meanings by position; writing `resume(...)` inside a handler clause is unaffected. The 21 contextual keywords (`ability`, `data`, `decreases`, `effect`, `effects`, `else`, `ensures`, `import`, `in`, `invariant`, `module`, `op`, `private`, `public`, `pure`, `requires`, `result`, `then`, `type`, `where` and `with`) would parse and run as function names, but spec §1.4 reserves them, so they are refused too. A function under any of these names (top-level, `where`-helper, or in an imported module) is rejected at `vera check`; rename it (the diagnostic suggests a name, such as `combined_with` for `with`). Only the exact identifiers are reserved: `older`, `renew`, `matched`, `resumed` and the like are ordinary function names. `handle` is the one keyword still available, because `public fn handle(@Request -> @Response)` is the entry point `vera serve` invokes from the host (Chapter 9, Section 9.5.6).

Example:

```vera
private fn greet(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat("Hello, ", @String.0)
}
```

## Contracts

### requires (preconditions)

Conditions that must hold when the function is called:

<!-- vera:skip-parse category="FRAGMENT" reason="Requires clause example, not full function" -->
```vera
private fn safe_divide(@Int, @Int -> @Int)
  requires(@Int.1 > 0)
```

### ensures (postconditions)

Conditions guaranteed when the function returns. Use `@T.result` to refer to the return value:

<!-- vera:skip-parse category="FRAGMENT" reason="Ensures clause example, not full function" -->
```vera
  ensures(@Int.result == @Int.0 / @Int.1)
```

A contract performs no effect, whatever the function's effects clause names: an effect operation in a `requires`, `ensures`, `decreases`, `assert`, `assume` or refinement predicate, or a call to a function that performs one, is refused (`E187`), so perform it in the body, bind its value with `let`, and check that value with `assert`.

### decreases (termination)

Required on **every** recursive function whose effect row does not name `Diverge`, pure or effectful: the expression must strictly decrease on each recursive call so Z3 can discharge termination.  A function is recursive when it lies on a cycle of calls, whether it calls itself directly, through a `where` helper, through a closure or handler clause in its own body, or through other top-level functions.  Every function on the cycle that does not name `Diverge` needs its own `decreases`, and the measure must decrease on every call from one member of the cycle to another.  A recursive function with neither a `decreases` clause nor `Diverge` is rejected at check time (`E137`).  An `<IO>` loop that counts up to a bound takes the distance left as its measure; see the FizzBuzz loop in the [Iteration](#iteration) section.  A contract cannot call back into its own function, directly or through other calls (`E138`).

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
    @Nat.0 * factorial(@Nat.0 - 1)
  }
}
```

For nested recursion, use lexicographic ordering: `decreases(@Nat.0, @Nat.1)`.  A function has one `decreases` clause, so several components go in that clause as a tuple; a second clause is rejected (`E194`).

**A precondition no argument can satisfy is not a proof.** `requires(@Int.0 > 5 && @Int.0 < 3)` has no model, so every obligation in the function would discharge from a contradiction, and the body is never checked against a reachable state. `vera verify` reports **E538**, an ERROR, and refuses the program at the definition; the function's *proved* obligations are demoted to `tier3_unguarded` (counted in no tier).  An obligation that came back anything else (`violated`, `tier3`, `tier3_unguarded`) keeps its status and its own code, because a contradiction can only manufacture a proof and that verdict was reached for some other reason.  A call to such a function reports the ordinary `E501` when the callee is monomorphic; through a `forall` generic it is only disclosed. A top-level `assume` is a premise here too, because it is taken on trust rather than discharged: `assume(@Int.0 < 3); assume(@Int.0 > 5);` is the same contradiction, and the diagnostic points at the `assume` rather than at a `requires` that may be blameless. A branch or `match` arm whose guard cannot hold is *unreachable* rather than contradictory, and is not reported. The same demotion under **E539** means the premises contradict a fact derived from the program: a callee's postcondition, a refined return, a declared-type fact.  Usually that is the program disagreeing with itself (an `assume` or a `requires` no callee's contract permits) and the fix is to weaken one of them; only when no such premise is at fault is the derived fact the compiler's, and worth reporting. E539 stays a warning where E538 is an error: the premise at fault there can be one you do not control, so the run declines to certify rather than refusing your program.  A third code, **E540**, is neither: it means the premises could not be SHOWN satisfiable and they use arithmetic outside the decidable fragment (a product or a division of two slot references), so Tier 1 is withheld rather than claimed; raise `--timeout-ms` or replace the nonlinear premise with a linear bound.  E539 also covers the case where the solver could not decide which layer is at fault: E538 refuses only on a REFUTATION of your own premises, so a budget too small to attribute the contradiction never refuses your program.

The measure must have a well-founded ordering: `Nat`, `Int`, a data type (ordered by structural size), or a lexicographic tuple of these; a `Float64`/`String`/`Bool` measure is rejected at check time (`E127`). A measure Z3 cannot prove is checked at run time: a recursive re-entry whose measure fails to strictly decrease (or goes negative) traps with a message naming the function, instead of looping forever. Self-recursive tail calls keep tail-call optimisation (the hop is checked at the call site, so guarded iteration still runs at constant stack depth); only *mutually*-recursive tail calls between guarded functions fall back to plain calls. An ADT measure of a *parameterized* type (`List<Int>`) is not runtime-ranked, and a function declaring `Exn` gets no runtime guard (a throw would unwind past the state restores). In both cases `vera verify` still reports an unproved measure as a Tier 3 runtime check (`E525`) that nothing performs, so prove those measures statically.

### Workflow: writing contracts incrementally

**Start with scaffolding, then strengthen.** A function with placeholder contracts type-checks
and compiles:

<!-- vera:skip-parse category="FRAGMENT" reason="Contracts scaffolding template" -->
```vera
requires(true) ensures(true)
```

Fill in real contracts *after* the body type-checks cleanly. Strengthen in this order:

1. Write `requires(true) ensures(true)` and run `vera check` to confirm the body is correct first.
2. Add a `requires` condition for each invariant the caller must satisfy.
3. Add an `ensures` condition describing what the function guarantees. Use `@T.result` for the
   return value.
4. Run `vera verify`, **not only `vera check`**, to confirm contracts are statically provable.
   `vera check` only type-checks; `vera verify` runs Z3.
5. If `vera verify` reports a contract will be checked at runtime (Tier 3), the Z3 solver could
   not prove it. Re-run with a larger budget first (`vera verify --timeout-ms 60000 file.vera`);
   if it stays Tier 3, simplify the contract expression.
   When the solver has worked on one obligation for more than two seconds, `vera verify` writes
   one `still working:` line to stderr, naming the function, what it is asked
   about it, and the place. It is not an error and not in the `--json` output; `--quiet` leaves
   it out.
6. Run `vera test` to find counterexamples. If `vera test` reports a failure, the contract is
   reachable and the function body is wrong.

### Quantified expressions

<!-- vera:skip-parse category="FRAGMENT" reason="Quantified expression examples, bare calls" -->
```vera
-- For all indices in [0, bound):
forall(@Nat, array_length(@Array<Int>.0), fn(@Nat -> @Bool) effects(pure) {
  @Array<Int>.0[@Nat.0] > 0
})

-- There exists an index in [0, bound):
exists(@Nat, array_length(@Array<Int>.0), fn(@Nat -> @Bool) effects(pure) {
  @Array<Int>.0[@Nat.0] == 0
})
```

The predicate takes exactly one parameter, the index, typed `@Nat` or `@Int` (or an alias of either), and returns `@Bool`. The index runs over every value from 0 up to the bound, so a refined parameter such as `fn(@{ @Nat | @Nat.0 < 10 } -> @Bool)` is refused (`E179`). Put the condition on the index type instead, `forall(@{ @Nat | @Nat.0 < 10 }, n, ...)`, which ranges over the values that satisfy it, or test it in the body: `P ==> Q` for `forall`, and `P && Q` for `exists`. The index type itself must be `@Nat` or `@Int`, or a refinement of one (`E186`). In a generic, a type parameter is accepted as the index type but not as the predicate's parameter or result (`E179`) or as the bound's type (`E128`), whatever the generic is instantiated at: write `@Nat`, `@Int` or `@Bool` there.

## Effects

Vera is pure by default. All side effects must be declared.

### Declaring effects on functions

<!-- vera:skip-parse category="FRAGMENT" reason="Effect declarations list" -->
```vera
effects(pure)                    -- no effects
effects(<IO>)                    -- performs IO
effects(<Http>)                  -- network access
effects(<State<Int>>)            -- uses integer state
effects(<State<Int>, IO>)        -- multiple effects
effects(<Http, IO>)              -- network + IO
effects(<Async>)                 -- async computation
effects(<HttpServer>)            -- HTTP request handler (vera serve)
effects(<Random>)                -- non-deterministic (random number generation)
effects(<DB>)                    -- SQL database access
effects(<Diverge>)               -- may not terminate
effects(<Diverge, IO>)           -- divergent with IO
```

`Diverge` is a built-in marker effect with no operations. Its presence in the
effect row signals that the function may not terminate. Functions without
`Diverge` must be proven total (via `decreases` clauses on recursion). Use it
for a loop with no bound, such as a server or read-eval loop: a function that
declares it needs no `decreases`, and compiles like any other; it has a
termination guard only if it also declares `decreases`. Like any effect, it
propagates: every function that calls a `Diverge` function must declare
`Diverge` too (`E125`), up to `main`.

Every entry of a row names a built-in effect. An effect variable may stand in
a function type's row, a parameter typed `fn(A -> B) effects(<E>)`, and never
in a function's own row: `forall<E> fn f(...) effects(<E>)` is refused at check
(`E340`), since code generation compiles each instantiation's types and never
its row. A user-declared effect (`effect Logger { op log(String -> Unit); }`)
checks as a declaration, and no row may name it: nothing implements its
operations, and a handler for it is refused too, so a row naming it, a
function's, a closure's or a function type's, is refused at check (`E340`),
and so is a call of one of its operations under a row that does not name it.
`State` and `Exn` take their type argument in a row: `effects(<State<Int>>)`,
never `effects(<State>)` (`E340`).

An operation is held to the row in force where it is performed, as a call to a
function is: `Random.random_int(1, 6)` in a function declared `effects(<IO>)`
is refused at the call (`E125`), and under `effects(pure)` the function is
refused (`E122`). A row variable names no effect, so `effects(<IO, E>)`
permits `IO`'s operations and no others. A handler's body is checked under the
row around it with the handled effect added. A closure's body is checked under
the closure's own row, which a handler around the closure does not extend, so
a closure that performs a `State` or `Exn` operation writes the handler inside
its own body (`E340` otherwise).

### Effect declarations

The IO effect is built-in, so no declaration is needed. It provides these operations:

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `IO.print` | `String -> Unit` | Print a string to stdout (no implicit newline; flushes per call) |
| `IO.read_line` | `Unit -> Result<String, String>` | Read a line from stdin, defined in the module over `IO.read_stdin_byte`, so the same on every host: `Ok` of the line without its `\n` (a `\r` before it is kept), `Err("EOF")` at end of input (an empty line is `Ok("")`), `Err("invalid UTF-8 at byte N")` for a line that is not UTF-8 |
| `IO.read_char` | `Unit -> Result<String, String>` | Read one character from stdin, defined in the module over `IO.read_key_byte`: cbreak mode on a Unix TTY, where Ctrl-D gives `Err("EOF")`; redirected input reads one character and gives `Err("EOF")` at end of input, and bytes that are not one UTF-8 character give `Err("invalid UTF-8 at byte 0")`.  On the browser target only given input is read: a key would need JSPI for suspend/resume. |
| `IO.read_stdin_byte` | `Unit -> Result<Byte, String>` | Read the next byte of stdin as it is; `Err("EOF")` at end of input |
| `IO.read_key_byte` | `Unit -> Result<Byte, String>` | Read the next byte of stdin as a key (cbreak mode on a Unix TTY); `Err("EOF")` at end of input |
| `IO.read_file` | `String -> Result<String, String>` | Read file contents: `bytes_to_string` of `IO.read_bytes`, defined in the module, so the same on every host.  No newline translation (a `\r\n` reads as it is), a byte-order mark kept as U+FEFF, and a file that is not UTF-8 is `Err("invalid UTF-8 at byte N")` (use `IO.read_bytes` for it) |
| `IO.write_file` | `String, String -> Result<Unit, String>` | Write the string's bytes to a file as they are, with no newline translation: `IO.write_bytes` of `string_to_bytes`, defined in the module |
| `IO.read_bytes` | `String -> Result<Array<Byte>, String>` | Read a file's bytes, unchanged (no UTF-8 decoding, no newline translation) |
| `IO.write_bytes` | `String, Array<Byte> -> Result<Unit, String>` | Write bytes to a file, unchanged |
| `IO.args` | `Unit -> Array<String>` | Get command-line arguments |
| `IO.exit` | `Int -> Never` | Exit with a status; requires `0 <= status <= 255` (`E501` where it can be outside) |
| `IO.get_env` | `String -> Option<String>` | Read environment variable |
| `IO.sleep` | `Nat -> Unit` | Pause execution for N milliseconds |
| `IO.time` | `Unit -> Nat` | Current Unix time in milliseconds |
| `IO.stderr` | `String -> Unit` | Print a string to stderr |

Do **not** write an `effect IO { ... }` block: redeclaring a built-in effect is a compile error (`E152`), whether or not the signatures match the built-in. The same holds for `State<T>`, `Exn<E>`, `Http`, `Random`, `Inference`, `DB`, `Diverge`, `Async`, and `HttpServer`. Declaring `effects(<IO>)` on the function is all that is needed; the operations follow from the effect row, so there is exactly one way to write the program.

**Output buffering and live writes.** Under `vera run` text mode, every `IO.print` call writes the string's bytes to standard output, with no newline translation on any platform (`"\n"` is one byte on Windows too), and flushes immediately, so animations, progress bars, REPLs, and any output using ANSI escape sequences (cursor home, clear screen) render in real time. The captured transcript is *also* preserved in memory so that if the program traps, every byte printed before the trap reaches `WasmTrapError.stdout` and the JSON envelope's `stdout` field. Under `vera run --json`, live mirroring is suppressed: the transcript lives only in the JSON envelope, because writing live to stdout would corrupt the envelope for downstream consumers parsing it. Programs do not need to call any "flush" operation; per-call flushing is the contract.

### Performing effects

Call the effect operations directly:

<!-- vera:no-run category="fixture" reason="reads data.txt, which the block does not create" -->
```vera
private fn greet(@String -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(@String.0);
  ()
}

public fn main(@Unit -> @Unit)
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

### State effects

```vera
private fn increment(@Unit -> @Unit)
  requires(true)
  ensures(new(State<Int>) == old(State<Int>) + 1)
  effects(<State<Int>>)
{
  let @Int = get(());
  put(@Int.0 + 1);
  ()
}
```

In `ensures` clauses, `old(State<T>)` is the state before the call and `new(State<T>)` is the state after.  Both name the cell of the function's own row.  Inside a `handle[State<T>]` for the same `T` or for a type parameter, in an anonymous function, and in a type they are refused (`E191`).  For a handler or an anonymous function, bind the value outside it first, `let @Int = new(State<Int>);`, and use the binding there.  A type's predicate reads only the value it refines, so write that condition in the `ensures` clause itself.

A `State<T>` cell has no default value: a handler gives the first one, `handle[State<Int>](@Int = 0) { ... } in { increment(()) }` (see [Effect handlers](#effect-handlers)). So nothing outside the program runs a function whose row names `State<T>`: `vera run`, `vera serve` and the rest refuse it (`E914`), and `vera test` gives the same code as a warning where it would have run it. Handle the cell in the function's own body, which is the one way for `main` and for an HTTP `handle`, or run a function that calls it inside a handler.

### Exception effects

The `Exn<E>` effect models exceptions with error type `E`. It is built-in, so no
declaration is needed, and writing one is `E152`. Its single operation is
`throw : E -> Never`, which never resumes.

Throw exceptions using the qualified call syntax:

```vera
private fn safe_div(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<String>>)
{
  if @Int.1 == 0 then {
    Exn.throw("division by zero")
  } else {
    @Int.0 / @Int.1
  }
}
```

Handle exceptions with `handle[Exn<E>]`:

<!-- vera:skip-check category="INCOMPLETE" code="E200" reason="calls safe_div, defined in the block above" -->
```vera
private fn try_div(@Int, @Int -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<String>] {
    throw(@String) -> None
  } in {
    Some(safe_div(@Int.0, @Int.1))
  }
}
```

The handler catches the exception and returns a fallback value. The `throw` handler clause receives the error value and must return the same type as the overall `handle` expression. Exception handlers do not use `resume`; throwing is non-resumable.

### Async effect

The `Async` effect enables asynchronous computation with `Future<T>`:

<!-- vera:skip-parse category="FRAGMENT" reason="Async effect row declarations, bare clauses" -->
```vera
effects(<Async>)                 -- async computation
effects(<IO, Async>)             -- async with IO
```

`async` and `await` are built-in generic functions:

```vera
private fn compute(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Async>)
{
  let @Future<Int> = async(@Int.1 * 2);
  let @Future<Int> = async(@Int.0 * 3);
  await(@Future<Int>.0) + await(@Future<Int>.1)
}
```

`async(expr)` evaluates `expr` and wraps the result in `Future<T>`. `await(@Future<T>.n)` unwraps it.

**Concurrency:** `async(Http.get(url))` and `async(Http.post(url, body))`, with call-free argument expressions, run **concurrently** in the native runtime: the request is issued on a worker thread at the `async(...)` point, and `await` blocks for the response. Fire several, then await them in any order to overlap network latency:

<!-- vera:no-run category="network" reason="calls Http, so a run would reach the network" -->
```vera
public fn fan_out(@String, @String -> @Bool)
  requires(true) ensures(true) effects(<Http, Async>)
{
  let @Future<Result<String, String>> = async(Http.get(@String.1));
  let @Future<Result<String, String>> = async(Http.get(@String.0));
  let @Result<String, String> = await(@Future<Result<String, String>>.1);
  let @Result<String, String> = await(@Future<Result<String, String>>.0);
  true
}
```

Every other `async` shape evaluates eagerly (sequential), and `Future<T>` is then `T`'s representation with no overhead. The checker warns (`W002`) when the argument's effect row falls outside the commutative whitelist `{Http, Async}` (e.g. an `IO`-effectful call), marking where eager evaluation is semantically required. The browser runtime is always eager (identical values, request fires at the `async` point).

### HttpServer effect

`HttpServer` is a marker effect (no operations) for **verified HTTP request handling**. Define a total handler and serve it with `vera serve prog.vera [--port N]`; the accept loop lives in the host, so no `Diverge` is involved and every contract on the handler is an ordinary obligation. `Request` / `Response` are built-in prelude ADTs:

<!-- vera:no-run category="non-scalar-entry" reason="its exported functions take Request parameters" -->
```vera
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) ->
      Response(200, map_new(), @String.0)
  }
}
```

Request fields: method, path, headers (`Map<String, String>`, names in lower case, a repeated header's values joined by `", "`, or `"; "` for `cookie`), body. A request that is not well formed, or not UTF-8, is answered 400 and never reaches the handler. In the match arm above the String bindings are method (`@String.2`, oldest), path (`@String.1`), body (`@String.0`, most recent). Response fields: status (`Int`), headers, body. Each request runs on a fresh instance (State cannot leak between requests); a runtime contract violation answers 500 with the trap diagnostic, and so does a response that cannot be written as returned: a status outside 200 to 599, a body with a 204, 205 or 304, or a control character other than a tab in a header value. It is native-only (no browser serving).

### Http effect

The `Http` effect enables network I/O. It is built-in, so no `effect Http { ... }` declaration is needed.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `Http.get` | `String -> Result<String, String>` | HTTP GET request |
| `Http.post` | `String, String -> Result<String, String>` | HTTP POST request (body as JSON; sends `Content-Type: application/json`) |

<!-- vera:skip-parse category="FRAGMENT" reason="Http effect declarations list" -->
```vera
effects(<Http>)                  -- network access
effects(<Http, IO>)              -- network + IO
```

Both operations return `Result<String, String>`: `Ok` with the response body on success, `Err` with the error message on failure. Compose with `json_parse` for typed API responses:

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

Like IO, `Http` is a built-in effect. Unlike IO, it has a fixed set of two operations, so there is no need to restrict operations via an explicit declaration.

### Inference effect

The `Inference` effect makes LLM calls explicit in the type system. It is built-in, so no `effect Inference { ... }` declaration is needed.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `Inference.complete` | `String -> Result<String, String>` | Send a prompt, return `Ok(completion)` or `Err(message)` |

<!-- vera:skip-parse category="FRAGMENT" reason="Inference effect declarations list" -->
```vera
effects(<Inference>)             -- LLM access
effects(<Inference, IO>)         -- LLM + console output
effects(<Http, Inference>)       -- fetch + LLM
```

Returns `Result<String, String>`: `Ok` with the completion text on success, `Err` with the error message on failure. Provider is selected from environment variables: `VERA_ANTHROPIC_API_KEY`, `VERA_OPENAI_API_KEY`, `VERA_MOONSHOT_API_KEY` (Kimi), `VERA_MISTRAL_API_KEY`, `VERA_XAI_API_KEY` (Grok), or `VERA_DEEPSEEK_API_KEY`. Auto-detection walks the provider registry in insertion order (`anthropic`, `openai`, `moonshot`, `mistral`, `xai`, `deepseek`) and takes the first whose key is set to a non-empty value (an empty string is skipped, as if unset), so when several are set the earliest in that order wins. Setting `VERA_INFERENCE_PROVIDER` (valid values: `anthropic`, `openai`, `moonshot`, `mistral`, `xai`, `deepseek`) skips detection entirely and forces that provider; `VERA_INFERENCE_MODEL` overrides its default model.  See [`ENVIRONMENT.md`](ENVIRONMENT.md) for the full env-var reference.

```vera
private fn classify(@String -> @Result<String, String>)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<Inference>)
{
  let @String = string_concat("Classify the sentiment as Positive, Negative, or Neutral: ", @String.0);
  Inference.complete(@String.0)
}
```

Compose with `match` to handle the `Result`:

<!-- vera:skip-check category="INCOMPLETE" code="E200" reason="calls classify, defined in the block above" -->
```vera
public fn safe_classify(@String -> @String)
  requires(string_length(@String.0) > 0)
  ensures(true)
  effects(<Inference>)
{
  let @Result<String, String> = classify(@String.0);
  match @Result<String, String>.0 {
    Ok(@String) -> @String.0,
    Err(@String) -> "unknown"
  }
}
```

Like `Http`, `Inference` is host-backed. The browser runtime returns a detailed `Err` explaining that API keys cannot be safely embedded in client-side JavaScript; use a server-side proxy with `Http` instead.

### Random effect

The `Random` effect provides non-deterministic number generation. Like `IO` and `Http`, it is built-in, so no `effect Random { ... }` declaration is needed. Functions that draw random values must declare `effects(<Random>)`, making the non-determinism visible in the type signature.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `Random.random_int` | `Int, Int -> Int` | Random integer in inclusive range `[low, high]`; requires `low <= high`, for any two `Int`s |
| `Random.random_float` | `Unit -> Float64` | Uniform random in `[0.0, 1.0)` |
| `Random.random_bool` | `Unit -> Bool` | Coin flip |
| `Random.random_bits` | `Unit -> Int` | 64 random bits: any `Int` |

```vera
private fn pick_card(@Unit -> @Int)
  requires(true)
  ensures(@Int.result >= 1 && @Int.result <= 52)
  effects(<Random>)
{
  Random.random_int(1, 52)
}
```

`Random.random_int(low, high)` owes `low <= high` at every call, as a call of any function owes its `requires`: `vera verify` proves it, refuses a call where it can be false (`E501`), or warns that it is checked at run time (`E532`). Where the bounds are parameters, add `requires(@Int.1 <= @Int.0)` or guard the call with `if`.

A host supplies random bits from its operating system's or browser's cryptographic source, and the module makes the values, by the same rule on every host. There is no seeding API (deterministic testing via `handle[Random]` is not supported).

Functions that mix randomness with other effects compose normally:

<!-- vera:skip-check category="INCOMPLETE" code="E200" reason="calls pick_card, defined in the block above" -->
```vera
public fn print_random_card(-> @Unit)
  requires(true)
  ensures(true)
  effects(<IO, Random>)
{
  IO.print(int_to_string(pick_card(())))
}
```

### DB effect

The `DB` effect executes SQL against a relational database. Like `IO` and `Http`, it is built-in, so no `effect DB { ... }` declaration is needed. Functions that read or write the database must declare `effects(<DB>)`.

| Operation | Signature | Description |
|-----------|-----------|-------------|
| `DB.execute` | `String, Array<Option<String>> -> Result<Int, String>` | Runs a write (`CREATE`/`INSERT`/`UPDATE`/`DELETE`); `Ok` carries the affected-row count |
| `DB.query` | `String, Array<Option<String>> -> Result<Array<Array<Option<String>>>, String>` | Runs a `SELECT`; `Ok` is a grid of rows, each cell an `Option<String>` (SQL `NULL` is `None`) |

The second argument is the positional parameter list bound to the `?` placeholders: `Some(v)` binds a value, `None` binds SQL `NULL`. Bind data as parameters rather than splicing it into the SQL text; a bound value can never be parsed as SQL, the standard defence against injection.

<!-- vera:run fn="insert_and_count" stdout="1" -->
```vera
public fn insert_and_count(-> @Int)
  requires(true)
  ensures(true)
  effects(<DB>)
{
  match DB.execute("CREATE TABLE users (name TEXT, nickname TEXT)", []) {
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

A query result is `Array<Array<Option<String>>>`: rows of cells, each cell `Some(text)` or `None` for SQL `NULL`. `NULL` and `""` stay distinct; read a `NOT NULL` column with `option_unwrap_or(cell, "")`. Both operations return `Result`, so a failed statement is the `Err(String)` arm, never a trap.

**Keep the SQL literal.** The query string must be a literal (or a `string_concat` / `let` chain of literals). A SQL string built from a runtime value (a call result, a parameter, or a `\(expr)` interpolation of one) is a **compile-time error** (`E207`): that is the injection vector. (An interpolation or concatenation whose parts are all literals stays literal, so it is accepted.) Pass every runtime value through a `?` placeholder and the params array: `DB.query("SELECT * FROM users WHERE id = ?", [Some(@String.0)])`, never `DB.query(string_concat("... id = ", @String.0), [])`. A `?`-placeholder/parameter count mismatch is `E208` when both are statically known.

The connection is chosen by `VERA_DB_URL` (default `sqlite::memory:`, or `sqlite:///path/to/file.db`). The effect is SQLite-only, single-connection, and un-mockable (`handle[DB]` is refused at check, `E340`). The browser runtime returns `Err` for every `DB` operation, and `vera compile --target wasi-p2` rejects `<DB>`.

### Effect handlers

Handlers eliminate an effect, converting effectful code to pure code. Only `State<T>` and `Exn<E>` handlers compile, and a handler for any other effect, built-in (`IO`, `Inference`) or user-declared, is refused at check (`E340`). A `State<T>` cell holds one word, so a `State<String>` or `State<Array<T>>` cell is refused too: wrap the value in a one-constructor `data` type (`private data Text { T(String) }`) and use `State<Text>`. A `State` clause ends in exactly one `resume(...)`, with any branch inside its argument (`resume(if c then { a } else { b })`).

```vera
private fn run_counter(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    put(42);
    get(())
  }
}
```

Handler syntax:
<!-- vera:skip-parse category="FRAGMENT" reason="Handler with-clause pseudocode, bare expression" -->
```vera
handle[EffectName<TypeArgs>](@StateType = initial_value) {
  operation(@ParamType) -> { handler_body },
  operation(@ParamType) -> { handler_body } with @StateType = new_value,
  ...
} in {
  handled_body
}
```

Use `resume(value)` in a handler clause to continue the handled computation with the given return value.

For `State<T>`, `put(x)` stores `x` as the new state **intrinsically**; the canonical clause `put(@T) -> { resume(()) }` needs no `with` (see `run_counter` above). A `with @T = expr` clause **overrides** that intrinsic store, letting a clause *transform* what gets written. Inside a `put` clause the state slot `@T.0` is the state **before** the store and `@T.1` is the argument being stored (operation parameters bind first, state last, and the most recent wins):

<!-- vera:skip-parse category="FRAGMENT" reason="Handler with-clause, bare put arm expression" -->
```vera
put(@Int) -> { resume(()) } with @Int = @Int.1 * 2   -- store double the argument
```

Because `@T.0` is the pre-store state, `with @T = @T.0` keeps the *old* state, which silently undoes the `put`. For an ordinary "store the argument" `put`, omit `with` entirely; reach for it only to transform the stored value. The `with` expression's type must match the handler's state type.

For the builtin `State` effect the state declaration **is** the `State<T>` cell: its declared type must structurally equal the effect's `T` after alias resolution (for refined types, predicate included), or the handle is a checker error (E336): declare `handle[State<Nat>](@Nat = ...)`, never `(@Int = ...)`. An alias that resolves to `T`, like `type Count = Nat` with `(@Count = ...)`, is fine, and scalar aliases work as the cell type: `handle[State<Count>]`. A refined cell must use a **named** refinement alias on both sides (`type Small = { @Nat | @Nat.0 < 10 }; handle[State<Small>](@Small = 0)`), never an inline refinement literal in the `State<T>` argument (not compilable) or a refinement on the declaration alone (E336: nothing would enforce it). A `State` handler always gives the first value: `handle[State<T>] { ... }` with no `(@T = ...)` is refused (`E343`).

### Qualified operation calls

When two effects have operations with the same name, qualify the call:

<!-- vera:skip-parse category="FRAGMENT" reason="Qualified effect calls (State.put, Logger.put)" -->
```vera
State.put(42);
Logger.put("message");
```

### State handler with a loop helper

The most common State pattern uses a `where` block to define a loop helper with `effects(<State<Int>>)`. The handler wraps the entire computation; the helper calls `get` and `put` directly.

<!-- vera:run fn="sum_with_state" args="5" stdout="15" -->
<!-- vera:run fn="sum_with_state" args="0" stdout="0" -->
```vera
-- Sum 1..n using State<Int>
private fn add_value(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.1 + @Int.0)
  effects(pure)
{
  @Int.1 + @Int.0
}

public fn sum_with_state(@Nat -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    sum_loop(@Nat.0, 1)
  }
}
where {
  fn sum_loop(@Nat, @Nat -> @Int)
    requires(@Nat.0 <= @Nat.1 + 1)
    ensures(true)
    decreases(@Nat.1 + 1 - @Nat.0)
    effects(<State<Int>>)
  {
    if @Nat.0 > @Nat.1 then {
      get(())
    } else {
      put(add_value(get(()), @Nat.0));
      sum_loop(@Nat.1, @Nat.0 + 1)
    }
  }
}
```

`vera run file.vera --fn sum_with_state -- 5` prints `15`, and `-- 0` prints `0`.

Key points:
- The outer function `sum_with_state` is **pure**: the handler discharges the State effect
- The `where` block helper `sum_loop` has `effects(<State<Int>>)` and uses `get`/`put` directly
- Functions inside `where` blocks do NOT take `public`/`private` visibility
- The `put` clause stores its argument as the new state intrinsically, so no `with` clause is needed for the common "store the value" case (a `with` clause is only for *transforming* the stored value; see the handler-syntax notes above)
- Pure helper functions (like `add_value`) can be called from the `where` block helper (`sum_loop`)
- The `decreases` clause on the loop helper ensures termination. The runtime guard evaluates a measure on every call, so a `@Nat` subtraction inside it needs the same bound a body would. Here the bound is `requires(@Nat.0 <= @Nat.1 + 1)`: it holds on the last call too, where the counter has passed the limit, and the measure adds before it subtracts. `decreases(@Nat.1 - @Nat.0 + 1)` computes `n - (n + 1)` on that last call and traps. A count-down loop, `decreases(@Nat.0)`, has no subtraction to bound

## Where Blocks (Mutual Recursion)

```vera
private fn is_even(@Nat -> @Bool)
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

## Generic Functions

```vera
private forall<T> fn identity(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}
```

## Abilities (Type Constraints)

Abilities constrain type variables in generic functions. An ability declares operations that a type must support. `Eq` is one of the four built-in abilities, so the block below only shows its interface: a program never declares it, and declaring a built-in ability is an error (E185).

<!-- vera:skip-check category="ILLUSTRATIVE" code="E185" reason="the built-in Eq ability's interface, shown as a declaration; a program declaring it is refused" -->
```vera
ability Eq<T> {
  op eq(T, T -> Bool);
}
```

Use `where` in the `forall` clause to constrain type parameters:

```vera
private forall<T where Eq<T>> fn are_equal(@T, @T -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  eq(@T.1, @T.0)
}
```

Four built-in abilities are available, with no declarations needed. Each holds for these types, for a refinement or an alias of one, and for no other:

<!-- render_lists:begin ability-types -->
- `Eq`: `Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte` and `Unit`; a data type each of whose fields has a type that satisfies `Eq`.
- `Ord`: `Int`, `Nat`, `Float64`, `String` and `Byte`.
- `Hash`: `Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte` and `Unit`; `Array` or `Tuple` of types that satisfy `Hash`; a data type each of whose fields has a type that satisfies `Hash`.
- `Show`: `Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte`, `Unit` and `Decimal`; `Array` or `Tuple` of types that satisfy `Show`; a data type each of whose fields has a type that satisfies `Show`.
<!-- render_lists:end ability-types -->

- **`Eq<T>`**: `eq(x, y)` returns `@Bool`. A data type is compared field by field, `Option`, `Result`, recursive and generic ones included; an `Array`, a `Tuple`, a `Map`, a `Set`, a `Decimal` and a function are not comparable, and `==` or `eq` on one is rejected at check with E243.
- **`Ord<T>`**: `compare(x, y)` returns `@Ordering` (`Less`, `Equal`, `Greater`), a total order, for the types `<`, `>`, `<=` and `>=` take. On `Float64` every NaN is one value after every number: `compare(nan(), 1.0)` is `Greater`, `compare(1.0, nan())` is `Less` and `compare(nan(), nan())` is `Equal`, where `<`, `>` and `==` are all `false` with a NaN operand, so sort floats with `compare`. `-0.0` and `0.0` are `Equal`. `compare` on any other type, `Bool` and every ADT included, is rejected with E242 (E143 on a direct `<`).
- **`Hash<T>`**: `hash(x)` returns `@Int`; values `==` holds equal hash alike, so `hash(-0.0) == hash(0.0)`, and every NaN has one hash. `hash` on a type that does not satisfy it (`Decimal`, `Json`, a `Map`, a function) is rejected with E244.
- **`Show<T>`**: `show(x)` returns `@String`, and renders a composite as `Ctor(f0, f1, …)` / `(a, b)` / `Some(x)` / `Ok(x)` / `[e0, e1, …]`. `show` on a type that does not satisfy it is rejected with E244.

A generic function's `where` clause is checked at each call that chooses its type, and so is each of these operations in a generic with no such clause: a type that does not satisfy the ability is rejected at that call with E613.

The `Ordering` type is a built-in ADT with three constructors: `Less`, `Equal`, `Greater`. Use it with pattern matching:

<!-- vera:run fn="signum" args="3 3" stdout="0" -->
```vera
public fn signum(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match compare(@Int.1, @Int.0) {
    Less -> 0 - 1,
    Equal -> 0,
    Greater -> 1
  }
}
```

Key rules:
- Abilities are first-order only: `Eq<T>`, not `Mappable<F>` where `F` is a type constructor
- Constraint syntax: `forall<T where Eq<T>>`; constraints go inside the angle brackets
- Multiple constraints: `forall<T where Eq<T>, Ord<T>>`
- Ability declarations mirror effect declarations (both use `op`)
- User-defined abilities are declared with the same syntax, but nothing implements one for a type, so a call to one of their operations and a `where` constraint naming one are refused at check (`E340`); use the four built-in abilities, or pass an explicit function value. An ability's operation is called bare: `Eq.eq(1, 1)` is refused (`E340`), `eq(1, 1)` is the call
- ADT auto-derivation: `Eq` is derived **structurally**: a simple enum, or an ADT every field of which is itself `Eq` (an `Eq` primitive including `String` (compared by content), or a nested `Eq` ADT, recursively). A field with no `Eq` semantics (`Array`, `Map`, a host handle) makes the ADT non-derivable.
- An unsatisfied constraint is error E613, at the call that instantiates the generic at the type that does not satisfy it

## Modules

<!-- vera:run fn="exported" args="3" stdout="3" -->
```vera
module vera.math;

import vera.collections;
import vera.collections(List, Maybe);

public fn exported(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
```

Every top-level `fn` and `data` must have explicit `public` or `private` visibility. Use `public` for functions that other modules should be able to import.

Import paths resolve to files on disk: `import vera.math;` looks for `vera/math.vera` relative to the importing file's directory (or the project root). Imported files are parsed and cached automatically. Circular imports are detected and reported as errors.

Imported functions can be called by name (bare calls): `import vera.math(magnitude); magnitude(-5)` resolves `magnitude` from the imported module. Selective imports restrict available names; wildcard imports (`import m;`) make all declarations available. Local definitions shadow imported names. Imported ADT constructors are also available: `import col(List); Cons(1, Nil)`.

Each name in an import list must be a `public` function or data type of the module. `vera check` refuses a private one (E150) and any other name (E192) at the import: a misspelt name, a constructor (import its data type, which brings the constructors), a type alias, an effect, or an ability (declare your own copy). A use of the refused name adds no second error.

Imported function contracts are verified at call sites by the SMT solver. Preconditions of imported functions are checked at each call site; postconditions are assumed. This means `magnitude(x)` with `ensures(@Int.result >= 0)` lets the caller rely on the result being non-negative.

Cross-module compilation uses a flattening strategy: imported function bodies are compiled into the same WASM module as the importing program. The result is a single self-contained `.wasm` binary. Imported functions are internal (not exported); only the importing program's `public` functions are WASM exports, except one whose row names `State<T>` (`E914`).

If two of a namespace's imports supply the same bare name, `vera check` refuses it (E155 for a function, E156 for a data type, E157 for a constructor), reported at the second supplying import, in whichever file holds the clash. Resolve it either by narrowing one import (`import m(other_name);`) so a single supplier remains, or by declaring the name locally and reaching the imports with the module-qualified form (`m::name(...)`): the local declaration takes every bare use, and each qualified call reaches its own module. Every module declaration is compiled under its own internal name, so two modules' same-named functions, data types and constructors never collide in the compiled program. Two modules' same-named data types are two types: a value of one passed where the other is expected (`bone(aone(6))`, with `liba`'s `aone(@Int -> @Shape)` and `libb`'s `bone(@Shape -> @Int)`) is refused at check as an ordinary type mismatch (E202 for an argument, E314 for a pattern), whose message names both owners (`liba.Shape`, `libb.Shape`). Declare the type once, in one module, and import it in the other, and the value crosses.

A module can no more declare a prelude type than the entry file can: the prelude's names are reserved in every file (E158 for a `data` declaration, a `type` alias or a type parameter named `Option`, `Result`, `Ordering`, `UrlParts`, `Json`, `HtmlNode`, `MdBlock`, `MdInline`, `Request` or `Response`; E151 for a function or `where` helper named after a prelude function), so a module's type never shares a name with the prelude's. Rename the declaration (`data Maybe<T> { Nothing, Just(T) }`).

Type aliases and effect declarations are module-local and cannot be imported. If another module needs the same alias or effect, it must declare its own copy.

Module-qualified calls use `::` between the module path and the function name: `vera.math::magnitude(42)`. The dot-separated path identifies the module and `::` separates it from the function name. This syntax can be used anywhere a function call is valid, and it is not affected by local shadowing. A path that names an imported module resolves against that module's public declarations. Inside a module, its own path names the module itself: in `module ma;`, `ma::two(3)` calls the file's own top-level `two`, a private one too, and a `where` helper named `two` does not shadow it. Qualification names a call site, not an import list, so writing a clashing call as `m::name(42)` does not by itself lift E155; the ambiguity is in the namespace. It is how you reach both suppliers once a local declaration or a narrowed import has settled which one owns the bare name.

There is no import aliasing (`import m(abs as math_abs)`) and no wildcard exclusion (`import m hiding(x)`). These are intentional design decisions, not limitations. When a name clashes across two imports, narrow one import or declare the name locally and qualify the rest. Two identical declarations in two modules are still two declarations, so if both imports supply the bare name `vera check` refuses it as ambiguous (E156/E157), and where a value of one module's type must reach the other's, declare the type once and import it. This preserves the one-canonical-form principle: every declaration has exactly one name.

There are no raw strings (`r"..."`) or multi-line string literals. Use escape sequences for special characters; this is by design, because alternative string syntaxes would create two representations for the same value.

The full set of escape sequences Vera's lexer accepts:

| Escape | Produces | Notes |
|---|---|---|
| `\n` | LF (0x0A) | |
| `\t` | TAB (0x09) | |
| `\r` | CR (0x0D) | |
| `\0` | NUL (0x00) | |
| `\\` | backslash | |
| `\"` | double-quote | |
| `\u{XXXX}` | Unicode code point | 1–6 hex digits, up to U+10FFFF |

`\v` / `\f` / `\x..` / `\a` / `\b` are **not** recognised; Vera's rule is "one canonical form per value". For ASCII control bytes outside the simple-escape set (e.g. ESC 0x1B, VT 0x0B, FF 0x0C), either use the unicode escape (`"\u{1B}"`, `"\u{0B}"`, `"\u{0C}"`) or call `string_from_char_code(N)` at runtime:

<!-- vera:skip-parse category="FRAGMENT" reason="ANSI cursor-home via string_from_char_code (#513)" -->
```vera
-- ANSI cursor-home sequence (ESC [ H):
let @String = string_concat(string_from_char_code(27), "[H");
-- or equivalently using the unicode escape:
let @String = "\u{1B}[H";
```

Raw UTF-8 bytes in string literals are supported: the lexer reads the source as UTF-8 and stores the bytes unchanged. `"██ hello ██"` compiles and prints each block character as its three UTF-8 bytes. `string_length` and every position count bytes; the classifiers and the case functions read characters, and `string_graphemes` gives the grapheme clusters.

See: spec Chapter 8 for the full module system specification.

## Comments

```vera
-- line comment

{- block comment -}

{- block comments {- can nest -} -}
```

## Operators (by precedence, loosest to tightest)

| Precedence | Operators | Associativity |
|------------|-----------|---------------|
| 1 | `\|>` (pipe) | left |
| 2 | `==>` (implies) | right |
| 3 | `\|\|` | left |
| 4 | `&&` | left |
| 5 | `==` `!=` | none |
| 6 | `<` `>` `<=` `>=` | none |
| 7 | `+` `-` | left |
| 8 | `*` `/` `%` | left |
| 9 | `!` `-` (unary) | prefix |
| 10 | `[]` (index) `()` (call) | postfix |

`&&`, `||` and `==>` evaluate their right operand only where the left one does not decide the result, so the left operand guards the right one: `@Int.0 != 0 && 10 / @Int.0 > 0` is `false` on `0` without dividing, and `vera verify` proves the division safe under `@Int.0 != 0`.  The same holds for an index (`@Nat.0 < array_length(@Array<Int>.0) && @Array<Int>.0[@Nat.0] > 0`), a call whose `requires` the left operand establishes, and an effect, which runs only where the right operand is evaluated.

## Best Practices

### Keep functions small

Vera's De Bruijn slot references (`@T.n`) are clear when functions have 2–3 parameters of different types. They become harder to track with 4+ parameters of the same type or long let-chains where indices shift with each binding.

**Guidelines:**
- Keep functions under ~5 parameters total
- When multiple parameters share a type, prefer breaking into smaller helper functions or where-functions
- Break long let-chains (4+ bindings of the same type) into where-functions, which create fresh scopes with reset slot indices
- Commutative operations (`+`, `*`) mask index errors; be especially careful with non-commutative operations (`-`, `/`, `<`, `>`) and recursive calls

### Use typed holes to build incrementally

When writing a new function, start with `?` placeholders and check the skeleton first. The `W001` warning tells you the expected type and lists every available binding, the cheapest way to confirm the return type is correct before writing the body:

<!-- vera:no-run category="typed-hole" reason="it holds a typed hole, which vera run refuses (E614)" -->
```vera
public fn gcd(@Int, @Int -> @Int)
  requires(@Int.1 > 0 && @Int.0 > 0)
  ensures(@Int.result > 0)
  effects(pure)
{
  ?   -- W001: expected Int. Available bindings: @Int.0: Int; @Int.1: Int
}
```

Read the hint, then fill in the expression. This is especially useful when De Bruijn indices are not obvious: the hint always shows the correct `@T.n` form for every binding in scope.

### Use where-functions for complex logic

Where-functions are private helpers scoped to their parent function. They reset the slot index namespace, making code easier to reason about:

<!-- vera:run fn="process" args="3 3 hello" stdout="30" -->
```vera
public fn process(@Int, @Int, @String -> @Int)
  requires(@Int.1 > 0)
  ensures(true)
  effects(pure)
{
  compute(@Int.1, @Int.0, string_length(@String.0))
}
where {
  fn compute(@Int, @Int, @Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    (@Int.2 + @Int.1) * @Int.0
  }
}
```

## Common Mistakes

### Missing contract block

WRONG:
<!-- vera:skip-parse category="WRONG" code="E001" reason="missing contract block" -->
```vera
private fn add(@Int, @Int -> @Int) {
  @Int.0 + @Int.1
}
```

CORRECT:
```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.1)
  effects(pure)
{
  @Int.0 + @Int.1
}
```

### Missing effects clause

WRONG:
<!-- vera:skip-parse category="WRONG" code="E001" reason="missing effects clause (with contracts)" -->
```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
{
  @Int.0 + @Int.1
}
```

CORRECT: add `effects(pure)` (or the appropriate effect row):
```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + @Int.1
}
```

### Wrong slot index

WRONG: both `@Int.0` refer to the same binding (the second parameter):
```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + @Int.0
}
```

CORRECT: `@Int.1` is the first parameter, `@Int.0` is the second:
```vera
private fn add(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + @Int.1
}
```

### Missing index on slot reference

WRONG:
<!-- vera:skip-parse category="FRAGMENT" reason="Wrong: bare @Int + @Int without indices" -->
```vera
@Int + @Int
```

CORRECT:
<!-- vera:skip-parse category="FRAGMENT" reason="Correct: indexed slot arithmetic" -->
```vera
@Int.0 + @Int.1
```

### Missing decreases on recursive function

WRONG:
<!-- vera:skip-check category="WRONG" code="E137" reason="a recursive function with neither decreases nor Diverge is E137" -->
```vera
private fn factorial(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Nat.0 == 0 then {
    1
  } else {
    @Nat.0 * factorial(@Nat.0 - 1)
  }
}
```

CORRECT:
```vera
private fn factorial(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    1
  } else {
    @Nat.0 * factorial(@Nat.0 - 1)
  }
}
```

### Undeclared effects

WRONG: `IO.print` performs IO but function declares `pure`:
<!-- vera:skip-check category="WRONG" code="E122" reason="IO.print in a pure function is E122" -->
```vera
private fn greet(@String -> @Unit)
  requires(true)
  ensures(true)
  effects(pure)
{
  IO.print(@String.0);
  ()
}
```

CORRECT:
```vera
private fn greet(@String -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(@String.0);
  ()
}
```

### Using `@T.result` outside ensures

WRONG:
<!-- vera:skip-check category="WRONG" code="E131" reason="@Int.result in requires is E131" -->
```vera
private fn f(@Int -> @Int)
  requires(@Int.result > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}
```

CORRECT: `@T.result` is only valid in `ensures`, and the input bound that makes it hold goes in `requires`:
```vera
private fn f(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(@Int.result > 0)
  effects(pure)
{
  @Int.0
}
```

### Non-exhaustive match

WRONG:
<!-- vera:skip-parse category="FRAGMENT" reason="Wrong: non-exhaustive match (missing arm)" -->
```vera
match @Option<Int>.0 {
  Some(@Int) -> @Int.0
}
```

CORRECT:
<!-- vera:skip-parse category="FRAGMENT" reason="Correct: match with Option arms (bare)" -->
```vera
match @Option<Int>.0 {
  Some(@Int) -> @Int.0,
  None -> 0
}
```

### Missing braces on if/else branches

WRONG:
<!-- vera:skip-parse category="FRAGMENT" reason="Wrong: missing braces on if/else branches" -->
```vera
if @Bool.0 then 1 else 0
```

CORRECT:
<!-- vera:skip-parse category="FRAGMENT" reason="Correct: if/else with braces (common mistakes)" -->
```vera
if @Bool.0 then {
  1
} else {
  0
}
```

### Trying to use import aliasing

WRONG: Vera does not support renaming imports:
<!-- vera:skip-parse category="WRONG" code="E005" reason="import aliasing not supported" -->
```vera
import vera.math(magnitude as math_magnitude);
```

CORRECT: use selective import and qualified calls for readability:
<!-- vera:skip-parse category="FRAGMENT" reason="Correct: import syntax example" -->
```vera
import vera.math(magnitude);
vera.math::magnitude(-5)
```

If two of a namespace's imports supply the same bare name, `vera check` refuses it (E155 function / E156 data type / E157 constructor). Narrow one import or declare the name locally; both remedies work for a data type or a constructor name as for a function name.

### Trying to use wildcard exclusion

WRONG: Vera does not support `hiding` syntax:
<!-- vera:skip-parse category="WRONG" code="E005" reason="import hiding not supported" -->
```vera
import vera.math hiding(larger);
```

CORRECT: use selective import to list the names you need:
```vera
import vera.math(magnitude, larger);
```

### Trying to use raw or multi-line strings

WRONG: Vera does not support raw strings or multi-line literals:
<!-- vera:template name="expression" sample="\"a\""
private fn example(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:skip-parse category="WRONG" code="E005" reason="raw strings and multi-line strings are not supported" -->
<!-- vera:in template="expression" -->
```vera
r"path\to\file"
"""multi-line
string"""
```

CORRECT: use escape sequences:
<!-- vera:skip-parse category="FRAGMENT" reason="Correct escape sequence examples, bare strings" -->
```vera
"path\\to\\file"
"line one\nline two"
```

### A no-break space between tokens

Only the space, the tab and the newline separate tokens. Code copied from a rendered page or a chat window often carries a no-break space (U+00A0), which looks like a space and is refused with `E006`, which names it: replace it with a space.

### A `Map` or `Set` type written without its type arguments

WRONG: the binding's type names no key, value or element type (`E170`):
<!-- vera:skip-parse category="FRAGMENT" reason="Wrong: Map and Set written without their type arguments" -->
```vera
let @Map = map_new();
let @Set = set_new();
```

CORRECT: write the type in full. The constructors themselves need no annotation:
<!-- vera:skip-parse category="FRAGMENT" reason="Correct: Map and Set written with their type arguments" -->
```vera
let @Map<String, Int> = map_new();
map_insert(map_new(), "key", 42)
let @Set<Int> = set_new();
set_add(set_new(), 1)
```

### Declaring a data type with a built-in type's name

WRONG: `Array`, `Map`, `Set`, `Future`, `Tuple` and every data type of the standard library (`Option`, `Json`, `Decimal`) are reserved names:
<!-- vera:skip-check category="WRONG" code="E158" reason="a data declaration named Decimal is E158" -->
```vera
private data Decimal {
  Cents(Int)
}
```

CORRECT: give the type a name of its own:
```vera
private data Money {
  Cents(Int)
}
```

## Complete Program Examples

### Pure function with postconditions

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

The `requires` excludes `-9223372036854775808`, whose magnitude `2^63` no `@Nat` holds, so every obligation proves.

### Recursive function with termination proof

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
    @Nat.0 * factorial(@Nat.0 - 1)
  }
}
```

### Stateful effects with old/new

<!-- vera:run fn="main" stdout="42" -->
```vera
private fn increment(@Unit -> @Unit)
  requires(true)
  ensures(new(State<Int>) == old(State<Int>) + 1)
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

### ADT with pattern matching

<!-- vera:no-run category="non-scalar-entry" reason="its exported functions take List parameters" -->
```vera
private data List<T> {
  Nil,
  Cons(T, List<T>)
}

public fn length(@List<Int> -> @Nat)
  requires(true)
  ensures(@Nat.result >= 0)
  decreases(@List<Int>.0)
  effects(pure)
{
  match @List<Int>.0 {
    Nil -> 0,
    Cons(@Int, @List<Int>) -> 1 + length(@List<Int>.0)
  }
}
```

### Iteration with IO

FizzBuzz with a recursive loop and IO effects. `fizzbuzz` is pure; `loop` and `main` have `effects(<IO>)`. Run with `vera run examples/fizzbuzz.vera`.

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

## Conformance Suite

The `tests/conformance/` directory contains small programs (most self-contained, with the Chapter 8 module-system programs and a few cross-module Chapter 7 and 9 programs importing companion `_lib.vera` / `_mid.vera` modules) that validate the language against the spec, named by spec chapter and feature; some features (slot references, match, contracts) span several programs. These are the best minimal working examples of Vera syntax and semantics.

Each program is organised by spec chapter (`ch01_int_literals.vera`, `ch04_match_basic.vera`, `ch07_state_handler.vera`, etc.) and the `manifest.json` file maps features to programs. When you need to see how a specific construct works, check the conformance program before reading the spec.

Key conformance programs by feature:

| Feature | Program |
|---------|---------|
| Slot references (`@T.n`) | `ch03_slot_basic.vera`, `ch03_slot_indexing.vera` |
| Typed holes (`?`) | `ch03_typed_holes.vera` |
| Match expressions | `ch04_match_basic.vera`, `ch04_match_nested.vera` |
| Contracts (requires/ensures) | `ch06_requires.vera`, `ch06_ensures.vera` |
| Effect handlers | `ch07_state_handler.vera`, `ch07_exn_handler.vera` |
| Closures | `ch05_closures.vera` |
| Generics | `ch02_generics.vera` |
| Recursive ADTs | `ch02_adt_recursive.vera` |

## Known Limitations

These are known limitations in the reference implementation. Most are tracked as open issues; those without an issue link are noted as such.

<!-- render_lists:begin limitations -->
| Limitation | Details | Issue |
|-----------|---------|-------|
| Effect row variable unification | A function's own row may not name a type variable (`effects(<E>)` is `E340`), and one in a parameter's function type is not unified with concrete effect rows at call sites. Functions that abstract over effects require explicit row declarations. | [#294](https://github.com/aallan/vera/issues/294) |
| `Inference.complete` has no `max_tokens` or temperature controls; `Inference` effect has no user-defined handlers | The host sends a `max_tokens` of 1024 to Anthropic and nothing else; OpenAI-style requests take the provider's defaults, and `temperature`, top-p and a system prompt cannot be set from Vera. `Inference` is always host-backed (dispatches to a real API). User-defined handlers for mocking, local models, or replay are not supported, and a user-declared effect is a declaration only: no row may name it and no handler handles it (`E340`). | [#370](https://github.com/aallan/vera/issues/370) |
| `DB` effect has no user-defined handlers | `DB` is always host-backed; `handle[DB]` for mocking or replay is not supported (shared with the other host effects). Test against `sqlite::memory:` for a hermetic real database. | [#370](https://github.com/aallan/vera/issues/370) |
| `DB` effect is SQLite-only with positional string rows | `DB` supports SQLite only, a single connection per run, and stringly-typed positional rows (`Array<Array<Option<String>>>`). Named columns, typed cells, other backends, and transactions are not supported. | [#1143](https://github.com/aallan/vera/issues/1143) |
| Nested handlers over the same cell type, with an operation in a clause body | A bare `get`/`put` in a clause body is the enclosing context's operation (spec §7.5.2), but `get` and `put` address only the innermost cell of a family, so when the enclosing handler (or the function's declared row) is the *same* `State<T>`, the outer cell cannot be reached. That shape is refused at check time (`E339`), where the operation is written, rather than silently writing the wrong cell; a cell named by a type parameter counts as any family it can become at an instantiation, so a generic `State<T>` inside a `State<Int>` is refused whatever `T` is instantiated at. Nest handlers over *different* cell types, or refine the inner cell with `with @T = expr`, which is the clause's own state override. Handler nesting is also capped at 8 levels of outward clause re-entry (the expansion is exponential in the nesting depth); past it the operation is refused at check time (`E339`). | [#1233](https://github.com/aallan/vera/issues/1233) |
| Browser target: `IO.sleep` freezes the tab; Browser target: ANSI escapes render as literal text | `IO.sleep` busy-waits the browser's main thread, so animations and paced simulations do not run meaningfully under `--target browser`. Write browser-target programs as a pure simulation core with a JS driver, or stick to terminal output. ANSI escape sequences (cursor control, screen clear) appear as literal control characters in the DOM rather than being interpreted. Terminal-style rendering needs an ANSI-subset interpreter in `runtime.mjs`; no language change is required. | [#603](https://github.com/aallan/vera/issues/603) |
| `vera run` does not render a compound result | For a function that returns an `Array`, a `Tuple`, an `Option` or another data type, `vera run --fn` prints the address of the value in memory (a number such as `81937`), not the value, and for a `Bool` it prints `1` or `0`; `--json` reports the same in `value`. Return `show(value)` from a wrapper, or `IO.print(show(value))`, to see the value. | [#1876](https://github.com/aallan/vera/issues/1876) |
<!-- render_lists:end limitations -->

## Known Bugs and Workarounds

`requires` and `ensures` clauses are also compiled as runtime checks, so where one of these bugs lets `vera verify` prove a false contract, the run traps with `contract_violation` rather than returning a wrong value; a contract code generation cannot express, such as an `ensures` on a function that returns a `String` or an `Array`, is not compiled into one, and `vera verify` discloses it (`E543`) where it is not proved. The full list of open bugs is in [KNOWN_ISSUES.md](KNOWN_ISSUES.md).

| Bug | Workaround | Issue |
|-----|-----------|-------|
| Code generation reads a type off the written type expression in seventeen functions (a signature's and a closure's WASM types, a refinement guard's carrier, a data layout, a clone's key), where the checker, the verifier and every other reader read the typed program; they close in v0.2.9. | None needed for a known shape: the `array_find` row below is the line with a known effect. | [#1525](https://github.com/aallan/vera/issues/1525) |
| `array_find` over an array of `Bool`, `Byte`, `String` or a record returns a `Some` holding the wrong value; over `Int`, `Nat` and `Float64` it is right. | Use `array_filter` with the same predicate and take element 0 when its `array_length` is positive. | [#1525](https://github.com/aallan/vera/issues/1525) |
| `eq` or `compare` written inside an effect operation's argument, a string interpolation, an array literal, an index, an `assert` or a `handle` body passes `vera check`, and its function is dropped at compile (`E907` at `vera run`). | Bind the result first, `let @Bool = eq(@Int.0, @Int.1);`, and use `@Bool.0`. | [#1525](https://github.com/aallan/vera/issues/1525) |
| A refinement written over an alias (`type Count = Int; type PosCount = { @Count \| @Count.0 > 0 }`), over an alias of an alias, or over a parameterised alias application, stored as an array element, a tuple component, a `map_insert` value or a generic constructor field, passes `vera check` and stops `vera verify`, `vera compile` and `vera run` with an internal error (`E699`); the same refinement at a `let`, a parameter or a return is checked. | Write the refinement over the primitive itself (`{ @Int \| @Int.0 > 0 }`), which is checked at every store. | [#1892](https://github.com/aallan/vera/issues/1892) |
| A postcondition can be refuted at an input where the body's `Int` arithmetic overflows: `ensures(@Int.result <= 9223372036854775807)` over `@Int.0 + 10` is refused (`E500`) at an input where the run traps with `Integer overflow`, and a rightly refused postcondition can print such an input as its counterexample. | Add a `requires` that keeps the arithmetic in range, `requires(@Int.0 <= 9223372036854775797)`: the postcondition and the overflow are both proved. | [#1961](https://github.com/aallan/vera/issues/1961) |
| The verifier can refuse a valid program because a fact established earlier is not read at the check: an `assert` in a nested block or a call inside a `handle`, before a later call (`E501`); a call written as a statement in an `Exn` handler's body, before a division (`E526`); a `match` whose arms all ensure the fact, before a `let` at a refined type (`E505`); a call in the body of a `State` handler, before the operation whose clause holds a division or a call (`E526`, `E501`). | Write an `assert` of the fact directly before the refused check, `assert(@Int.0 >= 0);`: it is checked at run time, and the program verifies. For the `State` clause, make the call before the `handle` or in the clause. | [#2083](https://github.com/aallan/vera/issues/2083) |
| A refined type whose predicate calls a function the program declares (`type Pos = { @Int \| pos(@Int.0) };`), where a parameter of that type is passed to such a function, stops `vera verify` with an internal error (`E699`) that names no line; `vera check` passes and the program runs. | Write the condition in the type in place of the call, `{ @Int \| @Int.0 > 0 }`. | [#2101](https://github.com/aallan/vera/issues/2101) |
| `md_render` writes nothing for an `MdList` with no items, an `MdTable` with no rows, or an `MdParagraph` with no inlines.  It writes a heading at level 0 or 7 as text that reads back as a paragraph. | Test the array first and leave the block out where it is empty: `if array_length(@Array<Array<MdBlock>>.0) > 0 then { [MdList(false, @Array<Array<MdBlock>>.0)] } else { [] }`, joined to the other blocks with `array_concat`. | [#2102](https://github.com/aallan/vera/issues/2102) |
| A document can read back from `md_parse(md_render(...))` as another one: an `MdText` that holds markup (`# a`, `1. a`, `*a*`) becomes that markup, and two lists of one kind side by side become one list. | Put text the program did not write in an `MdCode`, where it holds no line feed and is not empty, and put an `MdParagraph` between two lists of one kind. | [#2103](https://github.com/aallan/vera/issues/2103) |
| The `Fix` of `E330` and `E338` offers an effect declaration of your own, and the `Fix` of `E180` an ability of your own; a row, a handler or a constraint that names one is then refused (`E340`). | Use the built-in effects and the abilities `Eq`, `Ord`, `Hash` and `Show`, and write a plain function in place of an operation of your own. | [#2141](https://github.com/aallan/vera/issues/2141) |
| The `Fix` of `E122` prints `effects(<State>)` or `effects(<Exn>)`, which is refused (`E340`); the `Fix` of `E181` prints a `forall` clause without the type variables the function already declares. | Write the type argument, `effects(<State<Int>>)`, and keep every variable, `forall<T, U where Eq<U>>`. | [#2142](https://github.com/aallan/vera/issues/2142) |
| Two calls of one pure built-in are not known to be equal where it is a generic the library does not write in Vera (`map_contains`, `array_reverse`), `show` or `hash`, or where its result holds a `Byte`, a `Decimal`, a `Json`, an `HtmlNode` or an `MdBlock`: `show(@Int.0) == show(@Int.0)` is left to a run-time check (`E522`), and so is a `requires` that calls one, such as `requires(map_contains(@Map<String, Int>.0, "a"))` (`E521`). | In a body, bind the result once, `let @String = show(@Int.0);`, and read `@String.0` each time. Bind the value compared: a slot that holds a `Byte`, a `Decimal`, a `Json`, an `HtmlNode` or an `MdBlock` bound this way is not known to give equal results. A `requires` has no workaround: it is checked at run time. | [#2137](https://github.com/aallan/vera/issues/2137) |

When a Vera program type-checks cleanly, compiles without errors, and then produces a runtime trap you cannot explain, read its diagnostic. Each trap has a `kind` label naming its cause (`contract_violation`, `overflow`, `nat_guard`, `nat_underflow`, `assertion_failed`, `index_out_of_bounds`, `string_index_out_of_bounds`, `float_conversion`, `heap_exhausted`, `uncaught_exception` (an `Exn<T>` no `handle[Exn<T>]` caught before it left the entry point), `divide_by_zero`, `out_of_bounds`, `stack_exhausted`, `host_error`, or `unreachable` for the runtime's own internal stops (a WASI host I/O failure, a runtime tripwire), and `unknown`), a message describing the failure, which names the failing site wherever the check has one (the assertion's text, the index and its bound, the subtraction and the `requires` that discharges it), a per-kind `Fix:` paragraph naming the canonical remediation (omitted for `contract_violation` and `host_error`, whose descriptions already carry the specific instruction, and for `unknown`, where there is nothing general to suggest), and, under the default `vera run` host, a source backtrace pointing at the offending Vera function and line rather than a bare `wasm trap: <reason>` (a `--target wasi-p2` trap keeps its kind, message and `Fix:`, but its `frames` list is empty, because frames do not cross the component boundary, spec §13.6).  Tail-recursive iteration runs in constant WASM stack space for both non-allocating and allocating tail calls; for the latter, code generation restores the shadow-stack pointer before each `return_call`, so the shadow stack stays bounded across iterations.

## Specification Reference

The full language specification is in the [`spec/`](https://github.com/aallan/vera/tree/main/spec) directory of the repository:

| Chapter | Spec | Topic |
|---------|------|-------|
| 0 | [Introduction](https://github.com/aallan/vera/blob/main/spec/00-introduction.md) | Design goals, diagnostics philosophy |
| 1 | [Lexical Structure](https://github.com/aallan/vera/blob/main/spec/01-lexical-structure.md) | Tokens, operators, formatting |
| 2 | [Types](https://github.com/aallan/vera/blob/main/spec/02-types.md) | Type system, refinement types |
| 3 | [Slot References](https://github.com/aallan/vera/blob/main/spec/03-slot-references.md) | The `@T.n` reference system |
| 4 | [Expressions](https://github.com/aallan/vera/blob/main/spec/04-expressions.md) | Expressions and statements |
| 5 | [Functions](https://github.com/aallan/vera/blob/main/spec/05-functions.md) | Functions and contracts |
| 6 | [Contracts](https://github.com/aallan/vera/blob/main/spec/06-contracts.md) | Verification system |
| 7 | [Effects](https://github.com/aallan/vera/blob/main/spec/07-effects.md) | Algebraic effect system |
| 8 | [Modules](https://github.com/aallan/vera/blob/main/spec/08-modules.md) | Module system, imports, visibility, qualified calls |
| 9 | [Standard Library](https://github.com/aallan/vera/blob/main/spec/09-standard-library.md) | Built-in types, effects, functions |
| 10 | [Grammar](https://github.com/aallan/vera/blob/main/spec/10-grammar.md) | Formal EBNF grammar |
| 11 | [Compilation](https://github.com/aallan/vera/blob/main/spec/11-compilation.md) | Compilation model and WASM target |
| 12 | [Runtime](https://github.com/aallan/vera/blob/main/spec/12-runtime.md) | Runtime execution, host bindings, memory model |
| 13 | [WASI Preview 2 Target](https://github.com/aallan/vera/blob/main/spec/13-wasi.md) | The wasi-p2 component target and server world |
