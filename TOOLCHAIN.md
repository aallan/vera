# TOOLCHAIN.md: driving the Vera toolchain

How to use the `vera` command line to write, check, verify, test, run, and debug
Vera programs, and how to ask the compiler about itself.

This is a **cookbook**: recipes and workflows organised by what you are trying to
do, not an exhaustive flag reference. For the bare command list see the
[README](README.md#the-workflow) or `vera` with no arguments. For the editor and agent surface (the language server and its proof-delta methods), see
[LSP_SERVER.md](LSP_SERVER.md). For the language itself, see [SKILL.md](SKILL.md)
and [spec/](spec/).

---

## The shape of the toolchain

The commands follow the compiler pipeline, each stopping at a stage. `parse`, `fmt` and `ast` stop at parsing; `check` at type checking; `verify` at verification, after which it compiles the program to check its runtime-check claims; `compile` at code generation; `run`, `serve` and `test` execute. `compile`, `run` and `serve` type-check but do not run the verifier, and `test` runs it to choose which functions to trial:

![The CLI mirrors the pipeline: parse, fmt and ast stop at parsing; check at type checking; verify at verification, after which it compiles to check its runtime-check claims; compile at code generation; run, serve and test at execution. vera compile, run and serve skip verification.](assets/diagrams/toolchain.svg)

<details>
<summary>Text version</summary>

```text
source ──▶ parse ──▶ check ──▶ verify ──▶ compile ──▶ run
            parse     check     verify     compile     run
            fmt                                        serve
            ast                                        test

vera compile, run and serve skip verify; vera verify and vera test
also compile. vera lsp keeps check and verify warm.
```

</details>

Each command takes the options it lists below and refuses any other (E901), and a command that reads a program reads exactly one source file: none, or a second, is E904, so run the command once for each file; an empty argument or a directory is E900, and so is a path that names no file; a file the command may not read, or one in a directory it may not enter, is E913, naming the error. A valued option takes the next argument as its value, never the `--name=value` form (E901, whose fix writes it with a space), and a value that is missing, outside the option's domain (`--trials` a positive integer, `--port` 0 to 65535, `--timeout-ms` 1 to 4294967295, `--fn` a function's name) or one the command does not take is E903. An option given twice is E902, and so are the pairs a command refuses together: `--check` with `--write` on `vera fmt`, `--reconcile` with `--no-reconcile` on `vera verify`, and `--wat` with `-o` or with `--target browser` on `vera compile`. A file whose name begins with a dash is named `./-name.vera`. `vera <command> --help` prints that command's usage, and `vera --help` the whole list. Under `vera run`, every argument after `--` is the program's, whatever it looks like (`vera run f.vera --fn min -- -1 -5`). A command-line refusal is the `--json` envelope, on stdout, when `--json` stands before any `--`, and the diagnostic on stderr otherwise; either way the exit code is 1. The table is rendered from the one the command line is read against (`vera/command_line.py`):

<!-- render_lists:begin command-options -->
| Command | Reads | Options |
|---|---|---|
| `vera version` | no file | none |
| `vera parse` | one `.vera` file | none |
| `vera check` | one `.vera` file | `--json`, `--quiet`, `--explain-slots` |
| `vera typecheck` | one `.vera` file | `--json`, `--quiet`, `--explain-slots` |
| `vera verify` | one `.vera` file | `--json`, `--quiet`, `--timeout-ms <n>`, `--reconcile`, `--no-reconcile` |
| `vera test` | one `.vera` file | `--json`, `--trials <n>`, `--fn <name>`, `--distrust` |
| `vera compile` | one `.vera` file | `--json`, `--wat`, `-o <path>`, `--target <t>` (wasm, browser, wasi-p2), `--world <w>` (cli, server) |
| `vera run` | one `.vera` file | `--json`, `--fn <name>`, `--target <t>` (wasm, wasi-p2), `--world <w>` (cli, server), `-- <args>...` |
| `vera serve` | one `.vera` file | `--port <n>`, `--host <h>` |
| `vera ast` | one `.vera` file | `--json` |
| `vera fmt` | one `.vera` file | `--write`, `--check` |
| `vera lsp` | no file | `--stdio` |
| `vera builtins` | no file | `--json` |
| `vera effects` | no file | `--json` |
| `vera errors` | no file | `--json` |
<!-- render_lists:end command-options -->

Two commitments from [DESIGN.md](DESIGN.md) shape every command:

1. **Fail loud, with a fix.** A diagnostic *names* the problem, explains *why*,
   and gives a concrete instruction, never a bare status. Every diagnostic has a stable code, which `vera errors` lists, that you can pin tooling
   to: a command's own refusals too (E9xx), and a runtime trap (E800).
2. **Two audiences.** `check` (and its alias `typecheck`), `verify`, `compile`, `run`, `test` and `ast` have a `--json` mode (`check` and `verify` also take `--quiet`).
   People read the default text; agents consume `--json` in a feedback loop. The
JSON is the machine contract; the prose is for humans. **If you are scripting
Vera from an agent, use `--json`.**

*The compiler is the authority.* It tells
you what is wrong (`check`/`verify`), what it can prove (`verify --json` tiers),
what inputs break a contract (`test`), and what its own built-ins, effects, and
error codes are (`builtins`/`effects`/`errors --json`).
Ask it rather than guess or hand-maintain a fact it already knows.

---

## Recipe: write and check

**Type-check a file.**

```bash
vera check file.vera           # human-readable: "OK: ..." or a diagnostic
vera check --json file.vera    # {"ok": true, "diagnostics": [], "warnings": []}
vera check --quiet file.vera   # no success line; errors still print
```

`check` is the fast inner-loop gate: parse + type-check, no Z3. Reach for it on
every edit. `typecheck` is an explicit alias.

**Untangle a slot reference.** Vera names bindings by *type and position*
(`@T.n`, De Bruijn; see [DE_BRUIJN.md](DE_BRUIJN.md)), and `@Int.0` is the
*most recent* `@Int`, not the first. When a slot resolves to a parameter you
did not expect (the usual source of a silent logic bug in a function with two
same-typed parameters), ask the compiler instead of counting by hand:

```bash
vera check --explain-slots file.vera   # a table: which @T.n maps to which param
```

Run it first when a contract "should hold" but does not, or a
recursive call behaves backwards.

The table also shows two things the source does not. It covers `where`-block
helpers, each in its own indented block under its parent (`slot_environments`
qualifies them `parent.helper` under `--json`); a helper's scope is closed, so
its indices start over. And the rows print **resolved** names: a slot name's head
stays as written, but its type arguments resolve through aliases, so a parameter
declared `@Option<Cnt>` under `type Cnt = Int` is listed, and referenced, as
`@Option<Int>`. The signature line echoes your spelling; when the two disagree,
the rows are the one place the bound name appears.

**Normalise the source.** There is exactly one canonical form; `fmt` enforces it
(pre-commit and CI reject drift).

```bash
vera fmt file.vera             # print canonical form to stdout
vera fmt --write file.vera     # rewrite in place
vera fmt --check file.vera     # exit non-zero if not already canonical (CI mode)
```

---

## Recipe: verify contracts

```bash
vera verify file.vera          # type-check + discharge contracts via Z3, then check each Tier 3 claim has its check
vera verify --json file.vera   # adds a "verification" tier summary and a "reconciliation" object
vera verify --timeout-ms 60000 file.vera   # per-query Z3 budget, ms (default 10000)
vera verify --no-reconcile file.vera       # verify without compiling: no reconciliation
```

Vera verifies in two implemented tiers, at every call site:

- **Tier 1: Z3 static.** The compiler builds a verification condition and asks
  Z3. `unsat` means the contract holds *for all inputs*, apart from the open
  soundness bugs listed in [KNOWN_ISSUES.md](KNOWN_ISSUES.md). The
  non-trivial `requires`/`ensures` clauses are also compiled as runtime checks, so a proof
  bug surfaces as a trap rather than a wrong answer; a clause code generation cannot express, such as an `ensures` on a function that returns a `String` or an `Array`, has no check, and `vera verify` discloses it (`E543`) where it is not proved.
- **Tier 3: runtime fallback.** When Z3 returns `unknown` or times out, the
  contract is compiled as a runtime check that traps on violation with the
  contract text.
- **Unguarded obligations.** The few obligations that are neither proved nor
  guarded are disclosed by a diagnostic and counted in neither tier.
  [Spec §6.8.1](spec/06-contracts.md#681-obligation-vocabulary) lists the codes.
  All are warnings but `E538`, which refuses a function whose own premises the
  solver finds contradictory
  ([spec §6.8.2](spec/06-contracts.md#682-premise-consistency)).

**A long wait on the solver.** When the solver has worked on one obligation for
more than two seconds, `vera verify` writes one line to stderr, while it waits:

```text
still working: the solver has spent 2.0 s on the postcondition of 'cubes' (cubes.vera, line 3, column 3). No action is needed. It can take several questions of up to 10 s each; `--timeout-ms` sets that limit.
```

Each obligation has at most one such line in a run, and obligations of one kind
that start at the same line and column count as one. The line is not a
diagnostic: it has no code, it is not in the `--json` envelope, and it does not
change the exit code. It is written under `--json`, where stdout still holds the
envelope alone, and not under `--quiet`. `vera test` writes the same line. For
its search for test inputs it names no setting, because that limit is fixed at
5 seconds. For anything else it names `VERA_Z3_TIMEOUT_MS`, which sets the limit.

**Checking the Tier 3 claims against the module.** A `tier3` status claims that
the compiled module checks the property. `vera verify` compiles the program in
process, as `vera compile` would, and joins the verifier's records with the
checks the module holds: a `tier3` or `timeout` obligation that no emitted
check answers is an **E541** error, and an emitted check that no obligation
accounts for is a **W004** warning. With `--json` the envelope has a `reconciliation` object holding the counts and each mismatch, and the text
output ends with a `Reconciliation:` line when the program claims a runtime
check. A program code generation refuses fails `vera verify` with that
refusal, bar one holding typed holes: `vera verify` still verifies a partial
program, and says with a **W005** warning that its runtime checks were not
reconciled, since code generation compiles nothing until every hole is filled
(`reconciliation` is then `{"skipped": ...}`). `--no-reconcile` skips the join
and compiles nothing. `scripts/check_reconciliation.py` runs the join over the whole corpus; its `KNOWN` allowlist, which keys any expected mismatch to its open issue, is empty. `vera test --distrust`
reads a trap against the same join's relation between checks and records,
and reports none of its mismatches; the language server compiles nothing, so
it gives none of the join's diagnostics.

(Tier 2, Z3-*guided*, is specified in spec/06 but not implemented.)

**Debugging "it verified but it still trapped at runtime."** First read which
contract the trap names, then what `vera verify` said of that contract. A
`requires` traps when the function is called with an argument that breaks it
(one passed with `vera run --fn`, which the verifier never sees), since that
clause is compiled as a check too. A contract `vera verify` left to Tier 3 is
the runtime guard doing its job: it was not *statically* proved. A contract it
reported as proved that traps anyway is a verifier bug: look for it in
[KNOWN_ISSUES.md](KNOWN_ISSUES.md), and report it if it is not there. `--json`
shows you exactly how much fell through:

```bash
vera verify --json file.vera
# {"verification": {"tier1_verified": 12, "tier3_runtime": 1, "total": 13}, ...}
```

A non-zero `tier3_runtime` counts the obligations Z3 could not decide. To
move them to Tier 1, the usual levers are tightening a `requires`, adding a
refinement type, or restructuring so the obligation is decidable arithmetic.

---

## Recipe: test against real inputs

```bash
vera test file.vera            # contract-driven testing
vera test --json file.vera     # machine-readable per-function results
vera test --trials 50 file.vera   # cap trials per function (default 100)
vera test --fn f file.vera     # only the function f
vera test --distrust file.vera # also run the functions the verifier proved
```

`test` is contract-driven, not example-driven: Z3 generates inputs that
*satisfy each function's `requires`*, the compiled WASM runs them, and the real
outputs are checked against `ensures`. It is the empirical counterpart to
`verify`: where `verify` proves, `test` looks for a falsifying input. Run it on the Tier-3
functions `verify --json` flagged; a proof did not cover them, so a generated
counterexample is most useful there.

A parameter's type is **resolved before** the encodability test, so an alias of a
generatable type is trialled rather than skipped: `type Cnt = Int;` changes nothing here, and an alias-spelled `requires` still constrains the inputs. A
`SKIPPED` line names the type it could not generate for after resolution
(`cannot generate Option<Nat> inputs`), which is what to look for when a function
you expected to be tested was not.

The generator only runs when it can honour *every* input constraint, so
"satisfy each function's `requires`" is a promise rather than a best effort.
Where a `requires` conjunct, or a refined parameter's predicate, is outside
the SMT layer's decidable fragment (`string_length` over a parameter is the
common one: Vera counts UTF-8 bytes and Z3's string theory has no byte-length
operator), the constraint would reach the solver as nothing at all, the inputs
could violate it, and the function's own entry guard would trap. That trap is a
limit of the generator, not a falsified contract, so the function is `SKIPPED`
with the blocking conjunct named rather than counted as a failure:
``cannot generate inputs satisfying `string_length(@String.0) > 0` (see #1229)``.
The same reason is repeated in an `E701` warning, so a `--json` consumer reading
only `diagnostics` still learns why nothing ran.

A function whose effect row names `State<T>` is not run either: no handler gives
its cell a first value when `vera test` calls it. Where `vera test` would have
run it, because it is Tier 3, or proved and under `--distrust` (below), an
`E914` warning says so; a proved function without `--distrust`, or one with
trivial contracts, is reported as any other is, with no `E914`. Test a function
that handles the cell in its own body, or one that calls it inside a handler.

**Distrust the proofs.** By default a function the verifier proved is reported
`VERIFIED (Tier 1)` and never run.
`--distrust` runs those functions too: code generation emits a contract's
runtime check whatever its tier, wherever it can express one, so the proved
function's checks are in the module the trials execute.  A contract it cannot
express has no check, and no trial can refute its proof: an `ensures` on a
function that returns a `String` or an `Array` is such a contract, whatever
the clause reads.  A proved function is not run when no check
its run reaches can stand for something the verifier proved (a clause of its
own, an operation in its body, the contract of a function it calls), when the
generator has no input for it, or when there is nothing to run; the last two
are below.  Otherwise it is run, and its reason and its text line, whatever
its trials found, name the clauses no check stands for.

Each failing trial of a proved function is read against two records: the
module's list of the checks it holds, and the verifier's list of what became
of each obligation.  The trap names its kind and the function it fired in, not
which of that function's checks fired, so the trial is judged by every check
of that kind there.  On the trial's own call, the function's prologue checks
(its `requires` clauses and refined-parameter guards) are left out, because the
arguments were generated to satisfy them, and a trap with nothing else to blame
is unattributed.  The verdict is one of three:

- **Refuted.** Each stands for an obligation the verifier proved, so
  whichever fired, a proof said it could not.  The function is reported
  `REFUTED`, with an `E703` error naming the obligation and the arguments, and
  the run exits 1.  The `E703` also names any `assume` in the function the
  proof belongs to, and says the arguments violate it where the tester can
  evaluate it on them (an `assume` at the head of the function under test).
  Its fix says to check an `assume` the proof rests on first, and otherwise
  to report the refutation with the program and the arguments.
- **A Tier-3 guard.** Each stands for an obligation the verifier did not
  prove.  It fired on an input the contract admits, which is a finding about
  the program, reported as a failing trial exactly as for a Tier-3 function.
- **Unattributed.** Neither holds: proved and unproved checks of that kind
  side by side, a check whose span holds both a proved and an unproved
  obligation of its kind, a check with no obligation recorded at its span, or
  a trap with no frame.  It is marked `unattributed` and counted
  (`summary.unattributed`, and the `Proofs:` line), rather than folded into
  either.

```bash
vera test --distrust --json file.vera
# {"distrust": true, "summary": {..., "refuted": 1, "unattributed": 0}, ...}
```

A proved function `--distrust` cannot run stays `VERIFIED`, "not exercised",
with the reason and a warning.  The warning is `E701` when the generator cannot
serve it, for example a parameter type it does not encode (an ADT, a generic's
type variable), or a precondition that calls a user function or admits inputs
only beyond the generator's range.  It is `E702` when the function has
no executable form, for example one code generation dropped, or when no check
its run reaches stands for anything it proved.
Without `--distrust` the output is exactly the default one.

---

## Recipe: run and compile

```bash
vera run file.vera                 # compile + execute main() via wasmtime
vera run file.vera --fn f -- 42    # call f with argument 42 (args after --)
```

Everything after `--` is passed to the function, one argument for each parameter
that holds a value (a `Unit` parameter takes none), read by the parameter's
declared type (spec §12.6.2). Use `--fn` to enter at a
function other than `main`. Text for an `Int`, a `Nat`, a `Float64` or a `Bool`
is what `parse_int`, `parse_nat`, `parse_float64` or `parse_bool` accepts: `-5`,
`1.5e3`, `true`, and not `1_000`, `inf` or `TRUE`. A `Byte` is a whole number
from 0 to 255, and a `String` is the text itself. A refined parameter is read as
its base type and checked as the function starts. Any other argument is refused
(E909), and so is one for a parameter of any other type, such as an `Array` or an
`Option`: call that function from a `main` that builds the value.
A function whose effect row names `State<T>` cannot be entered at (`E914`): its
cell has no value until a handler gives one. Handle the cell in its own body
with `handle[State<T>](@T = ...)` and take `State<T>` out of its row, or run a
function that calls it inside that handler.

Where the program writes nothing to standard output, `vera run` prints the
function's result: a number, the text of a `String`, and nothing for `Unit`.
A `Bool` prints as `1` or `0`. An `Array`, a `Tuple`, an `Option` or another
data type prints as the address of the value in memory, a number that says
nothing about the value ([#1876](https://github.com/aallan/vera/issues/1876)).
Return `show(value)` from a wrapper, or print it, to see the value.
Under `--json` the `"value"` field holds a JSON number for a finite `Float64`.
A `-0.0` is written as `0.0`. A NaN or an infinity is the string
`float_to_string` gives: `"nan"`, `"inf"`, or `"-inf"`.

The entry is never substituted. If the function you asked for (`main`, or a
`--fn` name) was declared but dropped from the compiled output (an `[E602]`
skip in it or in something it calls, propagating as `[E620]`), `vera run` exits
nonzero and names the function and the root diagnostic rather than running a
surviving sibling. Auto-selection applies only where no `main` was ever
declared: the single public export runs, and a one-line `Note:` on stderr says
which function was chosen. Any `[E602]`/`[E620]` diagnostic is printed under
`Compilation notes:` on every run that has one, whether or not exports survived.

```bash
vera compile file.vera                     # emit a .wasm binary
vera compile -o out.wasm file.vera         # choose the output path
vera compile --wat file.vera               # print human-readable WAT instead
vera compile --target browser file.vera    # emit a browser bundle (wasm + JS + HTML)
```

`--wat` is the window into codegen: when a program runs wrong (not *verifies*
wrong, but *runs* wrong), the WAT is the ground truth of what was emitted.
`--target browser` produces a self-contained bundle that runs the same WASM in
the browser runtime; it refuses to write the bundle when `main` was dropped,
since the generated `index.html` calls `main()` on load. A compile that declares
a public non-generic function and then exports nothing at all exits nonzero, since
the module has no entry point. A file of private helpers, a cross-module generic
library, or a library whose public functions all name `State<T>` in their rows
still compiles successfully with no exports.

```bash
vera compile --target wasi-p2 file.vera    # emit a WASI Preview 2 component (IO and Random)
vera run --target wasi-p2 file.vera        # execute it under the built-in wasip2 host
wasmtime run file.wasm                     # ...or under stock wasmtime, no flags, no Vera bindings
```

`--target wasi-p2` covers the IO and Random host families; any other family is
rejected with a diagnostic naming it. `vera run --target wasi-p2` is the parity
check that the component behaves like the core target (same stdout/stderr, same
trap kinds) before handing it to an external host. Divergences inherent to
WASI 0.2 (exit codes collapse to 0/1, no structured trap frames) are in
spec chapter 13.

```bash
vera compile --target wasi-p2 --world server file.vera   # wasi:http server component
wasmtime serve file.wasm                                 # stock wasmtime hosts the handler
```

`--world server` packages the same `handle(Request -> Response)` program
`vera serve` runs natively as a `wasi:http/incoming-handler` component:
one handler, two deployment paths.  `vera run` cannot host it (no
wasi:http in wasmtime-py); the error says so and points here.

Under `wasmtime serve`, handler `IO.print` output is line-buffered by the host: a print with no trailing newline is held until the next newline (and lost on shutdown if none arrives), so terminate each log line with `\n`. The native `vera serve` driver below does not buffer this way.

```bash
vera run db_program.vera                                              # <DB> against in-memory SQLite (empty per run)
VERA_DB_URL=sqlite:///examples/sqlitedb.sqlite \
  vera run examples/sqlitedb.vera                                     # ...or an on-disk SQLite file
```

A program with `effects(<DB>)` connects to the database named by `VERA_DB_URL`; unset, that is a hermetic in-memory SQLite database, so `vera run` and `vera test` work with no setup. The SQL string must be a literal (`E207` otherwise) with runtime values passed through `?` placeholders; see [`ENVIRONMENT.md`](ENVIRONMENT.md) and spec §9.5.7.

---

## Recipe: serve verified HTTP handlers

`vera serve` hosts a program's `handle(Request -> Response)` function over HTTP. The accept loop lives in the host; the handler is a total, contract-checked function, with no `Diverge` involved.

```bash
vera serve examples/http_server.vera              # default port 8000
vera serve --port 8080 examples/http_server.vera  # explicit port
curl -i http://127.0.0.1:8080/
```

Each request runs on a **fresh module instance**, so `State<T>` cannot leak between requests, and `handle` handles each cell it uses: one whose row names `State<T>` is refused (`E914`). A runtime contract violation inside the handler answers **500** with the trap diagnostic as JSON (`trap_kind`, message, frames), the same envelope `vera run --json` uses. Handler `IO.print` output goes to the server console. Ctrl-C stops the server (exit 130). See spec §9.5.6 for the `Request` / `Response` types and semantics.

## Recipe: inspect a program's structure

```bash
vera parse file.vera           # the parse tree (syntax)
vera ast file.vera             # the AST (parsed and transformed; not type-checked)
vera ast --json file.vera      # the AST as JSON (a refusal: the diagnostics envelope)
```

`parse` answers "did the grammar accept this?"; `ast` answers "what AST did the parser and transformer build?". It does not type-check, so for how a slot or type resolves, use `check --explain-slots`.

---

## Recipe: ask the compiler about itself

Three subcommands make the compiler the source of truth for its own surface, so
a count such as how many built-in functions there are is a CLI call rather than
a hand-maintained number that drifts.

```bash
vera builtins --json     # every built-in function   {schema, items[...]}
vera effects  --json     # every effect (incl. parameterised Exn<T>) and ability, kind-tagged
vera errors   --json     # every diagnostic + warning code, with its phase
```

Each emits a uniform `{"schema": "...", "items": [...]}` envelope (the `schema`
field is versioned for forward-compatibility), or an aligned text table without
`--json`. Every item also has a **`since`**, the version that first
introduced it, so "what shipped since version 0.0.X" is
answerable by diffing two dumps. A diagnostic code's `since` is derived from
the release tags and covers every code; a built-in function's, effect's or
ability's is reconstructed from the git history, and a name it misses reports
`null`. Recipes:

```bash
# How many built-ins are there? (the number the docs should quote)
vera builtins --json | jq '.items | length'

# Does a built-in named `string_split` exist?
vera builtins --json | jq '.items[] | select(.name == "string_split")'

# When did `map_new` land? (the `since` field)
vera builtins --json | jq -r '.items[] | select(.name == "map_new") | .since'   # -> 0.0.94

# What operations does the IO effect expose?
vera effects --json | jq '.items[] | select(.name == "IO") | .ops'

# What does E527 mean, and which phase raises it?
vera errors --json | jq '.items[] | select(.code == "E527")'

# Every verification-phase error code
vera errors --json | jq '.items[] | select(.phase == "verify") | .code'
```

Because these are sourced from the live registries (`effects` additionally
surfaces the parameterised `Exn<T>`, recognised specially by the compiler), a
test that asserts `len(builtins --json) == <doc number>` catches doc drift as
soon as it happens.

---

## Recipe: edit with a language server

For real-time diagnostics, type hover, go-to-definition, typed-hole
completion, and the agent-facing proof-delta methods (ask "does this edit still
prove?" without a full re-verify), run the LSP:

```bash
vera lsp                       # serve LSP over stdio (needs the [lsp] extra)
```

The LSP has its own guide,
[LSP_SERVER.md](LSP_SERVER.md). As a rule, the CLI is for batch gates and
scripts; the LSP is for interactive editing and edit-verify-apply loops.

---

## Debugging Vera: a field guide

| Symptom | Reach for | What to look at |
|---|---|---|
| "Contract should hold but does not" | `vera check --explain-slots` | which parameter `@T.n` actually resolves to |
| Recursive call behaves backwards | `vera check --explain-slots` | non-commutative slot order (`@T.0` is *most recent*) |
| A `@T.n` you wrote does not resolve | `vera check --explain-slots` | an alias in the head or in a type argument; the bound name may not be the one you spelled |
| "Verified, but it trapped at runtime" | `vera verify --json` | the contract the trap names, and its entry in the `obligations` array (`tier3` is a runtime guard, not a proof) |
| "Z3 cannot prove my postcondition" | `vera test --fn f` | a generated counterexample input |
| Wrong *output* (not wrong *proof*) | `vera compile --wat` | the actual emitted instructions |
| "Does feature/built-in X exist?" | `vera builtins --json` / `vera effects --json` | the registry, not your memory |
| "What is error EXXX?" | `vera errors --json \| jq ...` | the code's `title` and `phase` |
| Unexpected reformatting in review | `vera fmt --check` | whether the source was canonical |

---

## The `--json` surface, for agent loops

The intended agent loop is: emit a `.vera` file → `vera check --json` → if not
`ok`, read `diagnostics[].fix` and edit → repeat → `vera verify --json` → act on
the tier summary → `vera test --json` on the Tier-3 remainder.

The diagnostic-producing commands `check` (and its alias `typecheck`), `verify`, `compile`, `run`, `test` and `ast` speak `--json`; the introspection commands (`builtins`, `effects`,
`errors`) speak it natively. The rest (`parse`, `fmt`, `serve`, `lsp` and `version`) refuse the flag (E901), the refusal printed as the envelope. Every `--json` envelope is strict RFC 8259 JSON. JSON has no number for a NaN or an infinity, so a non-finite `Float64` is the string `float_to_string` gives (`"nan"`, `"inf"`, or `"-inf"`) in a `vera run --json` result and in a failing trial's arguments in `vera test --json`. A float literal is never infinite (a literal too large for `Float64` is refused, E041), so `vera ast --json` holds every literal as a number. A result's `-0.0` is written `0.0`. A trial's argument keeps the sign of its zero because `1.0 / -0.0` and `1.0 / 0.0` differ. The text report prints the same value. Diagnostic codes are **stable** (`vera errors`
lists them), so an agent can branch on `error_code` rather than parsing prose. See the [JSON diagnostics](CLAUDE.md#json-diagnostics)
section of CLAUDE.md for the diagnostic schema, and `vera errors --json` for the
live catalogue.

---

## See also

- [LSP_SERVER.md](LSP_SERVER.md): the language server and proof-delta methods
- [DESIGN.md](DESIGN.md): why the toolchain is shaped this way
- [WASI.md](WASI.md): the WASI and component toolchain facts the WASI targets rest on
- [DE_BRUIJN.md](DE_BRUIJN.md): the `@T.n` slot model `--explain-slots` reports
- [SKILL.md](SKILL.md): writing Vera: syntax, contracts, effects, common mistakes
- [README.md](README.md): install, the command list, and the project overview
