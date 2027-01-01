# CLAUDE.md: project orientation for Claude Code

Vera is a programming language designed for LLMs to write. It has mandatory contracts, algebraic effects, typed slot references (`@T.n`), and compiles to WebAssembly. The reference compiler is written in Python.

## Virtual environment

Always use the project venv. All commands below assume it is active:

```bash
source .venv/bin/activate
```

If the venv does not exist, create it first:

```bash
python -m venv .venv && source .venv/bin/activate && pip install -e ".[dev]"
```

If you prefer `uv`, use `uv sync --extra dev` (not plain `uv sync`). The `[dev]` extras group holds pytest, mypy, ruff, pre-commit, and pip-licenses; `uv sync` without `--extra dev` uninstalls them without a message, and `pytest` then falls through to a copy outside the venv that cannot import `vera`.

## Key commands

```bash
vera check file.vera              # Parse and type-check
vera check --json file.vera       # Type-check with JSON diagnostics
vera check --quiet file.vera      # Type-check, suppress success output
vera check --explain-slots file.vera  # Show slot resolution table (which @T.n maps to which param)
vera verify file.vera             # Type-check + verify contracts via Z3, then compile in
                                  #   process and check every Tier 3 claim against the
                                  #   checks the module holds (E541 claim with no check,
                                  #   W004 check with no record)
vera verify --json file.vera      # Verify with JSON diagnostics
vera verify --quiet file.vera     # Verify, suppress success output
vera verify --timeout-ms 60000 file.vera  # Per-query Z3 budget in ms (default 10000;
                                  #   env VERA_Z3_TIMEOUT_MS; raise it to tell a
                                  #   needs-more-time Tier 3 from a never one, #1350)
vera verify --no-reconcile file.vera  # Verify without compiling: no reconciliation
vera compile file.vera                    # Compile to .wasm binary
vera compile --wat file.vera              # Print WAT text (human-readable WASM)
vera compile --target browser file.vera   # Compile + emit browser bundle
vera compile --target wasi-p2 file.vera   # Emit a WASI Preview 2 component (IO+Random; #237)
vera run file.vera                # Compile and execute (calls main)
vera run file.vera --fn f -- 42   # Call function f with argument 42
vera run --target wasi-p2 file.vera  # Execute under the built-in WASI 0.2 host (spec/13-wasi.md)
vera compile --target wasi-p2 --world server file.vera  # wasi:http server component for `wasmtime serve` (spec §13.7)
vera serve file.vera              # Serve handle(Request -> Response) over HTTP (#305)
vera serve --port 8080 file.vera  # Serve on a specific port (default 8000)
vera test file.vera               # Contract-driven testing via Z3 + WASM
vera test --json file.vera        # Test with JSON output
vera test --trials 50 file.vera   # Limit trials per function (default 100)
vera test --distrust file.vera    # Also execute proved functions; a failed proved check refutes the proof (E703)
vera parse file.vera              # Print the parse tree
vera ast file.vera                # Print the AST (parse + transform; no type check)
vera ast --json file.vera         # Print the AST as JSON
vera fmt file.vera                # Format to canonical form (stdout)
vera fmt --write file.vera        # Format in place
vera fmt --check file.vera        # Check if already canonical
vera lsp                          # Serve LSP over stdio (needs the [lsp] extra; see LSP_SERVER.md)
vera version                      # Print the installed version (also --version, -V)
vera builtins [--json]            # List the built-in function registry (no file needed)
vera effects [--json]             # List the effect and ability registry (no file needed)
vera errors [--json]              # List the diagnostic code registry (no file needed)
vera --help                       # The usage: every command and option (also -h)
vera check --help                 # One command's usage: the options it takes (any command)
                                  #   Each command takes only the options it lists (E901
                                  #   otherwise); one that reads a program takes exactly one
                                  #   file (E904 for none or a second), and lsp, version and
                                  #   the registry commands take none; after `--`, `vera run`
                                  #   passes every token on

pytest tests/ -v                  # Run the test suite (see TESTING.md); each class-instrument matrix runs its sample
pytest tests/ -v --matrix=full    # The same, with every cell of every class-instrument matrix
VERA_JS_COVERAGE=1 pytest tests/test_browser.py -v  # Browser tests with JS coverage
VERA_EAGER_GC=1 vera run file.vera  # Force GC on every alloc (see ENVIRONMENT.md, debug knob for GC-rooting bugs)
VERA_WORK_COUNTERS=1 vera compile file.vera  # Compile in the runtime's work counters (see ENVIRONMENT.md; execute() returns them as ExecuteResult.work)
VERA_DEBUG_HOST_ERRORS=1 vera run file.vera  # Re-raise a host callback's own exception (see ENVIRONMENT.md, debug knob for host-binding bugs)
mypy vera/                        # Type-check the compiler itself

python scripts/check_conformance.py    # Verify every conformance program (positives pass their level; negatives fail with their expected_error E-code)
python scripts/check_examples.py      # Verify every example parses + checks + verifies
python scripts/check_examples_run.py  # Run every runnable example trap-free under the native runtime; the rest carry a documented skip property, and an example that is neither is an error
python scripts/check_reconciliation.py # Reconcile every corpus program's runtime-check claims (`tier3`) with the checks its compiled module holds (the audit's T2a); fails on a mismatch outside its KNOWN allowlist, keyed by open issue, or on a KNOWN entry the join no longer reports
python scripts/check_corpus_canonical.py # Verify every corpus program is in canonical form (vera fmt)
python scripts/check_examples_readme.py # Verify vera run commands in examples/README.md
python scripts/check_doc_examples.py  # Verify every Vera block in the agent-facing docs (SKILL.md, README, FAQ, EXAMPLES.md, DE_BRUIJN.md, PYPI_README, spec/, docs/index.html + index.md) parses, passes vera check (no warning outside a named benign set) + vera verify, and prints what each vera:run marker says it prints — or carries a vera:skip marker naming the stage and codes it fails with; a fence states its language in its tag (none is an error) and a fragment is compiled inside the vera:template it names; a block that exports a function names a vera:run invocation or a vera:no-run property; every `vera run examples/...` a doc names is run unless check_examples_run.py already runs it or skips that example by property; also fails when a tracked doc with Vera blocks is in neither DOC_GATES nor NOT_GATED (#1481)
python scripts/check_doc_examples.py SKILL.md  # The same gate, for the named documents only
python scripts/check_diagnostic_examples.py # Verify every vera:diagnostic-annotated ```text fence matches the live diagnostic it shows (#1291)
python scripts/check_doc_builtin_shadowing.py # Verify no doc example redefines a built-in (E151; #819)
python scripts/check_diagnostic_fields.py # Verify every diagnostic carries rationale + spec_ref (+ fix for errors; warnings exempt) or a # diag-fields-exempt reason — waives missing/unresolvable fields only, never a factually wrong spec_ref/error_code (#682); that every location and quoted line is built by vera.errors.locate, and that every registered code can be raised (#1636)
python scripts/check_explicit_encoding.py # Verify every text-mode open()/read_text()/write_text() passes explicit encoding='utf-8' (#645)
python scripts/check_pragma_placement.py # Verify every `# pragma: no mutate` under vera/ is filed by mutmut under the line it is written on (#1838)
python scripts/unicode_tables.py --check # Verify the Unicode tables in vera/library/unicode.vera: every property's digest, and the form --write gives (#509; --write DATA makes them from the Unicode data files)
python scripts/build_site.py          # Regenerate AI-readable site assets (llms.txt, etc.)
python scripts/check_site_assets.py   # Verify site assets are up-to-date + docs/index.html ↔ docs/index.md state coherent facts (#1154)
python scripts/check_history_rows.py  # Verify every row of HISTORY.md's stage tables (one sentence, ≤35 words, ≤1 issue link, no em dash) and each stage's prose (≤85 words) (#1880)
python scripts/render_status.py      # The release PR: write TESTING.md's generated status (where the counts live) from the tree
python scripts/check_doc_counts.py --release # The release PR: TESTING.md's generated status and every render_lists block are current (CI runs this mode on any change that raises [project].version, via --release-if-version-raised)
python scripts/render_lists.py --write  # Write the lists that have one source between their render_lists markers: the effect names from the registry into the editor grammars and extension READMEs, the limitation tables from limitations.json
python scripts/render_lists.py --check  # Name each render_lists block that is not what --write writes (the release check above runs it)
python scripts/check_doc_counts.py --check-bug-issues # The release PR: KNOWN_ISSUES' Bugs table against the open `bug` issues (GitHub API)
python scripts/check_corpus_differential.py --base-ref origin/main  # Compile the corpus at two revisions; report programs whose WAT moved (burndown instrument, not a hook)
python scripts/check_licenses.py      # Verify all package licenses are MIT-compatible
python scripts/check_wheel_availability.py # Verify every runtime dep has wheels for all supported platforms (README §Supported platforms)
python scripts/check_limitations_sync.py              # Verify limitations.json loads and the KNOWN_ISSUES.md and SKILL.md Bugs headings survive (offline)
python scripts/check_limitations_sync.py --check-states # Also verify every issue they cite is still open via GitHub API (limitations-sync.yml runs it weekly)
```

See [`TOOLCHAIN.md`](TOOLCHAIN.md) for the CLI cookbook: driving the toolchain to write, verify, test, run, and debug Vera, including the `builtins`/`effects`/`errors` introspection commands.

## Project layout

- `spec/`: the language specification, a chapter per file
- `vera/`: the reference compiler (grammar, parser, AST, transformer, type checker, verifier, codegen, CLI)
- `examples/`: example Vera programs (all must pass `vera check` and `vera verify`)
- `tests/`: the test suite (unit tests and the conformance suite)
- `tests/conformance/`: conformance programs, named by spec chapter and feature, validating the language against the spec
- `scripts/`: CI and validation scripts

## Writing Vera code

Read `SKILL.md` for the full language reference. It covers syntax, slot references, contracts, effects, common mistakes, and working examples.

### De Bruijn slot references

See [`DE_BRUIJN.md`](DE_BRUIJN.md) for the full treatment. In brief: Vera uses De Bruijn indexing for slot references: `@T.0` = **most recent** (last) binding of type T, not the first. For a function `fn foo(@Int, @Int -> @Int)`:

- `@Int.0` = second parameter (most recent)
- `@Int.1` = first parameter

This matters when multiple parameters share a type. See `tests/conformance/ch03_slot_indexing.vera` for the canonical test. Commutative operations like `@Int.0 + @Int.1` mask the ordering, so be especially careful with non-commutative operations (division, comparison, subtraction) and recursive calls where parameter position determines semantics.

## Working on the compiler

Read `vera/README.md` for architecture docs, module map, and design patterns.

The compiler pipeline: source -> parse (`parser.py`) -> transform (`transform.py`) -> resolve (`resolver.py`, then `binding.py`, which binds every name to its declaration) -> typecheck (`checker/`, reading the binding) -> the typed program (`typed.py`: the program linked once, every generic's instances derived once from the checker's instantiations and judged at the call that chooses them, every clone built once) -> verify (`verifier.py`, over the typed program) -> compile (`codegen/` + `wasm/`, over the same typed program) -> execute (wasmtime).

The language server (`vera/lsp/`, served by `vera lsp`) and the obligation core it sits on (`vera/obligations/`: reified `ProofObligation` records + the warm incremental `VerificationSession`) are documented in `LSP_SERVER.md` (user/agent surface, including the four custom proof-delta methods) and the `vera/README.md` module map (architecture). The custom methods are the agent-facing way to ask "does this edit still prove?" without round-tripping through `vera verify`.

Each stage is a module with a public API function and is independently testable; `CONTRIBUTING.md` gives the contribution guidelines.

## Test-first: prove every change with a test

Before changing code, **adding or removing**, write the test that proves your hypothesis and confirm it **fails for the reason you care about**, then make the change and watch it flip. A passing suite is necessary, not sufficient: green *without* your change does not prove removed code was dead (the distinguishing case may be untested), and green *with* it does not prove added code does anything (nothing may exercise it). A test that is green both before and after the change proves nothing about the change.

- Removing code because "no test relies on it" is backwards: tests do not enumerate what the system needs. Write the test that *would* fail if the code is load-bearing; if you cannot make it fail, that is itself the evidence.
- Choose inputs that **cannot coincide with a fallback/default value**. A default that happens to equal the right answer makes a real bug invisible. A `forall<T>` test whose where-helper returns `Bool`, the same value as the inference's phantom-var default, cannot tell a missed instantiation from a found one.
- For cross-component soundness invariants (e.g. the verifier must statically check exactly the set codegen emits), the proving check is a **differential** (run both sides and compare), not a unit test; a green unit suite can hide a desync between the two.

## Fix the class, not the instance

A bug fix closes the **class** the report belongs to (the set of inputs the same mechanism gets wrong), not the reported instance.  The canonical statement is `CONTRIBUTING.md` § Bugs: the class, not the instance; the instrument shapes, and where an instrument runs, are in `TESTING.md` § Class Instruments.

- **One mechanism: fix the class in its PR.**  When one mechanism bounds the class, the fix closes it and a class instrument proves it; when review shows a fix covers the instance but not the class, the class fix goes in the same PR, bounded to the mechanism at fault.  Every fix PR names its class boundary in the body and ships the instrument: an exhaustive matrix over the space the class spans, or a generator, never hand-picked cases alone.
- **An architectural boundary: no per-site fix.**  When the class boundary is architectural (two phases re-deriving the same fact), nothing fixes it per site, the reporting PR included; the issue carries the milestone of the release that removes the mechanism (`ROADMAP.md` schedules it), and closes there.
- **Instruments are burndown tools.**  A class instrument's file has the `matrix` marker, naming the modules that decide its class (`pytestmark = pytest.mark.matrix(decides=["vera/narrowing.py"])`, the modules the fix changed); it runs in full in the nightly lane and on PRs that change the file or a module it names (CI hands the suite the changed files as `VERA_MATRIX_CHANGED`), and the PR gate runs a stratified sample of it, pinned for a week.  Write the reported instance, the red-first pins and the mutant killers as unparametrised tests, in a `repro`-named function or as strict xfails, and every PR runs them.
- **Three review rounds.**  A fourth needs a written answer to "which mechanism produces these members, and does this PR remove it?"; a class that keeps widening across rounds is at the wrong layer, and goes to its mechanism's release.
- **File, don't fold, by class.**  A bug found in review never enters an in-flight PR unless it is a regression or a defect in the PR's own code.  It is filed only when no open issue names its mechanism; an instance of an open class is a checklist line on that issue.  Every issue states its effect (silent: a wrong value, proof or accepted program with every gate green; loud: a failure the user sees) and its reach (where a real program meets the shape, with the evidence, or none found), and those two decide its disposition (`CONTRIBUTING.md` § Filing).  Instruments and reviewers report finds in the PR; filing is a separate step.

## What not to break

- The pre-commit hook runs the fast gates on every commit: ruff, mypy, the doc and consistency gates, and the test files the commit stages. A pull request runs lint, typecheck, the full pytest suite (which includes the conformance suite, example validation and the documentation gate) in Python 3.12 shards on Linux and Windows with each class-instrument matrix sampled bar the ones whose file or deciding module the PR changes, eager-GC, browser parity, and the security and supply-chain jobs, plus every gate the hook runs; a PR whose every file is one of the VS Code extension's own (`scripts/ci_changes.py`) runs plan, lint, security and matrix-gate, and the rest stand down. The full OS × Python matrix, with every class-instrument cell, runs on a pull request that raises `[project].version`, on the push event its merge produces on `main` unless that pull request's own run tested the same files (`scripts/matrix_gate.py`), and every night (`nightly-matrix.yml`, which calls `ci.yml`, so its runs start no release), each image and Python version in four parts (`ci.yml`'s `test` job states them), and a failed cell on that push or a scheduled nightly run, bar the advisory aarch64 cell, files an issue; the push event any other merge produces runs the suite once, measuring coverage with every matrix cell (TESTING.md §Pre-commit Hooks). Supported images (README §Supported platforms) are pinned by name in every gating job, and watched images (the floating `-latest` labels and the newest release image) run on the nightly run alone, advisory as the aarch64 cell is: a failed watched cell on a scheduled nightly run files an issue and blocks nothing
- Every conformance program in `tests/conformance/` must hold at its declared level: positive entries pass, and the negative fixtures (the entries with `expected_error` in `tests/conformance/manifest.json`) must *fail* with their `expected_error` E-code, at the stage `expected_error_stage` names (`parse` for a program the parser refuses, which every sweep that needs a corpus program to parse skips by reading the manifest; `check` by default; or `compile` for a diagnostic the checker accepts and codegen refuses, which also asserts the program type-checks cleanly first)
- Every example in `examples/` must pass `vera check` and `vera verify`
- Every Vera block in the agent-facing docs must pass `scripts/check_doc_examples.py`: it parses, checks, verifies and prints what each `vera:run` marker says, or carries a `vera:skip-<stage>` marker with a category, the codes it fails with, and a reason (`scripts/doc_annotations.py`); every fence has a language tag, and a block that is not a whole program names the `vera:template` it is compiled inside or, where none is written for it yet, carries a `vera:skip-parse` marker of category `FRAGMENT`, whose count the gate holds; a block that exports a function names a `vera:run` invocation or a `vera:no-run` property
- The version is written in `pyproject.toml` alone: `vera.__version__` reads the installed metadata, and `uv lock --check` holds `uv.lock`'s own entry to it; a release also needs a matching `## [X.Y.Z]` section in CHANGELOG.md, which `scripts/release.py` requires
- All tests must pass: `pytest tests/ -v`, which samples the class-instrument matrices; `--matrix=full` runs every cell, as the coverage job and the nightly run do
- Type checking must be clean: `mypy vera/`
- Every runtime dep must have wheels for all supported platforms: `python scripts/check_wheel_availability.py` (CI gate; see README §Supported platforms for the policy this enforces)

## Common workflows

**Add a test:** Tests live in `tests/`. Use `_check_ok()` / `_check_err()` / `_verify_ok()` / `_verify_err()` helpers (see existing tests for patterns).

**Add a CLI command:** Edit `vera/cli.py`. Add a `cmd_<name>` function, wire it in `main()`, add tests in `tests/test_cli.py`.

**Extend the grammar:** Edit `vera/grammar.lark`, update `vera/transform.py` to handle new tree nodes, add AST nodes in `vera/ast.py`, add type-checking in `vera/checker/`.

**Add an example:** Create a `.vera` file in `examples/`. It must pass both `vera check` and `vera verify`. The validation script `scripts/check_examples.py` tests all examples automatically.

**Add a conformance test:** Create a `.vera` file in `tests/conformance/` named `chNN_feature.vera`. Add a header comment with the spec chapter and features tested. Format it with `vera fmt --write`. Add a manifest entry in `manifest.json` with the appropriate level and feature tags; a `run`-level entry also pins its run, with `expected_stdout` (exactly what `vera run` prints, as a JSON string with `\n` for each newline, checked against the program rather than copied unread) and `expected_exit`, or a `nondeterministic_stdout` reason in place of `expected_stdout` for output that differs from run to run (TESTING.md § Manifest). Run `python scripts/check_conformance.py` to validate. When implementing a new language feature, write the conformance test first.

## JSON diagnostics

`vera check --json` and `vera verify --json` print machine-readable diagnostics. The output is a single JSON object on stdout:

```json
{"ok": true, "file": "...", "diagnostics": [], "warnings": []}
```

Each diagnostic includes: `severity`, `description`, `location` (`file`, `line`, `column`), `source_line`, `rationale`, `fix`, `spec_ref`, and `error_code`.  A diagnostic about a file as a whole (a command-line refusal, E9xx) has no position: its `line` and `column` are 0 and it has no `source_line`, and its text form names the file alone (`[E900] Error at main.vera:`), or nothing where there is no file (`[E901] Error:`). The `verify --json` output also includes a `verification` summary with `tier1_verified`, `tier3_runtime`, and `total` counts, plus an `obligations` array, one entry per reified obligation, with `kind`, `status`, `description`, `location`, and `error_code` (when present).

The summary is *derived* from that array, by `status`. A consumer reproduces the counts by filtering on `status`, never by taking the array's length:

| `status` | counted as | also surfaced as |
|----------|-----------|------------------|
| `verified` | `tier1_verified` | nothing |
| `tier3`, `timeout` | `tier3_runtime` | an informational warning, for the kinds that carry one |
| `violated` | *nothing* | an error diagnostic (E500, E501, E502, E505, …) |
| `tier3_unguarded` | *nothing* | a warning diagnostic (E504, E506, E539, E540, E543), or the E538 **error** |

So `total == tier1_verified + tier3_runtime`, and the array, which is the complete stream, is a *superset* of what the counts cover: `violated` and `tier3_unguarded` discharged to no tier, so they are counted nowhere and appear only as diagnostics. The full accounting is `len(obligations) == total + violated + tier3_unguarded`. A program with one refuted contract therefore reports (say) `total: 2` beside a three-entry array; that is the partition, not a disagreement.

`assumptions` sits beside those counts and is NOT part of that identity: it counts the `assume` statements this run took on trust (one W003 warning each, spec §6.2.6), which are not obligations and discharge to no tier. It is derived from the assembled diagnostics, so a consumer reproduces it by counting W003 rather than by reading any obligation's status. A non-zero value measures how much of a "verified" result rests on something nobody proved.

`vera verify` also compiles the program in process and joins the `obligations` array with the checks the compiled module holds, adding a `reconciliation` object (its counts and each mismatch) to the envelope: a `tier3` or `timeout` obligation that no emitted check answers is an **E541** error, and an emitted check that no obligation accounts for is a **W004** warning. A program code generation refuses fails `vera verify` with that refusal, except a program holding typed holes: the join is skipped with a **W005** warning, and `reconciliation` is `{"skipped": "<reason>"}` with no counts. `--no-reconcile` skips the join, and the envelope carries no `reconciliation`.


### Error codes

Every diagnostic carries a stable code, which `vera errors` lists. The prefix is the **namespace**, not the severity: the `W` codes are all warnings, but a number of `E` codes are warning-severity too: the Tier 3 notes `E520` to `E525`, and the `E504`, `E506`, `E539`, `E540` and `E543` disclosures the partition table above names. Codes are grouped by compiler phase:

| Range | Phase |
|-------|-------|
| E001–E009 | Parse & transform errors |
| E010 | Transform errors |
| E011–E015 | Module resolution: a circular import, an import with no file, an imported module that does not parse, a module path that names two files, a file imported by two paths |
| E020, E021, E023 | Parse: malformed comments (lexical) |
| E024 | Parse: a source file that is not UTF-8 (lexical) |
| E030–E032 | Parse: contract constructs (`old()`/`new()` arguments, a clause after `effects`) |
| E040 | Transform: a pipe whose right operand is not a call |
| E041 | Transform: a float literal whose nearest `Float64` is not finite |
| E1xx | Type check: core + expressions |
| E2xx | Type check: calls |
| E3xx | Type check: control flow |
| E5xx | Verification |
| E6xx | Codegen |
| E7xx | Testing |
| E8xx | Run: a program's own failure while it runs (E800, a runtime trap) |
| E9xx | Command: the command line's own refusals (a file not found, an option a command does not take, a function `--fn` cannot call) |

See `vera/errors.py` `ERROR_CODES` dict for the full registry.

## Git workflow

The `main` branch is protected: every change needs a PR with passing CI. Never commit directly to main; always create a feature branch, push it, and open a PR.

When creating commits, use this co-author trailer:

```text
Co-Authored-By: Claude <noreply@anthropic.invalid>
```

Do NOT use `noreply@anthropic.com`; that address resolves to an unrelated GitHub account. The `.invalid` TLD (RFC 2606) is reserved and will never resolve to a real address.

## Release workflow

- **Completed issues in the feature PR**: When an issue is closed by a PR, **delete** the entry from `ROADMAP.md` entirely.  The matching **`HISTORY.md` one-liner is added when the release that ships the fix is cut**, into that release's version row (`| vX.Y.Z | date | … |`) in the **most recent Stage table in `HISTORY.md`**, not in the issue-closing PR itself: one sentence that names the release's theme, about twenty words (`scripts/check_history_rows.py` holds the ceiling); a release the maintainer names a landmark also adds its column to By the numbers and redraws `assets/diagrams/history-growth.svg`.  A PR that *is* the release cut does both together; a fix is recorded in its `changelog.d/` fragment and rolls into the HISTORY row at tag time (do **not** add a speculative `| vX.Y.Z | Pending |` row in the closing PR).  Stage numbers roll forward; run `grep "^## Stage" HISTORY.md | tail -1` to confirm the current stage before writing.  Do NOT use `<del>` strikethroughs in ROADMAP.md; completed items live in HISTORY.md.
- **No strikethroughs anywhere in docs**: Things are either future (in ROADMAP.md) or past (in HISTORY.md). Do NOT use `<del>` or `~~...~~` to strike through completed items in ROADMAP.md, spec chapters, SKILL.md limitation tables, or anywhere else in the documentation. Instead: delete completed items from wherever they appear as future work, and add a note in HISTORY.md or CHANGELOG.md. Limitation tables in the spec should only list current limitations; fixed items are removed, not struck through, with a reference to the CHANGELOG entry that fixed them.
- **CHANGELOG link references**: Keep a Changelog format requires `[version]: compare-url` link references at the bottom of CHANGELOG.md, one for every version, and the `[Unreleased]` link points to `latest-tag...HEAD`. `scripts/release.py assemble` writes the new version's link and repoints `[Unreleased]`'s when the release PR assembles its section.
- **Roadmap is in ROADMAP.md**: The project roadmap (phase table, priority tiers, completed-phase details) lives in `ROADMAP.md`, not README.md. README.md links to it.
- **Zero-state convention for the Bugs table**: `KNOWN_ISSUES.md`'s `## Bugs` rows are the one hand-kept reading of "how many open bugs are there", and `scripts/check_doc_counts.py --check-bug-issues` holds them to the open `bug` issues at release, including at zero.  At zero, keep the `## Bugs` heading AND its description paragraph, delete the table, and make the section's last non-empty line exactly `No known bugs.`. Do NOT delete the description, and do NOT leave an empty markdown table.  The marker is a whole line: quoting it inside a sentence is not a claim, text after it is an error, and a marker beside any table line, even a leftover header row, is an error, because the section would claim both some open bugs and none.  A table emptied without the marker stays an error, which is what catches a row deleted by accident.  `SKILL.md`'s "Known Bugs and Workarounds" section uses the same marker text when its table empties, but nothing counts its rows there, so only the heading surviving is gated (by `check_limitations_sync.py`) and the marker's position within the section is free.  See TESTING.md § "The zero form of the Bugs table".
- **CHANGELOG fragments and the gate (`Skip-changelog:` trailer)**: a PR records its CHANGELOG entry as a fragment, one file per section under `changelog.d/` (`changelog.d/<issue>.<section>.md` when it closes an issue, `changelog.d/+<slug>.<section>.md` otherwise, the slug being the branch name's last path component), holding its bullets exactly as `CHANGELOG.md` will print them, so no two PRs edit the same line (`changelog.d/README.md` states the convention, and `scripts/check_changelog_fragments.py` holds every fragment to it).  `scripts/check_changelog_updated.py` blocks any PR touching `vera/`, `spec/` or `SKILL.md` unless the branch adds a fragment; a new `[Unreleased]` bullet or a new version section in `CHANGELOG.md` also counts.  Add the fragment proactively when making substantive changes.  The release PR runs `python scripts/release.py assemble --version X.Y.Z --date YYYY-MM-DD`, which writes the version's section from the fragments and deletes them.  If a change does not merit a CHANGELOG entry (e.g. a comment-only edit to a `vera/` source file), include `Skip-changelog: <one-line reason>` in a commit message trailer to bypass the gate.  Do not paper over the gate with empty bullets; it keeps the release notes accurate.
- **Release mechanics (automated after merge)**: `.github/workflows/release.yml` starts when CI's run on the merge commit succeeds, detects a strictly increasing `[project].version` on `main`, validates its matching non-empty CHANGELOG section, builds and tests one wheel/sdist artifact, pauses at the approval-protected `pypi` environment, publishes through Trusted Publishing, verifies the registry hashes, then creates the tag and GitHub Release at the merge SHA with those same archives. The maintainer approves the production environment deployment; no manual tag, upload, or release command is part of the ordinary path. See `RELEASING.md` for one-time environment/publisher setup, TestPyPI staging, and recovery.
- **Published releases are immutable**: after a version reaches PyPI, never move its tag, replace its files, or amend its released CHANGELOG section. A bad release is yanked and followed by a new patch version. An immediate follow-up therefore receives a new version. If a workflow fails after PyPI accepts the files, rerun only the failed jobs so the verified artifact continues to the tag/Release step.
- **Don't advertise an unpublished distribution channel**: only document a channel as an available install route once the package is live there **and** the install flow works end to end; check the registry rather than relying on memory. `veralang` is on PyPI (the release target), and [`veralang.vera-language`](https://marketplace.visualstudio.com/items?itemName=veralang.vera-language) installs from the VS Code Marketplace via `code --install-extension veralang.vera-language`. The same gate applies to any future channel. Install docs depend on circumstance: match `README.md` / `SKILL.md` / `PYPI_README.md` (source checkout = full env and the recommended route for agents; `pip install veralang` = toolchain only; never `pip install vera`), rather than collapsing them to one "canonical" route.
- **Merge style**: squash-merge multi-round PRs (review iterations need not land on `main` individually); a merge commit is fine for single-commit PRs. The release PR merges by merge commit or squash, the only methods the repository allows: `release.yml` reads the version rise against the merge commit's first parent, which both methods make the pre-merge `main`.

## CodeRabbit

This repo uses [CodeRabbit](https://coderabbit.ai) for AI code review on pull requests, configured in `.coderabbit.yaml`. A pull request gets one automatic review, when it is opened ready for review or leaves draft; a later push is not reviewed automatically, and a title holding `WIP` or `DO NOT MERGE`, or a pull request from `dependabot[bot]`, gets none.

- **Reply with `@coderabbitai`**: When responding to CodeRabbit review comments on a PR, prefix your reply with `@coderabbitai` so the bot registers the interaction. You can discuss, argue against, or ask for clarification on any suggestion.
- **Commands**: Use `@coderabbitai pause`, `@coderabbitai review`, `@coderabbitai full review`, `@coderabbitai generate unit tests` in PR comments to control the bot.
- **Learning**: Tell CodeRabbit about project-specific rules and it will update its knowledge base for future reviews.

## Shell pitfalls

- **Heredocs with single quotes in `gh` commands**: `gh issue create --body "$(cat <<'EOF' ... EOF)"` breaks if the body contains single quotes (apostrophes, contractions). Use plain double-quoted `--body "..."` instead.

## Cross-platform pitfalls (test fixtures)

The CI matrix runs the platforms and Python versions README §Supported platforms lists, macOS pinned explicitly to insulate from silent `macos-latest` migration.  When writing test fixtures, five Windows-portability rules apply; see the **Test Fixture Conventions** section in `TESTING.md` for full examples:

- `tempfile.NamedTemporaryFile` handed off to a subprocess MUST use `delete=False` + manual `Path.unlink()` (Windows cannot reopen a held file).
- Paths embedded into Vera string literals MUST be POSIX-form (`Path(tmp_path).as_posix()`); Windows backslashes trip Vera's `\U` escape grammar.
- Repo-relative paths COMPARED as strings MUST be POSIX-form (`path.relative_to(ROOT).as_posix()`); a native-separator string makes every `startswith("tests/…")` match nothing, silently.
- A path a stdlib converter RETURNED must be asserted by its PROPERTY, not its POSIX shape: `url2pathname` returns `\tmp\x` on Windows where it returns `/tmp/x` elsewhere, so compare against another call's result or against a path the test built, never a `/`-shaped literal.
- Text I/O MUST pass `encoding="utf-8"` explicitly, enforced by `scripts/check_explicit_encoding.py` (pre-commit + CI lint, #645): every text-mode `open()` / `read_text()` / `write_text()` **and** every `subprocess.run/Popen/check_output(..., text=True)` capture. A deliberate non-UTF-8 site opts out with `# encoding-exempt: <reason>`. The `vera` CLI also reconfigures its stdout/stderr to UTF-8 at startup, so a Vera program printing `→` / `—` is UTF-8 on any locale. No CI test job sets `PYTHONUTF8=1`, and nothing relies on the runner's or a local Windows shell's locale.
