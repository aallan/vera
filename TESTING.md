# Testing

Vera's testing infrastructure, coverage data and test conventions.

## Overview

<!-- render_status:begin status -->
| Metric | Value |
|--------|-------|
| **Tests** | 200,130 collected from 442 test files, which hold 426,074 lines |
| **Conformance programs** | 290 in `tests/conformance/manifest.json`: 0 at `parse`, 86 at `check`, 21 at `verify`, 183 at `run`; 74 of them negative fixtures (`expected_error`) |
| **Example programs** | 44 in `examples/` |
| **Corpus programs** | 341 `.vera` files under `examples/` and `tests/conformance/`, recursively |
| **Built-in functions** | 168, as `vera builtins` lists them |
| **Effects** | 10, as `vera effects` lists them |
| **Spec chapters** | 14 in `spec/` |
| **Pre-commit hooks** | 34 in `.pre-commit-config.yaml`: 32 at commit, 2 at push |
| **CI jobs** | 18 in `.github/workflows/ci.yml`; the `coverage-shard` job's matrix has 4 cells; the `shard` job's matrix has 12 cells; the `test` job's matrix has 28 cells; the `test-macos` job's matrix has 24 cells; the `watch` job's matrix has 16 cells |
| **Gate scripts** | 27 `scripts/check_*.py` |

Written by `scripts/render_status.py` from the tree.  The tests are counted by a collection, `pytest --collect-only -o addopts= --matrix=full`, which includes the stress tests and every class-instrument cell, not by a run, so a run's passed, skipped and xfailed split is not recorded here.
<!-- render_status:end status -->

This block, the [test file table](#test-files), the [skipped tests](#skipped-tests) and the [scorecard](#scorecard) are written by `scripts/render_status.py`, each between a pair of `render_status` markers.  The release PR runs it, and `python scripts/check_doc_counts.py --release` fails the release when a block is not what the script writes now.  Between releases a pull request leaves the blocks alone, so they show the tree as of the last release.  The one other place these counts are stated is the landing page's status paragraph, which `scripts/build_site.py` writes into `docs/index.md` and which is copied by hand into `docs/index.html`.

| Measure | Where it is |
|---------|-------------|
| **Compiler code coverage** | 97% Python, 87% JavaScript (CI minimum: 94%); see [Compiler Code Coverage](#compiler-code-coverage) |
| **Documentation code blocks** | `check_doc_examples.py` prints each gated document's Vera blocks by stage and category on every run; see [Documentation example pipeline](#documentation-example-pipeline) |
| **Contract verification** | the tiers `vera verify --json` reports over the examples; see [Contract Verification Coverage](#contract-verification-coverage) |
| **CI matrix** | the platforms and Python versions [README § Supported platforms](README.md#supported-platforms) lists, plus browser parity (Node.js 22) and the wheel-availability preflight; see [CI Pipeline](#ci-pipeline) |

## Scorecard

The measures [ROADMAP.md](ROADMAP.md)'s Stage 29 holds v0.3.0 to, each beside the audit's value at v0.2.0.  The release PR writes the block with `python scripts/render_status.py --github --junit PATH` ([RELEASING.md](RELEASING.md) has the run that writes `PATH`); a measure that needs judgment has its target in Stage 29 and no row here.

<!-- render_status:begin scorecard -->
| Measure | v0.2.0, the audit (2026-10-06) | Now | Measured over |
|---------|---------------------------|-----|---------------|
| Open `soundness` bugs | 14 (≥17 by definition) | 5 | the tracker, 2026-12-29 03:18 UTC |
| Open bugs | 82 | 22 | the tracker, 2026-12-29 03:18 UTC |
| Backend `_infer_*` functions | 29 | 0 | the tree |
| Pipeline entry points with an optional semantic table | 3 | 0 | the tree |
| Same-named `Nat`/`Int` helpers in `vera/verifier.py` and `vera/wasm/` | 12 | 1 | the tree |
| Explicit `guarded=` claims by the verifier | 38 | 0 | the tree |
| Hand-rolled `isinstance` dispatchers over `Expr` | 191 | 193 | the tree |
| Functions over 500 lines | 17 | 8 | the tree |
| Host built-ins hand-mirrored across hosts | 53 × 2, plus WASI | 0 | the tree |
| Gate scripts that exist only to sync copies | 8 of 23 | 4 of 27 | the tree |
| CI wall time per pull-request push | 57 min | 101.3 min | 20 pull-request runs, 2026-12-27 to 2026-12-29 |
| Runner-minutes per pull-request push | 375 | 450 | 20 pull-request runs, 2026-12-27 to 2026-12-29 |
| Fix pull requests, median: CI runs | 6 | 3 | 92 pull requests merged since v0.2.11 (2026-12-10), to 2026-12-29 |
| Fix pull requests, median: hours to merge | 11.0 | 6.4 | 92 pull requests merged since v0.2.11 (2026-12-10), to 2026-12-29 |
| Suite in the pull-request gate: tests | 30,095 | 51,370 | the tree |
| Suite in the pull-request gate: worker-seconds | 9,037 | 7,206 | a run of 50,803 tests, 2026-12-28 23:38 UTC |
| Subprocess share of suite time | 52% | 15.5% | a run of 50,803 tests, 2026-12-28 23:38 UTC |
| Conformance entries with golden output | 0 of 256 | 182 of 290; every run-level entry, one of them by exit status only | the tree |
| Program generator with differentials | none | every pull request, nightly | the tree |
| `vera test` executes proved functions | no | yes, in CI | the tree |
| Statement coverage | 96.2% | 97.14% | Codecov, the post-merge run of `f597ca1` (2026-12-28) |
| Spec words | 86,558 | 130,289 | the tree |
| Issue links in the spec | 175 | 144 | the tree |

What each row counts, as the v0.2.0 column counted it:

- **Open `soundness` bugs**: the open issues labelled both `bug` and `soundness`.
- **Open bugs**: the open issues labelled `bug`.
- **Backend `_infer_*` functions**: the functions named `_infer_*` in `vera/` outside `vera/checker/`, whose own three are the one derivation of a type (the audit's 32 counted them).
- **Pipeline entry points with an optional semantic table**: `compile` (`vera/codegen/api.py`), `verify` (`vera/verifier.py`) and `test` (`vera/tester.py`) where a parameter that takes the checker's tables (`expr_types`, `expr_semantic_types`, `expr_target_types`, `module_artifacts`) has a default.
- **Same-named `Nat`/`Int` helpers in `vera/verifier.py` and `vera/wasm/`**: the function names both define, a `vera/wasm/` name read without its `codegen` word, that carry the word `nat`, `int`, `overflow` or `underflow`, or a word that begins `widen`.
- **Explicit `guarded=` claims by the verifier**: the calls in `vera/verifier.py` to a `_record_*_tier3` recorder that pass `guarded`, by keyword or by position.
- **Hand-rolled `isinstance` dispatchers over `Expr`**: the functions outside `vera/ast.py` whose own body, its nested functions apart, tests a value with `isinstance` against a subclass of `vera.ast.Expr`.
- **Functions over 500 lines**: the functions in `vera/` more than 500 lines long, from the `def` line to the last.
- **Host built-ins hand-mirrored across hosts**: the built-ins whose record in the built-in registry, `vera/builtins.py`, lowers through a host import (`Host`, a lowering the registry had until the last of them, the regular expressions, became the library's own code (#1731); before the registry, the host-import family sets of `vera/codegen/compilability.py`), each written by hand in the Python host and in `vera/browser/runtime.mjs`, and the ones `vera/codegen/wasi.py` writes again for a WASI world: the entries of its `_MAP_OPS` while it had one, and since `Map` and `Set` moved into generated code (#1676) the built-ins whose registry row names a WASI world.
- **Gate scripts that exist only to sync copies**: the scripts of the audit's eight still classed as such (`check_doc_counts`, `check_version_sync`, `check_limitations_sync`, `check_editor_grammars`, `check_site_assets`, `check_diagnostic_examples`) that exist, of the `scripts/check_*.py`; the other two, `check_grammar_alignment` and `check_examples_readme`, were reclassified as alignment gates on 2026-10-12.
- **CI wall time per pull-request push**: the median, over the last 20 pull-request runs of `ci.yml` that reached a verdict, of the time from a run's start to its last job's end.
- **Runner-minutes per pull-request push**: the median, over the same runs, of the sum of a run's job durations.
- **Fix pull requests, median: CI runs**: the pull-request runs of `ci.yml` of each pull request merged since the last release, Dependabot's and the `prep/` release branches' apart.
- **Fix pull requests, median: hours to merge**: the hours from opening to merge of the same pull requests.
- **Suite in the pull-request gate: tests**: the tests a sample-mode collection keeps, the stress tests deselected as the gate deselects them (`pytest --collect-only --matrix=sample --matrix-seed=scorecard`).
- **Suite in the pull-request gate: worker-seconds**: the sum of the test times in the junit file of one sample-mode run.
- **Subprocess share of suite time**: the share of those seconds taken by the tests that started a process, as `tests/subprocess_census.py` counts them.
- **Conformance entries with golden output**: the entries of `tests/conformance/manifest.json` that pin their `expected_stdout`, of all of them; then the run-level entries, the only ones whose program runs, that pin their run.
- **Program generator with differentials**: when the workflows run a step that names `program_generator`.
- **`vera test` executes proved functions**: whether `vera/tester.py`'s `test` takes `distrust`, a test under `tests/` passes `distrust=True`, and a job in `ci.yml` runs the suite.
- **Statement coverage**: Codecov's `python` flag for the last post-merge coverage run that uploaded it.
- **Spec words**: the whitespace-separated words of `spec/*.md`.
- **Issue links in the spec**: the `https://github.com/aallan/vera/issues/N` links in `spec/*.md`.

Measured for v0.2.12 by `scripts/render_status.py`.  The v0.2.0 column is the audit's measurement of 6508cc32, taken on 2026-10-06 and held in `scripts/scorecard.py`.  `scripts/check_doc_counts.py --release` measures the tree's rows again; the others change from one moment to the next, so it asks of each only that it states the window it was measured over.
<!-- render_status:end scorecard -->

## Running Tests

All commands assume the virtual environment is active (`source .venv/bin/activate`).

```bash
# Test suite
pytest tests/ -v                                     # the suite, each class-instrument matrix sampled
pytest tests/ -v --matrix=full                       # every cell of every matrix, as the coverage job and the nightly run do
pytest tests/ -v --shard=2/6                         # the second of six shards, as a pull request's Linux job runs it
VERA_MATRIX_CHANGED=vera/narrowing.py pytest tests/  # the sample, bar every cell of the matrices that module decides
pytest tests/test_codegen_expressions.py             # single file
pytest tests/test_codegen_expressions.py::TestArithmetic  # single class
pytest tests/test_conformance.py -v                  # conformance suite only
pytest tests/ --cov=vera --cov-report=term-missing --matrix=full  # with coverage

# JavaScript coverage (browser runtime)
VERA_JS_COVERAGE=1 pytest tests/test_browser.py -v  # V8 coverage via c8

# GC-rooting diagnostic (forces $gc_collect on every alloc, see ENVIRONMENT.md)
VERA_EAGER_GC=1 pytest tests/test_codegen_closures.py::TestClosureReturnShadowPushBalance -v

# Host-binding diagnostic (re-raises a host callback's own exception, see ENVIRONMENT.md).
# The suite sets and unsets VERA_DEBUG_HOST_ERRORS itself, so run it without a prefix:
pytest tests/test_runtime_traps.py::TestHostErrorDebugKnob1302 -v

# Type checking
mypy vera/                                           # strict mode

# Validation scripts
python scripts/check_conformance.py                  # the conformance suite (every program in manifest.json)
python scripts/check_examples.py                     # every example program
python scripts/check_doc_examples.py                 # every agent-facing doc's Vera blocks: parse + check + verify + vera:run
python scripts/check_wheel_availability.py           # pre-flight: every runtime dep has wheels for all supported platforms
python scripts/render_status.py --github --junit PATH # the release PR: rewrite this file's generated status, the scorecard's network and junit rows too
```

## Test Files

One row per test file: its tests as a full collection counts them (the stress tests and every class-instrument cell included), its lines, and the first paragraph of its module docstring, which is where a test file says what it covers.  The table is generated (see [Overview](#overview)), so a pull request that adds or changes a test file writes the file's docstring and leaves the table alone.

<!-- render_status:begin test-files -->
| File | Tests | Lines | What it covers |
|------|------:|------:|----------------|
| `test_adt_eq_reject_928.py` | 31 | 312 | Regression tests for #928 — ``==`` / ``!=`` / ``eq`` on a non-``Eq``-derivable type is a *silent wrong result*, the severest failure class (the equality sibling of #921). |
| `test_adt_field_facts_909.py` | 17 | 346 | A fact about a value holds through a data type's field (#909). |
| `test_adt_float64_eq_871.py` | 9 | 295 | Regression tests for #871 — ADT equality with Float64 fields must model the runtime's per-field ``f64.eq``, not Z3's structural datatype ``=``. |
| `test_adt_membership_scope_1253.py` | 5 | 356 | #1253: codegen's ADT membership is the module's, not the whole program's. |
| `test_adt_ord_reject_921.py` | 40 | 641 | Regression tests for #921 — ``compare`` / ordering on a user ADT is a *silent wrong result*, the severest failure class. |
| `test_alias_application_refinement_base_1237.py` | 11 | 379 | A parameterised alias APPLICATION substitutes its arguments (#1237). |
| `test_alloc_split_merge_2016.py` | 758 | 990 | #2016: `$alloc` gives a request the bytes it asks for, and the sweep joins neighbouring free blocks. |
| `test_ambiguous_import_refusal_1304.py` | 39 | 1,210 | #1304: two imports supplying one bare name are refused, in every namespace. |
| `test_array_length_bound_1502.py` | 258 | 486 | #1502: the verifier knows how long an array can be. |
| `test_array_literal_element_type_1952.py` | 4,134 | 816 | An array literal's element type, in every order and every context (#1949, #1948; part of #1952). |
| `test_array_literal_elements_1584.py` | 635 | 609 | Every element of an array literal has the literal's element type (#1584). |
| `test_array_literal_open_position_1668.py` | 1,694 | 1,579 | The type an array literal, an `if` or a `match` is given takes every part of it into account, an open position included (#1668). |
| `test_array_map_slot_closure_1056.py` | 10 | 227 | Regression tests for #1056 — a fn-typed slot handed to ``array_map`` / ``array_mapi`` as the closure argument. |
| `test_ast.py` | 139 | 1,148 | Tests for the Vera AST layer (vera.ast + vera.transform). |
| `test_await_ci.py` | 210 | 664 | The release goes on only from CI's successful run on its commit. |
| `test_below_head_matrix_1542.py` | 11,598 | 1,036 | A refinement below a composite's head is never delivered in silence: the class instrument for #1542's below-head positions. |
| `test_below_head_refinements_1542.py` | 26 | 605 | Every refinement row below a value's head is named by a record (#1542's remaining lines). |
| `test_binder_position_generator.py` | 223 | 895 | The class instrument: every binder position, every refinement kind. |
| `test_binder_positions.py` | 56 | 433 | The binder-position registry is held to the AST, and to the guard table. |
| `test_binders_held_to_is_subtype_1896.py` | 799 | 1,188 | Every position that binds or passes a value at a written type holds the value to `is_subtype(value, written)` in the direction it flows (#1896). |
| `test_boundary_guard_correctness_1466.py` | 1,000 | 2,469 | The class instrument: every guarded position, every WASM representation. |
| `test_browser.py` | 170 | 3,147 | Parity tests: Python/wasmtime vs Node.js/JS-runtime. |
| `test_budget_marker_1670.py` | 9 | 172 | A test runs under the budget its marker names (#1670). |
| `test_build_site.py` | 62 | 930 | Tests for the site-asset tooling: scripts/build_site.py and scripts/check_site_assets.py. |
| `test_builtin_domain_differential.py` | 3,129 | 921 | #1502: a built-in's domain is written once, and every reader agrees. |
| `test_builtin_names_509.py` | 193 | 185 | Every built-in name follows spec §9.1.1 (#509). |
| `test_builtin_preconditions_1978.py` | 1,727 | 841 | #1978: `clamp`, `float_clamp` and `decimal_from_float` declare preconditions. |
| `test_builtin_registry.py` | 1,448 | 1,518 | The built-in registry, `vera/builtins.py`, held to every phase that reads it (#735). |
| `test_builtin_typevar_collision_970.py` | 61 | 839 | Regression tests for #970 — a user ``forall<T>`` var colliding *by name* with a built-in generic's internal type-variable name. |
| `test_byte_literal_joins_1212.py` | 25 | 715 | #1212: a `@Byte` literal inside a value-position join lowers at i32. |
| `test_bytes_1711.py` | 34 | 895 | Bytes in, out and through: the six operations of issue #1711. |
| `test_cache_dependency_closure_1441.py` | 37 | 1,318 | #1441 — the warm session's cache key must cover what a proof actually reads. |
| `test_call_facts_after_obligations_1706.py` | 446 | 1,050 | A call's facts are assumed only where its arguments fit the callee's parameters (#1706). |
| `test_call_result_facts_1963.py` | 38 | 491 | A call's result has its return type at the rows after the call (#1963). |
| `test_call_result_facts_matrix_1963.py` | 839 | 334 | The class instrument for #1963: every obligation that reads a call's result. |
| `test_callee_contract_scope_1220_1225_1226.py` | 39 | 1,374 | A callee's contract is READ in the callee's own module (#1220, #1225, #1226). |
| `test_check_changelog_fragments.py` | 51 | 227 | Tests for scripts/check_changelog_fragments.py (#1529). |
| `test_check_changelog_updated.py` | 92 | 911 | Tests for scripts/check_changelog_updated.py. |
| `test_check_corpus_differential.py` | 65 | 1,031 | Tests for scripts/check_corpus_differential.py — the burndown instrument that compiles the corpus at two revisions and reports which programs moved. |
| `test_check_doc_counts.py` | 57 | 737 | scripts/check_doc_counts.py, the documentation's release-time checks. |
| `test_check_doc_examples.py` | 224 | 1,674 | Tests for scripts/check_doc_examples.py — the documentation example gate (#1481). |
| `test_check_examples_readme.py` | 15 | 190 | Tests for scripts/check_examples_readme.py's Demonstrates-column gate. |
| `test_check_examples_run.py` | 115 | 1,378 | Tests for scripts/check_examples_run.py — the harness gate that RUNS the examples. |
| `test_check_explicit_encoding.py` | 54 | 254 | Unit tests for `scripts/check_explicit_encoding.py` (#645). |
| `test_check_history_rows.py` | 21 | 175 | Unit tests for `scripts/check_history_rows.py` (#1880). |
| `test_check_implies_compile.py` | 1,527 | 3,792 | A program `vera check` accepts is a program code generation builds. |
| `test_check_limitations_sync.py` | 60 | 859 | Tests for scripts/check_limitations_sync.py: the issues its state check queries, and its Bugs-section reader. |
| `test_check_locked_installs.py` | 192 | 444 | The workflows take their tools from ``uv.lock`` (scripts/check_locked_installs.py). |
| `test_check_pragma_placement.py` | 98 | 308 | Tests for `scripts/check_pragma_placement.py` (#1838): the gate accepts a `# pragma: no mutate` only in a shape it places by a local rule, filed under its own line, and refuses every other shape with a message saying where to write it. |
| `test_check_record_assertions.py` | 26 | 288 | Tests for scripts/check_record_assertions.py, the gate that keeps the guard-and-trap assertions on the record. |
| `test_check_test_drivers.py` | 72 | 515 | Tests for scripts/check_test_drivers.py, the gate that keeps one pipeline driver. |
| `test_check_wheel_availability.py` | 5 | 111 | The wheel-availability gate tells a Python without pip from a lost platform (#1743). |
| `test_checked_sizes_1502.py` | 380 | 723 | #1502: the size of a built-in's result is computed in one place, in 64 bits. |
| `test_checker_apply_fn.py` | 18 | 441 | Tests for the ``apply_fn`` checker special form (#854). |
| `test_checker_builtins_collections.py` | 98 | 863 | Tests for the Vera type checker — builtins_collections (Map/Set/Decimal/Json/Html/Http/Inference builtin type-checking). |
| `test_checker_builtins_strings.py` | 122 | 938 | Tests for the Vera type checker — builtins_strings (string/numeric/conversion/float/regex/markdown builtin type-checking). |
| `test_checker_effects.py` | 90 | 1,486 | Tests for the Vera type checker — effects (effect declarations, abilities, effect subtyping, async, handler typing). |
| `test_checker_errors.py` | 74 | 1,242 | Tests for the Vera type checker — errors (error codes, resolution diagnostics, contracts, error accumulation). |
| `test_checker_functions.py` | 88 | 1,141 | Tests for the Vera type checker — functions (function signatures, slot references, calls, control flow, where-blocks, IO, interpolation). |
| `test_checker_int_nat.py` | 8 | 152 | Regression tests for #755 — mixed ``Int <op> Nat`` arithmetic must type as ``Int``, not ``Nat``. |
| `test_checker_modules.py` | 242 | 2,647 | Tests for the Vera type checker — modules (module calls, cross-module typing, visibility, builtin redefinition). |
| `test_checker_patterns.py` | 59 | 885 | Tests for the Vera type checker — patterns (pattern matching, exhaustiveness, match-arm typing, bidirectional inference, typed holes). |
| `test_checker_types.py` | 251 | 3,862 | Tests for the Vera type checker — types (primitive types, ADTs, generics, constructors, arrays, tuples, refinement, literal ranges). |
| `test_ci_changes.py` | 86 | 631 | scripts/ci_changes.py, and the path filter ci.yml builds on it. |
| `test_clause_binder_guard_1445.py` | 19 | 486 | The handler-clause binder is obligated and guarded (#1445, #1448). |
| `test_clean_blocks_1731.py` | 15 | 447 | `$alloc` hands out a block with nothing in it: every byte past the header is zero, whoever held the memory before (spec §12.5.2). |
| `test_cli.py` | 273 | 4,655 | Tests for vera.cli — command-line interface. |
| `test_clone_body_declaring_module_1241_1243.py` | 5 | 313 | #1241 + #1243: an imported clone's body calls its OWN module's functions. |
| `test_clone_decreases_1569.py` | 362 | 754 | A generic's ``decreases`` keeps its verdict whoever verifies it (#1569). |
| `test_clone_suffix_1774.py` | 6 | 96 | A clone's suffix spells its type arguments as its signature does (#1774). |
| `test_closure_argument_polarity.py` | 81 | 432 | The polarity rule: a type variable inside a function-typed argument is fixed by that argument's declared type, by the position's polarity (spec §4.2; #1525). |
| `test_closure_boundary_widths_1255_1256_1269.py` | 52 | 987 | Widths and pointer-ness at a closure/effect boundary: #1255, #1256, #1269. |
| `test_closure_lift_boundaries_1234_1235_1245.py` | 18 | 757 | Closure lifting at refinement boundaries: #1234, #1245, #1235. |
| `test_codegen_alias_adt_name_width_1309.py` | 112 | 388 | #1309 — a `type` alias whose name is also a registered ADT name. |
| `test_codegen_alias_of_adt_eq_show_1085.py` | 49 | 1,102 | Tests for #1085 / #1086 / #1087 — the alias-of-ADT / forall-Eq / bare-Future dispatch cluster (siblings of the #1076/#1077 ground-spelling family). |
| `test_codegen_alias_typeargs_eq_1076.py` | 34 | 499 | Tests for #1076 / #1077 / #1078 — the Eq-dispatch ground-spelling cluster. |
| `test_codegen_arrays.py` | 243 | 4,446 | Tests for vera.codegen — arrays (Byte type, array literals/bounds/length/range/concat, compound arrays, array utilities). |
| `test_codegen_calls.py` | 32 | 1,396 | Tests for vera.codegen — calls (statement-position unit calls, tail-call optimization, pair-typed closure params and captures). |
| `test_codegen_closures.py` | 63 | 1,947 | Tests for vera.codegen — Closures. |
| `test_codegen_collections.py` | 62 | 1,032 | Tests for vera.codegen — collections (Map and Set collections, wrapper-handle bit-31 tagging). |
| `test_codegen_contracts.py` | 33 | 532 | Tests for vera.codegen — Runtime contract insertion. |
| `test_codegen_data_types.py` | 93 | 1,832 | Tests for vera.codegen — data_types (ADT metadata/constructors, match expressions, tuples, ADT string fields, generic-mono regressions). |
| `test_codegen_decimal.py` | 54 | 732 | Tests for vera.codegen — decimal (Decimal collection and monomorphization). |
| `test_codegen_decreases_guard.py` | 24 | 818 | Tests for vera.codegen — the runtime `decreases` termination guard (#1172). |
| `test_codegen_effects.py` | 117 | 2,563 | Tests for vera.codegen — effects (State/Exn/effect handlers, async futures, Random, expression-bodied handlers). |
| `test_codegen_erased_alias_typeargs_1070.py` | 15 | 402 | Tests for #1070 — non-literal erases-to-Unit type ARGUMENTS. |
| `test_codegen_expressions.py` | 89 | 788 | Tests for vera.codegen — expressions (literals, slot refs, arithmetic, comparison, boolean logic, control flow, function calls, pipe). |
| `test_codegen_gc_alloc.py` | 38 | 793 | Tests for vera.codegen — gc_alloc (layout helpers, bump allocator, GC core, deep recursion past the old shadow-stack bound, multi-page grow, worklist overflow). |
| `test_codegen_gc_mark_base_1382.py` | 33 | 498 | Tests for vera.codegen — the GC mark store may only target object bases (#1382). |
| `test_codegen_gc_reclamation.py` | 22 | 624 | Tests for vera.codegen — gc_reclamation (transient Map/Set/Decimal reclamation, zero and empty keys, host-handle reclamation). |
| `test_codegen_gc_rooting.py` | 32 | 1,420 | Tests for vera.codegen — gc_rooting (opaque-handle and host-walker GC-rooting hygiene). |
| `test_codegen_host_effects.py` | 71 | 1,134 | Tests for vera.codegen — host_effects (Html/Http/Inference host effects, provider dispatch, postcondition host-import propagation). |
| `test_codegen_infrastructure.py` | 26 | 507 | Tests for vera.codegen — infrastructure (module assembly, execute error paths, unsupported-construct skips, builtin shadowing, typed holes, E602 reasons, example round-trips). |
| `test_codegen_interpolation.py` | 35 | 977 | Tests for vera.codegen — interpolation (string interpolation and the E615 loud inference-fallthrough channel). |
| `test_codegen_invariant_e699.py` | 5 | 271 | Regression test for the CodegenInvariantError -> [E699] contract (#657). |
| `test_codegen_io.py` | 42 | 775 | Tests for vera.codegen — io (IO operations, the Markdown built-ins the library defines in the module, as the Regex built-ins are). |
| `test_codegen_json.py` | 57 | 953 | Tests for vera.codegen — json (Json collection and typed accessors). |
| `test_codegen_match_literal_arms.py` | 28 | 367 | A literal match arm compares at the SCRUTINEE's representation. |
| `test_codegen_match_shadow_scope_1322.py` | 24 | 561 | #1322 — a `match` cost GC shadow roots for the whole FRAME. |
| `test_codegen_modules.py` | 183 | 3,688 | Tests for vera.codegen — Cross-module codegen. |
| `test_codegen_monomorphize.py` | 249 | 4,709 | Tests for vera.codegen — Monomorphization of generic (forall<T>) functions. |
| `test_codegen_nat_guards.py` | 61 | 1,412 | Tests for vera.codegen — nat_guards (@Nat subtraction-underflow and binding-site narrowing runtime guards). |
| `test_codegen_nested_nullary_ctor_994.py` | 7 | 220 | Regression: nested payload-less constructor in a forall ``==``/``!=`` (#994 F2). |
| `test_codegen_numeric.py` | 86 | 1,105 | Tests for vera.codegen — numeric (math builtins, numeric type conversions, Float64 predicates and constants). |
| `test_codegen_orphan_call_indirect_1185.py` | 9 | 436 | Tests for #1185 — an orphan ``call_indirect`` never reaches the output. |
| `test_codegen_pair_scrutinee_1305.py` | 32 | 696 | #1305 — a `match` whose SCRUTINEE has the (ptr, len) pair representation. |
| `test_codegen_refinements.py` | 72 | 1,201 | Tests for vera.codegen — refinements (assert/assume, forall/exists quantifiers, refinement type aliases and runtime guards). |
| `test_codegen_root_lifetime_1371.py` | 131 | 1,349 | #1371 — GC shadow roots lived for the FRAME, not for their value. |
| `test_codegen_skip_propagation_1100.py` | 8 | 331 | Tests for #1100 — a codegen skip propagates to (transitive) callers. |
| `test_codegen_string_builtins.py` | 153 | 1,306 | Tests for vera.codegen — string_builtins (parse/encode builtins (parse_*, base64, url), search/transform builtins, to-string conversions). |
| `test_codegen_strings.py` | 113 | 1,197 | Tests for vera.codegen — strings (string literals + IO bindings, WAT escaping, signatures, format, core string ops, char classification, string utilities). |
| `test_codegen_structural_eq.py` | 56 | 1,272 | Tests for #773 — structural (not scalar-rep-based) Eq auto-derivation. |
| `test_codegen_translator_fixes.py` | 27 | 522 | Tests for vera.codegen — translator_fixes (WASM call-translator regression fixes (#475): slice/charcode clamps, url/base64/parse edge cases). |
| `test_codegen_typeparam_unit_wildcard_1060.py` | 31 | 933 | Tests for #1060 — wildcard over a type-parameter field instantiated to Unit. |
| `test_codegen_where_helper_mangling_991.py` | 13 | 551 | #991: duplicate ``where``-helper names crash WAT assembly on the non-generic path (``duplicate func identifier``) — and pre-#978 a colliding grandchild was silently dropped, binding its call to a same-named top-level function. |
| `test_codegen_zero_size_fields_1043.py` | 22 | 472 | Tests for #1043 — registered constructor layouts erase zero-size fields. |
| `test_command_line_1872.py` | 1,637 | 907 | The command line takes what each command lists, and refuses the rest (#1872). |
| `test_compare_evaluates_once_2004.py` | 137 | 356 | The class instrument for #2004: a lowering evaluates each operand once. |
| `test_composite_coercion_guards.py` | 2,776 | 1,278 | A composite value's `Int` component coerced to a `Nat` component traps. |
| `test_composite_postcondition_eq_912.py` | 16 | 461 | Regression tests for #912 — a composite (ADT / Option / Tuple) equality in ``ensures`` position must lower its RUNTIME check to STRUCTURAL equality, so a postcondition ``vera verify`` proves at Tier 1 does not spuriously TRAP at run. |
| `test_conformance.py` | 1,532 | 890 | Conformance test suite — spec-anchored feature validation. |
| `test_conformance_run_reach.py` | 368 | 158 | A run-level conformance program's run reaches what it defines (#1645, #1759). |
| `test_construction_descent_1943.py` | 26 | 452 | A value written in place is decided at every position a construction puts it (#1943). |
| `test_construction_guards_1426.py` | 44 | 1,577 | Construction-position refinement guards (#1426). |
| `test_constructor_field_target.py` | 8 | 243 | A constructor argument's instantiated field type is recorded as its target. |
| `test_contains_refinement_one_visit_1911.py` | 404 | 720 | The class instrument for #1911: the refinement walk visits each type once. |
| `test_context_reaches_every_construct_1812.py` | 2,204 | 700 | The type a context names reaches every construct it types (#1812). |
| `test_contract_predicate_degradation_922.py` | 9 | 188 | Regression tests for #922 — a construct code generation does not lower, in a CONTRACT-PREDICATE position, is a clean E602 and never an uncaught Python traceback at compile. |
| `test_contract_purity_1708.py` | 345 | 871 | A contract predicate performs no effect, whatever its function's row names (#1708). |
| `test_corpus_sweeps_parse.py` | 33 | 210 | No corpus sweep hands the parser a program the manifest says it refuses. |
| `test_counterexample_result_1707.py` | 15 | 221 | A refuted postcondition's counterexample prints the result the body gives at the printed input (#1707). |
| `test_cross_namespace_ctor_1436.py` | 240 | 2,382 | #1436 — a constructor name is resolved in the namespace that uses it. |
| `test_data_namespace_contention_1312.py` | 20 | 813 | #1312 / #1317 / #1694 — two namespaces' same-named data types. |
| `test_db_effect.py` | 9 | 136 | Tests for the ``<DB>`` effect (#229) — contract-verified SQL via host imports. |
| `test_db_marshalling.py` | 35 | 237 | Round-trip tests for the ``<DB>`` marshalling helpers (#229, S2). |
| `test_db_runtime.py` | 21 | 302 | Tests for the ``<DB>`` host binding (#229, S3) — ``vera/runtime/db.py``. |
| `test_decimal_in_module_1731.py` | 9,445 | 1,205 | Class instrument: the `decimal_*` built-ins are the module's own (#1731, spec §9.7.2). |
| `test_declared_by_the_emitter_1744.py` | 78 | 561 | A module declares the `State` cells and `Exn` tags its emitted code uses, and a handler's block declares the result its arms leave (#1744). |
| `test_declared_widths_1525.py` | 511 | 551 | A value declared at a type the program writes is laid out by the type the checker resolved it to (#1525). |
| `test_decreases_guard_rank_1883.py` | 57 | 985 | The class instrument for #1883: a data-type measure is ranked without walking the whole structure at every hop. |
| `test_destructure_checked_against_source_1545.py` | 963 | 1,194 | A destructuring `let` is checked as the constructor pattern it is (#1545). |
| `test_diagnostic_codes_1490.py` | 128 | 1,419 | Every diagnostic carries a registered code, and none is built by hand (#1490, #1793). |
| `test_diagnostic_fields.py` | 98 | 1,618 | Unit tests for `scripts/check_diagnostic_fields.py` (#682). |
| `test_diagnostic_placement_1636.py` | 135 | 768 | A diagnostic's location and the source it quotes are built in one place (#1636, with #1632 and #1860 folded in). |
| `test_diagnostic_text_reads_back_1573.py` | 1,164 | 1,259 | What a diagnostic prints is the program's own text (#1573, #1853, #1851). |
| `test_diagnostic_text_site_facts_1953.py` | 1,625 | 636 | A diagnostic's text is built from its site's own facts (#1953). |
| `test_disclosure_cache_per_test_1665.py` | 1 | 78 | No disclosure manifest a test computes outlives the test (#1665). |
| `test_disclosure_fixpoint_2017.py` | 7 | 384 | #2017: the disclosure fixpoint is derived once, for `vera verify` and the language server alike. |
| `test_disclosure_taint_follows_value_1406.py` | 129 | 2,338 | #1406 / #1407 — a disclosed fact's taint follows the VALUE, not the syntax. |
| `test_distrust_corpus.py` | 234 | 329 | `vera test --distrust` over the corpus: a Tier-1 proof must survive a run. |
| `test_doc_annotations.py` | 97 | 1,101 | Tests for scripts/doc_annotations.py — inline fence markers (#538, #1481). |
| `test_doc_builtin_shadowing.py` | 11 | 187 | Tests for scripts/check_doc_builtin_shadowing.py (#819). |
| `test_dropped_entry_1183_1186.py` | 21 | 534 | #1183 + #1186 — a dropped entry function must never be silently replaced. |
| `test_dropped_function_declares_nothing_1795.py` | 127 | 675 | A function code generation drops declares nothing in the module (#1795). |
| `test_duplicate_names_1433.py` | 151 | 1,738 | #1433: a namespace holds one declaration of each name (spec §8.5.5). |
| `test_editor_brackets.py` | 3 | 37 | `<` and `>` are operators in Vera before they are brackets. |
| `test_editor_slot_rules.py` | 132 | 217 | The editors' slot rules match what Vera's lexer reads as a slot. |
| `test_effect_op_determinism.py` | 9 | 504 | #1215: bare effect-op resolution is deterministic and source-ordered. |
| `test_element_facts_statable_1430.py` | 75 | 2,037 | #1430 — the nested-refinement goal is STATABLE for carriers the structural walk cannot decompose. |
| `test_emitted_checks_1479.py` | 74 | 808 | The per-module record of emitted runtime checks (#1479). |
| `test_engine_failure_matrix.py` | 226 | 332 | The class instrument for what stops a mutation run (scripts/mutate_diff.py). |
| `test_entry_and_body_1851.py` | 93 | 1,256 | A function with a check after its body is an entry and a body (#1851). |
| `test_eq_contract_874.py` | 13 | 398 | Regression tests for #874 — the ``eq`` / ``compare`` ability operations in contract position (``requires`` / ``ensures``) must lower to their canonical operator form, so a contract that ``vera check`` accepts also *compiles*, *runs*, and *verifies at Tier 1*. |
| `test_error_body_cut_1526.py` | 52 | 244 | An HTTP error body cut at the read cap is cut at a character (#1526). |
| `test_errors.py` | 61 | 677 | Error message tests — verify LLM-oriented diagnostic quality. |
| `test_euclidean_division_1978.py` | 800 | 879 | The class instrument for #1978's division line: `/` and `%` are Euclidean. |
| `test_evaluate.py` | 68 | 480 | `vera.evaluate`: the value of a pure built-in's call, by running it (#509). |
| `test_evaluated_position_obligations_1480.py` | 1,932 | 4,996 | Every runtime check the compiled program performs has an obligation (#1480). |
| `test_examples_ephemeris.py` | 12 | 370 | Pins for `examples/ephemeris.vera` — the tree's only floating-point program. |
| `test_execute_characterization.py` | 24 | 507 | Characterization harness for ``execute()`` — the #421 decomposition gate. |
| `test_exit_through_clauses_2099.py` | 462 | 566 | Class instrument for #2099: how a program ends, and which endings a clause of the module may intercept (spec §11.8.5). |
| `test_exn_boundary_cut_1526.py` | 75 | 177 | The quoted String of an uncaught exception is cut at a character (#1526). |
| `test_exn_throw_payload_1268.py` | 42 | 1,025 | ``throw``'s payload is obligated AND guarded like every other narrowing site (#1268). |
| `test_expected_type_fixes_open_1684.py` | 616 | 2,257 | An expected type fixes what a value's arguments or elements leave open, and a type variable two arguments give different types takes one type whichever comes first (#1684, lines 1 and 5, find (a)). |
| `test_expected_type_premise_1716.py` | 563 | 845 | An established fact comes from a value's own leaves (#1716). |
| `test_expr_fold.py` | 127 | 1,625 | The class instrument for `vera/fold.py`: one traversal, one scope walk. |
| `test_extend_in_place_1731.py` | 334 | 891 | Appending to the newest version of a string or an array is amortised O(1). |
| `test_facts_under_their_branch_2072.py` | 686 | 1,346 | Class instrument for #2072's first half: a fact is read only on the path that learned it. |
| `test_family_naming.py` | 66 | 1,591 | The State/Exn cell FAMILY is the cell the checker typed (#1209). |
| `test_field_layout_one_source_1466.py` | 7 | 262 | One layout table, proved behaviourally: widen it and every walk follows. |
| `test_file_bytes_1731.py` | 258 | 415 | What `String` some bytes make is decided in the module, not by a host (#1731). |
| `test_filesystem_lookup_errors_1919.py` | 233 | 500 | A filesystem error at an import's lookup, or at the command's own file, is a diagnostic about the program or the command line, never an internal compiler error (#1919). |
| `test_fits_one_variable_one_type_1684.py` | 103 | 1,507 | A call argument whose type leaves a type variable open takes one type for it, and a function compiled before its variable had a type fits no other (#1684). |
| `test_fix_texts_apply_and_clear.py` | 344 | 2,366 | A diagnostic's fix, applied as written, clears it (#1778, #1763). |
| `test_float64_builtins_807.py` | 81 | 462 | #807 — Tier-1 Z3 modeling for the modelable Float64 builtins deferred from #797: `float_clamp`, `int_to_float`, `float_to_int`. |
| `test_float64_fp.py` | 10 | 252 | Regression tests for #797 — @Float64 contracts via Z3's FloatingPoint sort. |
| `test_float_key_store_1898.py` | 41 | 294 | A `Map` or `Set` store does not change the `Float64` it stores (#1898). |
| `test_float_literal_range_2021.py` | 115 | 381 | #2021: a float literal too large for `Float64` is a compile error. |
| `test_float_order_hash_1978.py` | 374 | 679 | The class instrument for #1978's `compare` and `hash` lines on `Float64`. |
| `test_float_print_1978.py` | 1,583 | 931 | #1978: how a `Float64` and a `Decimal` print. |
| `test_formatter.py` | 589 | 3,644 | Tests for vera.formatter — canonical code formatter. |
| `test_function_type_instance_1783.py` | 57 | 297 | A generic instantiated at a function type is compiled and runs (#1783). |
| `test_gate_placement.py` | 91 | 1,185 | Every gate the local hook runs also runs in CI. |
| `test_gc_cap_contract_1731.py` | 2,414 | 486 | What a memory cap guarantees, and that a collection allocates no memory (spec §12.5.4, part of #1731). |
| `test_gc_free_blocks_1718.py` | 19 | 844 | The collector never marks a block on the free list (#1718). |
| `test_gc_heap_growth_1731.py` | 28 | 525 | After a collection, the heap has free space in proportion to what survived it (spec §12.5.4, part of #1731). |
| `test_gc_mark_width_1510.py` | 100 | 942 | The collector marks any heap the program can allocate (#1510). |
| `test_generic_state_cell_key.py` | 341 | 687 | Class instrument: a `State<T>` or `Exn<T>` whose `T` is a generic's type parameter is the cell, or the exception, of the type the generic is called at (spec §7.5.1, §12.4.2). |
| `test_generic_under_generic_callees_1223.py` | 8 | 282 | #1223: a generic `where`-helper under a GENERIC parent instantiates its own generic callees. |
| `test_generic_where_helper_990.py` | 10 | 332 | #990: a ``forall<T>`` where-helper under a NON-generic parent never gets monomorphized — check and verify are green, but compile emits a dangling call. |
| `test_git_hermetic.py` | 3 | 121 | The suite never acts on a repository it inherits (PR #1484). |
| `test_goto_definition_binding.py` | 145 | 577 | Go to definition answers what the compiler's binding says (#1694, #222). |
| `test_grammar_alignment.py` | 91 | 753 | Tests for the grammar rule-name drift gate (scripts/check_grammar_alignment.py). |
| `test_guard_completeness.py` | 62 | 2,036 | Guard completeness — the sites the verifier OBLIGATES and codegen must runtime-check (#765, #757, #1036, #754, #1222). |
| `test_handle_exn_divergent_result_1276.py` | 9 | 300 | #1276: a ``handle[Exn]`` whose clause body AND handled body both diverge must still emit a block WASM accepts in a result-expecting context. |
| `test_handled_body_facts_2074.py` | 750 | 1,367 | Class instrument for #2074: a fact is read only where it still holds. |
| `test_handler_join_1794.py` | 17 | 315 | #1794: an `Exn` handler's value is the join of its body's and its clauses'. |
| `test_handler_op_ownership_1284.py` | 15 | 423 | #1284: whose declaration a bare ``get``/``put`` call site denotes. |
| `test_handler_signature_1442.py` | 25 | 454 | #1442 — ``validate_handler`` must read the handler's VERA types. |
| `test_handler_value_guards_1542.py` | 481 | 1,105 | A value at a handler position is held to its type where the obligation table says it is (#1542's handle-value and `resume` lines). |
| `test_host_argument_domains_1502.py` | 68 | 495 | What each host does with a number an operation hands it (#1502). |
| `test_host_arguments_rooted_2100.py` | 2,305 | 710 | A value the host allocates in the module's heap stays alive until the module is done with it (#2100). |
| `test_host_boundary_1502.py` | 14 | 219 | #1502: what a host does with a defect that is not about its input. |
| `test_html.py` | 4 | 159 | Tests for docs/index.html code samples — parse, check, and verify. |
| `test_html_in_module_1731.py` | 1,724 | 1,788 | Class instrument: the HTML readers are the module's own (#1731, spec §9.7.4). `tests/test_html_parse_in_module_1731.py` is the parser's, over the same driver. |
| `test_html_parse_in_module_1731.py` | 4,345 | 955 | Class instrument: `html_parse` is the module's own (#1731, spec §9.7.4). |
| `test_import_time_wasmtime_1745.py` | 2 | 112 | No test module constructs a wasmtime object at import time (#1745). |
| `test_import_visibility_entry_point_1244.py` | 6 | 251 | #1244: one program, one verdict — whatever file `vera check` was given. |
| `test_imported_trap_source_map_1189.py` | 8 | 312 | #1189 — an imported function's trap frame must name ITS module's file. |
| `test_index_nothing_types_1862.py` | 947 | 927 | No value has the checker's unknown type with no diagnostic behind it (#1862). |
| `test_infer_vera_type_join_1286.py` | 26 | 528 | #1286: the Vera-level type namers must join over `if` / `match`, not read one branch. |
| `test_inference_response_shapes_1333.py` | 164 | 2,132 | #1333 — `Inference.complete` must parse provider responses by SHAPE, not by position. |
| `test_int_overflow.py` | 6 | 133 | Regression tests for #798 — @Int/@Nat arithmetic overflow obligations. |
| `test_int_overflow_codegen.py` | 62 | 643 | Runtime overflow-trap codegen tests for #798 (Stage 3). |
| `test_int_overflow_differential.py` | 270 | 394 | Verifier<->codegen classification differential for #798 (Stage 3, RISK 6/7). |
| `test_interpolation_resolved_type_1347.py` | 33 | 199 | #1347 — interpolation decides on the RESOLVED type, not the spelling. |
| `test_introspect.py` | 40 | 240 | Tests for ``vera.introspect`` — the registry payloads behind ``vera builtins/effects/errors --json`` (#539). |
| `test_join_recorded_type_1716.py` | 1,564 | 2,279 | A join is recorded at the facts its arms share (#1716). |
| `test_json_in_module_1731.py` | 1,297 | 948 | Class instrument: `json_parse` and `json_stringify` are the module's own (#1731, spec §9.7.1). |
| `test_json_non_finite_float_2009.py` | 69 | 425 | #2009: every ``--json`` envelope writes a non-finite ``Float64`` as its ``float_to_string`` text (``"nan"``, ``"inf"``, ``"-inf"``) and refuses raw non-finite floats at the writer (``allow_nan=False``). |
| `test_kept.py` | 34 | 283 | What a test process keeps (tests/kept.py): the store, and the gate that holds every file under tests/ to it. |
| `test_kept_result_memory_2016.py` | 240 | 691 | #2016: a built-in's working memory is not kept by the value it returns. |
| `test_keyed_string_hash_1736.py` | 37 | 890 | A `String` key's hash in the persistent `Map` and `Set` is keyed for each instantiation (#1736). |
| `test_known_builtin_values_509.py` | 1,133 | 1,214 | The class instrument for #509's known values: what the verifier states of a pure built-in's call on known arguments is what the program computes. |
| `test_known_values_unreached_509.py` | 221 | 1,168 | The class instrument for #509's rule on a goal the premises prove in code a known value shows is never reached (spec §6.4.2). |
| `test_let_destruct_link_name.py` | 50 | 236 | A destructuring `let` names its constructor by its link name (#1924). |
| `test_lexical_fn_scope_1299.py` | 53 | 1,445 | #1299: codegen's bare-call ownership table must be the CALL SITE's scope. |
| `test_library_heads_1731.py` | 86 | 475 | A command reads what the whole library declares without its bodies, and the bodies of the files its program takes (#1731). |
| `test_library_in_module_1731.py` | 1,611 | 2,259 | The standard library compiled into the module (part of #1731). |
| `test_library_namespace_1731.py` | 527 | 911 | #1731 — function names beginning ``vera_`` are the library's own (E154). |
| `test_library_parsed_once.py` | 335 | 239 | The library's Vera source is parsed once per process, and the parse a program is handed is the one its own source would give. |
| `test_library_requires_1731.py` | 118 | 626 | A library function's `requires` is checked at every call (#1731). |
| `test_library_text_once.py` | 9 | 145 | A kept result holds no copy of the library. |
| `test_library_where_helpers_1731.py` | 198 | 1,005 | A library function's `where` helpers (part of #1731). |
| `test_literal_branch_join_1756.py` | 1,286 | 348 | A join of an `@Int` branch with a `@Nat` branch is an `@Int`, so binding it into a `@Nat` position is obligated (#1756). |
| `test_literal_fills_by_value_1605.py` | 2,813 | 793 | A literal leaves open every integer type that holds its value (#1605). |
| `test_literal_typing_from_context_1541_1565.py` | 3,131 | 1,674 | Every integer literal is an `Int`, and a generic call's type argument is fixed by the call's other arguments, then by the type its result is expected at (#1541, #1565). |
| `test_lowering_boundary.py` | 384 | 2,020 | What code generation can lower is decided once, and the checker refuses the rest. |
| `test_lsp.py` | 330 | 5,515 | Tests for vera/lsp/ — transport skeleton + coordinate layer (#222 Phase C). |
| `test_lsp_gate_status_1610.py` | 58 | 134 | The `vera/proposeEdit` gate over the whole status table (#1610). |
| `test_lsp_positions_1788.py` | 400 | 922 | Every place the language server turns a compiler location into a protocol position (#1788, #1637). |
| `test_markdown_in_module_1731.py` | 7,240 | 1,482 | Class instrument: the Markdown built-ins are the module's own (#1731, spec §9.7.3). |
| `test_markdown_round_trip_1731.py` | 3,193 | 494 | Class instrument: a rendered Markdown block reads back as itself (#1731, spec §9.7.3). |
| `test_match_unknown_scrutinee_1671.py` | 617 | 562 | A `match` over a scrutinee already in error is not judged for coverage (#1671). |
| `test_maths_in_module_1731.py` | 86 | 1,033 | The logarithms and trigonometric functions defined in the module (part of #1731, spec section 9.6.10). |
| `test_matrix_gate.py` | 912 | 1,086 | The matrix gate (scripts/matrix_gate.py): the required check that holds a pull request to the full test matrix exactly when it raises `[project].version`. |
| `test_matrix_issue.py` | 346 | 437 | A failed cell of the full test matrix files an issue (ci.yml `matrix-issue`). |
| `test_matrix_rerun.py` | 1,229 | 398 | A failed full-matrix run on main that lost only cells GitHub never ran is re-run (scripts/matrix_rerun.py, #1958). |
| `test_matrix_sample.py` | 71 | 841 | The `matrix` marker's sample (tests/matrix_sample.py). |
| `test_memory.py` | 19 | 347 | A test process's memory (tests/memory.py): the budget each test file has, the table of the files that used the most, and garbage collected in time. |
| `test_memory_follows_reads_1900.py` | 71 | 860 | A module declares memory when it holds a memory instruction, and every artifact the compiler builds is validated where it is built (#1900). |
| `test_memory_pages_2008.py` | 366 | 412 | The class instrument for #2008: a module declares the memory its layout fills. |
| `test_module_environment_1493.py` | 127 | 796 | A module is compiled in ITS OWN namespace, imports included (#1493, #1275). |
| `test_module_generic_collision_1281.py` | 22 | 847 | #1281: two modules' PROVABLY DISTINCT generics are not refused. |
| `test_module_generic_namespace_1274.py` | 21 | 833 | #1274: a module generic that does not own the importer's bare name must be reached under its module-qualified ``mod$<path>$name`` identity. |
| `test_module_identity_1904.py` | 139 | 1,381 | A module path names one file in a program, and a file is one module under one path (#1904, spec §8.6.2). |
| `test_module_shadowed_generic_effect_op_1310.py` | 4 | 397 | #1310: a qualified-only (shadowed) module generic's instantiation discovery had no effect-operation registry at all, unlike the unshadowed discovery walk #1207 already fixed. |
| `test_mono_effect_op_naming_1207.py` | 9 | 339 | #1207: mono discovery and the WASM call-rewrite name ONE clone. |
| `test_mutate_diff.py` | 298 | 4,211 | Tests for scripts/mutate_diff.py, the mutation lane scoped to a diff. |
| `test_mutate_sweep.py` | 351 | 4,912 | Tests for scripts/mutate_sweep.py, the nightly mutation sweep over all of vera/. |
| `test_mutual_recursive_sorts_881.py` | 15 | 310 | Regression tests for #881 — mutually-recursive ``data`` declarations must not crash ``vera verify`` with a raw ``RecursionError`` during Z3 sort construction. |
| `test_name_resolution_spine_1316.py` | 179 | 2,177 | #1316 / #1321 / #1331 — ONE name-resolution spine, asked in the DECLARING namespace. |
| `test_named_traps_1479.py` | 382 | 2,112 | Every runtime trap names its cause (#1479). |
| `test_naming_env_provenance_1208.py` | 44 | 2,117 | Every consumer renders against the env the CHECKER rendered under (#1208). |
| `test_narrower_closure_refused_1885.py` | 3,046 | 2,199 | A function value whose parameter is narrower than the function type it reaches is refused at check (#1885, spec §2.8). |
| `test_nat_bind_construction_soundness_1332.py` | 42 | 735 | #1332: a `@Nat` tuple-component narrowing at CONSTRUCTION is obligated, never assumed. |
| `test_nat_i64.py` | 716 | 1,732 | `Nat` is the non-negative i64 that spec §2.2 defines, and every integer literal is an `Int` (v0.2.3). |
| `test_nat_narrowing_return_differential.py` | 136 | 2,945 | Verifier<->codegen behavioural differential for #758 — the @Int -> @Nat narrowing obligation at the RETURN position. |
| `test_negation_overflow_1875.py` | 225 | 478 | A unary negation of an `Int` is `0 - x`: one `int_overflow` row, one guard (#1875). |
| `test_nested_container_guards.py` | 2,387 | 334 | A component type reaches a NESTED container literal (R-1412 F3, PR #1606). |
| `test_nested_ctor_sort_1360.py` | 30 | 650 | #1360: a `Tuple` nested inside a constructor translates, and `--json` always envelopes. |
| `test_nested_handler_clause_ops.py` | 28 | 994 | #1211: a clause body's bare op belongs to the ENCLOSING context. |
| `test_nested_pattern_tag_1984.py` | 246 | 586 | A nested pattern reads a field only where every enclosing constructor matched (#1984). |
| `test_nested_patterns_1697.py` | 335 | 1,333 | A nested pattern is read to its full depth, by the exhaustiveness check and by the verifier's arm condition (#1697). |
| `test_new_state_family_1285.py` | 13 | 394 | #1285: which cell ``new(State<T>)`` reads under a multi-``State`` row. |
| `test_nightly_matrix_workflow.py` | 45 | 509 | The nightly full matrix is a workflow of its own, and every gating job runs on a pinned image. |
| `test_nightly_stress_workflow.py` | 11 | 414 | Contract test for #1328: the nightly stress workflow's marker selection must actually collect every ``@pytest.mark.stress`` test, not just whichever file the invocation happens to name. |
| `test_node_probe_home.py` | 5 | 147 | Whether Node can run the browser harness is decided in one place. |
| `test_nonregular_data_rejected_1429.py` | 44 | 802 | #1429 — a non-regularly recursive `data` declaration is refused at CHECK. |
| `test_obligation_table_1695.py` | 3,714 | 3,026 | One obligation table (#1695, ROADMAP Stage 27): every obligation record and every emitted guard come from one table entry. |
| `test_obligations.py` | 813 | 2,054 | Tests for vera/obligations/ — reified obligations + warm session (#222 Phase A). |
| `test_one_classifier_1503.py` | 351 | 863 | #1503 — every guard and every obligation reads a component where it is built. |
| `test_one_error_per_refusal_1563.py` | 153 | 853 | A judgement made on a value an earlier diagnostic already refused reports nothing further (#1563, the checker's lines). |
| `test_one_fit_at_every_site_1684.py` | 115 | 1,118 | Every site that holds a value to a required type asks the one fit, once per value (#1684, the open lines of 2026-11-04). |
| `test_one_table_1739.py` | 147 | 346 | A compiled module defines one function table, whatever it holds (#1739). |
| `test_operation_row_1702.py` | 660 | 1,260 | An effect operation is held to the row in force, wherever it is performed (#1702). |
| `test_output_bytes_1731.py` | 346 | 714 | An output operation writes the String's bytes, on every host (#1731). |
| `test_overflow_fails_closed_1417.py` | 4 | 164 | An operand with no type the table can read is guarded as an `Int` (#1417). |
| `test_parse_error_instructions_1348_1349.py` | 15 | 177 | #1349 / #1348 — the parser's fallback, brought up to the project's bar. |
| `test_parser.py` | 179 | 1,472 | Parser tests — verify that valid Vera programs parse without error. |
| `test_parsing_grammar_1869.py` | 8,950 | 1,059 | #1869: the four parsing built-ins follow the grammar spec §9.6.15 states, and `parse_float64` returns the `Float64` nearest the decimal it reads. |
| `test_pattern_scrutinee_agreement_1315_1320.py` | 63 | 585 | #1315 / #1320 — a pattern must be able to match the scrutinee's type. |
| `test_per_owner_adt_identity_1317.py` | 61 | 2,258 | #1317 / #187 (data half) / #1694 — per-owner ADT identity. |
| `test_per_point_facts_1925.py` | 50 | 1,258 | Each row's query holds the facts learned before its own point (#1925). |
| `test_per_point_facts_matrix_1925.py` | 796 | 826 | Class instrument for #1925: a row is proved only by facts learned before it. |
| `test_persistent_map_set_1676.py` | 1,250 | 1,597 | `Map` and `Set` as structural persistent collections in generated code (#1676). |
| `test_phantom_generic_instances_1271.py` | 14 | 342 | #1271: discovery inside a still-generic scope must not instantiate a callee at an ENCLOSING scope's type VARIABLE. |
| `test_pipe_desugar.py` | 744 | 1,506 | A pipe is the call it stands for. |
| `test_pipeline.py` | 621 | 1,178 | tests/pipeline.py, the suite's one driver for the compiler pipeline. |
| `test_pragma_placement_matrix.py` | 2,474 | 433 | The class instrument of `scripts/check_pragma_placement.py` (#1838): a generated matrix whose every source the gate accepts is judged by mutmut's own `PragmaVisitor`. |
| `test_prelude.py` | 23 | 489 | Tests for vera.prelude — standard prelude injection. |
| `test_prelude_adt_namespace_1277.py` | 4 | 245 | #1277: a module's data type named like a prelude type, after #1469. |
| `test_prelude_decl_stamp_1287.py` | 4 | 224 | #1287: the prelude's declaration block is a fact about the prelude. |
| `test_prelude_diagnostics.py` | 10 | 291 | Tests for #851 — prelude combinator skip-warnings (E602/E600). |
| `test_prelude_named_imports_1559.py` | 72 | 331 | #1559 — an imported data type named like a prelude type, now reserved. |
| `test_program_generator.py` | 146 | 3,167 | The program generator's four differentials: what checks compiles and loads with every public function exported; every obligation record has its guard and every guard its record; a Tier 1 proof meets no runtime violation on generated inputs; a warm verification session agrees with a fresh one edit by edit. |
| `test_random_in_module_1502.py` | 64 | 497 | `Random`'s operations are the module's, over one host import of 64 random bits (#1502, #1731). |
| `test_range_premise_sites_1928.py` | 35 | 895 | The queries that ask under a call's range premise (#1928), one cell a site. |
| `test_ranges_one_level_1731.py` | 853 | 1,533 | The ranges a data type states are stated one level at a time (#1731). |
| `test_reader_fact_1897.py` | 9,110 | 3,286 | A narrowing is never proved from the fact its own reader reads (#1897). |
| `test_readme.py` | 2 | 79 | Tests for README.md code samples — the parse stage of every Vera block. |
| `test_reconciliation.py` | 410 | 1,505 | The verifier's runtime-guard claims reconciled with the checks code generation emits (the audit's T2a): :mod:`vera.reconcile`, ``vera verify``, which runs the join unless ``--no-reconcile``, and the corpus gate ``scripts/check_reconciliation.py``. |
| `test_recursive_position_1930.py` | 51 | 561 | A narrowing into a recursive data type is obligated at the recursive position (#1930, spec §2.6.4). |
| `test_recursive_position_matrix_1930.py` | 4,020 | 773 | A narrowing into a recursive data type is never all Tier 1 in silence below its first level: the class instrument for #1930's obligation half. |
| `test_recursive_refinement_1930.py` | 25 | 559 | A recursive data type's refinements are read at the values a program binds (#1930, spec §2.6.4). |
| `test_refinement_binder_convergence_1208.py` | 16 | 444 | Codegen's refinement guard and :mod:`vera.naming` share ONE derivation. |
| `test_refinement_chain_convergence.py` | 63 | 385 | The two refinement-chain oracles answer the same question. |
| `test_refused_join_is_unknown_1922.py` | 181 | 421 | A refused join is typed `Unknown`, and its refusal stands alone (#1922). |
| `test_refutation_stands_2013.py` | 123 | 1,360 | The class instrument for #2013: a refutation stands. |
| `test_regex_in_module_1731.py` | 7,615 | 1,013 | Class instrument: the `regex_*` built-ins are the module's own (#1731, spec §9.6.20). |
| `test_release.py` | 86 | 1,230 | Release-policy tests for ``scripts/release.py`` (#481). |
| `test_remainder_is_nat_1978.py` | 510 | 708 | The class instrument for #1978's typing line: integer `a % b` is a `Nat`. |
| `test_remainder_search_history_2098.py` | 83 | 779 | #2098: a search in a fresh context is a function of the query alone. |
| `test_render_lists.py` | 100 | 1,352 | scripts/render_lists.py, which writes the lists that have one source. |
| `test_render_status.py` | 50 | 824 | scripts/render_status.py, which writes TESTING.md's generated status. |
| `test_replaced_diagnostics_whole_1636.py` | 101 | 4,722 | Every diagnostic whose placement #1636 rebuilt, pinned whole. |
| `test_reserved_container_names_1547.py` | 61 | 222 | #1547 — the built-in container names, and `Decimal`, are reserved (E158). |
| `test_resolver.py` | 22 | 647 | Tests for vera.resolver — module resolution. |
| `test_resolver_1694.py` | 131 | 1,457 | One resolver: every name resolved once (#1694, #1469; ROADMAP Stage 25). |
| `test_result_reference_type_1517.py` | 224 | 886 | A result reference names the function's return type (#1517). |
| `test_round_ties_away_1978.py` | 302 | 608 | #1978: `round` and `decimal_round` take a tie away from zero. |
| `test_rows_without_checks_1861.py` | 856 | 1,506 | A row the obligation table holds guardable for which the compiled module holds no check (#1861): `vera verify` refuses a correct program with E541. |
| `test_runtime_traps.py` | 99 | 3,273 | Runtime trap categorisation + stdout-on-trap preservation. |
| `test_safe_divide_example.py` | 3 | 77 | `safe_divide`, the flagship example, proves its division whole. |
| `test_scorecard.py` | 65 | 975 | scripts/scorecard.py, the scorecard rows of TESTING.md's generated status. |
| `test_secret_redaction_1854.py` | 3,282 | 1,227 | No part of a secret the host holds reaches a message (#1854). |
| `test_self_qualified_calls_1558.py` | 259 | 1,656 | #1558 — a module's qualified call to its own function. |
| `test_serve.py` | 26 | 718 | End-to-end tests for the #305 ``vera serve`` driver. |
| `test_serve_rules_1731.py` | 76 | 630 | Each rule for a `Request` and a `Response` is written once (#1731). |
| `test_shadow_stack_chunks_1719.py` | 286 | 1,184 | #1719: the GC shadow stack is a chain of chunks, and no fixed region bounds a program. |
| `test_shard.py` | 45 | 409 | Sharding (tests/shard.py): `--shard=K/N` runs the K-th of N parts of the collection. |
| `test_short_circuit_1501.py` | 132 | 839 | `&&`, `\|\|` and `==>` short-circuit, in compiled code and in the verifier (#1501). |
| `test_sibling_provenance_1866.py` | 406 | 1,429 | A sibling's type is no expected type: a branch is judged as the same value outside one (#1866). |
| `test_single_source_type_names.py` | 51 | 1,134 | #1327 / #1357 / #1365 / #1366: one source for an expression's type. |
| `test_size_preconditions_1502.py` | 698 | 626 | #1502: a 64-bit size is never reduced modulo 2^32. |
| `test_slot_naming.py` | 56 | 818 | Rule table for :mod:`vera.naming` — the ONE slot/family naming renderer. |
| `test_slot_naming_blast_radius.py` | 15 | 317 | The measured blast radius of the #1208 slot-naming core flip. |
| `test_slot_naming_differential.py` | 6 | 979 | Differential gate: the CHECKER must render what :mod:`vera.naming` renders. |
| `test_solver_history_1785.py` | 204 | 574 | #1785: what a user is shown is a function of the query, not of the process. |
| `test_sort_kinds_1502.py` | 93 | 314 | #1502 review: a data type's sort is never a synthesized sort, whatever the program names it. |
| `test_soundness_392.py` | 36 | 574 | Regression tests for the #392 smt.py / verifier soundness audit. |
| `test_source_boundary_chars_1790.py` | 156 | 550 | A byte-order mark at the start of a source, and characters nobody can see in one (#1790). |
| `test_source_encoding_1728_1666.py` | 178 | 883 | A source that is not UTF-8, and a string escape that names a surrogate (#1666, #1728). |
| `test_sql_provenance_309.py` | 79 | 781 | Tests for the SQL literal-provenance checker (#309) — SQL injection as a compile-time error. |
| `test_stand_in_reads_2097.py` | 841 | 729 | The class instrument for #2097: a stand-in's key covers what its node reads. |
| `test_state_cell_identity_2105.py` | 294 | 422 | Class instrument for #2105: a `State<T>` reached under two spellings of one type is one cell (spec §7.5.1, §12.4.2). |
| `test_state_cell_lifetime_2096.py` | 978 | 560 | Class instrument for #2096: a `State` handler's cell exists exactly while its handled body runs (spec §12.4.2), however control leaves the body. |
| `test_state_cell_rooting_2105.py` | 1,440 | 882 | Class instrument for #2105: a `State<T>` cell's value is the module's, and the module's collector keeps it (spec §11.7.2, §12.4.2, §12.5.4). |
| `test_state_clause_semantics.py` | 27 | 693 | #976 option C: ``handle[State<T>]`` clause bodies EXECUTE with intrinsic-hybrid semantics. |
| `test_state_exn_registration.py` | 30 | 1,321 | #1210: State/Exn registration must cover the whole handler. |
| `test_stdin_bytes_1731.py` | 838 | 711 | What a line and a character of standard input are is decided in the module (#1731). |
| `test_stdin_terminal_1731.py` | 5 | 270 | `IO.read_char` and `IO.read_line` on a real terminal (#1731). |
| `test_stress.py` | 16 | 538 | Scale-dependent regression tests (#596). |
| `test_string_is_utf8_509.py` | 480 | 903 | #509: no pure built-in returns a `String` that is not UTF-8 (spec §2.2). |
| `test_string_length_soundness.py` | 15 | 269 | Regression tests for #802 — string_length code-point vs UTF-8 byte mismatch. |
| `test_tail_call_guards_1849.py` | 160 | 972 | A guard on a tail call's result runs (#1849). |
| `test_termination_rule.py` | 788 | 1,866 | Every recursive function proves it terminates or says it may not (#1492). |
| `test_tester.py` | 17 | 442 | Tests for vera.tester — contract-driven test engine. |
| `test_tester_artifacts.py` | 1 | 93 | `vera test` must thread the #747/#820 checker artifacts into BOTH the verifier and codegen (FIX 2, PR #986 review). |
| `test_tester_coverage.py` | 47 | 1,373 | Tests for vera.tester — Coverage gap tests. |
| `test_tester_distrust.py` | 201 | 3,096 | `vera test --distrust`: execute the functions the verifier proved. |
| `test_throwing_arm_joins_2072.py` | 1,537 | 528 | Class instrument for #2072: an arm that ends the run contributes no value to an `if` or a `match`. |
| `test_trial_argument_labels_1757.py` | 24 | 268 | A trial's arguments are labelled as the source names them (#1757). |
| `test_try_table_block_1936.py` | 18 | 342 | The tail-call tripwire counts a `try_table` as a block (#1936). |
| `test_type_arguments_1732.py` | 1,696 | 565 | A parameterised type's arguments are held to what the type takes: the class instrument for #1732. |
| `test_type_invariant_1814.py` | 971 | 3,565 | What a type states of a value, at every position the solver reads (#1814). |
| `test_type_paths_1731.py` | 10 | 445 | The positions below a value where its type and the type it is held to differ: found by visiting each pair of types once, and listed only along the paths that end in one (#1731). |
| `test_type_positions.py` | 11 | 252 | One list of the positions one level below a type (:func:`vera.carriers.positions_below`), read by the walk that lists a type's refined positions and by the one that lists its `Nat` positions. |
| `test_type_renderer_1505.py` | 476 | 628 | One type renderer: a type argument has no `@` (#1505; ROADMAP Stage 26). |
| `test_typed_program_1525.py` | 48 | 1,080 | One typed program: the type-level members of #1525 (ROADMAP Stage 26). |
| `test_typed_program_1679.py` | 3,146 | 1,449 | One typed program: a judgment that depends on a generic's instantiation is made at check (#1679; ROADMAP Stage 26). |
| `test_types.py` | 92 | 498 | Unit tests for vera.types — type operations. |
| `test_undecided_rows_1542.py` | 356 | 459 | No obligation row of a settled function is left without a record (#1542's remaining lines, by mechanism). |
| `test_unicode_tables_509.py` | 24 | 176 | The Unicode tables of `vera/library/unicode.vera` are the Unicode Character Database's (#509): `scripts/unicode_tables.py --check`. |
| `test_unicode_text_509.py` | 190 | 748 | Class instrument: the text built-ins read Unicode 18.0.0, the same on every target (#509, spec §9.6.14 and §9.6.22). |
| `test_unreachable_joins_2083.py` | 1,492 | 812 | Class instrument for part of #2083: a join or a call no run gets past. |
| `test_unresolved_names_1489.py` | 57 | 605 | Every type and effect name resolves, or check refuses it (#1489, #1506). |
| `test_untranslatable_rule_1696.py` | 188 | 1,523 | One rule for an expression the verifier cannot translate (#1696). |
| `test_url_decode_utf8_509.py` | 63 | 285 | #509: `url_decode` returns no `String` that is not UTF-8 (spec 9.6.17). |
| `test_value_text_1871_1768.py` | 303 | 1,404 | A value a diagnostic quotes is written as the program would write it (#1871, #1768). |
| `test_value_type_dispatch_1534_1539.py` | 83 | 494 | Show and hash dispatch on the VALUE's type, not on the compiling namespace's reading of its name (#1534, #1539). |
| `test_verifier_adt_decreases.py` | 22 | 1,047 | Tests for vera.verifier — adt_decreases (match/ADT verification, decreases measures, mutual recursion). |
| `test_verifier_assert_subpattern_facts.py` | 52 | 2,651 | One derivation of what a `match` arm means, read by every walk (#1403). |
| `test_verifier_budget.py` | 36 | 306 | The configurable Z3 budget (#1350). |
| `test_verifier_call_arg_payload_1410.py` | 51 | 2,149 | Stream V3 — a call ARGUMENT establishes its parameter's nested refinements. |
| `test_verifier_calls_modules.py` | 82 | 2,276 | Tests for vera.verifier — calls_modules (call-site preconditions, pipe operator, cross-module contracts). |
| `test_verifier_contracts.py` | 97 | 931 | Tests for vera.verifier — contracts (example corpus, trivial/ensures/if-else/let/multi contracts, counterexamples, tier classification, arithmetic, summaries, diverge, edge cases, string-length/predicate verification). |
| `test_verifier_coverage.py` | 91 | 1,632 | Additional coverage tests for vera/smt.py and vera/verifier.py. |
| `test_verifier_cross_module_disclosure.py` | 42 | 1,795 | Stream V — #1363's demotion has to cross a module boundary (#1399). |
| `test_verifier_fresh_scope.py` | 45 | 1,145 | Tests for vera.verifier — fresh-scope obligation walking (#779, #985). |
| `test_verifier_mutation_gates_smt.py` | 52 | 1,322 | Tests for vera.verifier — mutation_gates_smt (#387 mutation-hardening: verifier gates and SMT translation). |
| `test_verifier_mutation_obligations.py` | 38 | 894 | Tests for vera.verifier — mutation_obligations (#387 mutation-hardening: obligation-record completeness and projection helpers). |
| `test_verifier_nat_obligations.py` | 84 | 1,775 | Tests for vera.verifier — nat_obligations (@Nat subtraction-underflow (#520) and binding-site narrowing (#552) obligations). |
| `test_verifier_nested_ctor_sort_918.py` | 14 | 417 | Regression: same-ADT self-nested constructor sort selection (#918). |
| `test_verifier_nullary_ctor_sort_994.py` | 11 | 228 | Regression: bare nullary-constructor sort selection in ``==``/``!=`` (#994 F1). |
| `test_verifier_premise_consistency_1451.py` | 211 | 3,738 | A function's premise set is checked for satisfiability before it is trusted (#1451). |
| `test_verifier_primitive_ops.py` | 39 | 661 | Tests for vera.verifier — primitive_ops (division/modulo-by-zero (E526) and array index-bounds (E527) obligations (#680)). |
| `test_verifier_reads_the_typed_program_1525.py` | 103 | 698 | The verifier reads every type from the typed program (#1525). |
| `test_verifier_refined_sort_derivation.py` | 9 | 491 | One sort for a refined payload, wherever a term is rebuilt (#1421). |
| `test_verifier_refinement_chain_1434.py` | 15 | 661 | A refinement over a refinement means the conjunction of its predicates (#1434). |
| `test_verifier_refinements.py` | 92 | 2,509 | Tests for vera.verifier — refinements (refined param sorts, refinement-predicate translation and verification (#746)). |
| `test_verifier_shadow_audits.py` | 72 | 1,402 | Tests for vera.verifier — shadow_audits (per-monomorphization verification (#732) and the #680 shadow/projection audit battery). |
| `test_verifier_sort_name_collision_884.py` | 5 | 203 | Regression: injective Z3 datatype sort names (#884). |
| `test_verifier_truth_consult_status.py` | 33 | 1,195 | Stream B — the verifier consults the statuses it computes. |
| `test_verifier_where_helper_scope_991.py` | 5 | 228 | #991 (verifier facet): the verifier resolved a bare call to a ``where``-helper through the flat, last-wins ``env.functions`` lookup, so in a diamond shape — two sibling helpers each carrying a nested helper of the SAME name but a DIFFERENT postcondition — it assumed the WRONG helper's ``ensures`` at the call site and reported a false E500 against a correct program. |
| `test_version.py` | 5 | 80 | `vera.__version__` is the version `pyproject.toml` states, read once. |
| `test_warning_severity_1513.py` | 80 | 1,202 | #1513 — a check-stage warning is one whose program compiles and runs. |
| `test_wasi_target.py` | 290 | 2,302 | Tests for the WASI Preview 2 component emitter (#237). |
| `test_wasm.py` | 24 | 324 | Unit tests for vera.wasm — WASM translation layer. |
| `test_wasm_coverage.py` | 226 | 3,881 | Tests for vera.wasm — Coverage gap tests. |
| `test_wasmtime_traps_across_pytest_sessions_1747.py` | 3 | 94 | wasmtime's trap handlers survive a second in-process pytest session (#1747). |
| `test_where_helper_call_boundary_1455.py` | 36 | 668 | #1455 — a call boundary obligates its argument wherever the callee is declared. |
| `test_where_helper_scope_1307.py` | 30 | 697 | #1307 — a `where`-helper is local to its parent, on the checker's table too. |
| `test_whitespace_between_tokens_1853.py` | 644 | 264 | Whitespace between tokens is the space, the tab and the newline (#1853). |
| `test_wrap_kinds_1989.py` | 11 | 147 | #1989: what the `attach_bucket_to_wrapper` tripwire held, held in tests. |
| `test_wrap_table_growth_1719.py` | 47 | 610 | #1719: the wrapper table grows with the heap. |
| `test_xmod_ability_ops_992.py` | 5 | 127 | #992: imported function bodies never got the ability-op rewrite. |
| `test_xmod_artifact_collection.py` | 5 | 204 | Opt-in collection of ``CheckArtifacts.module_artifacts`` (PR #997 review). |
| `test_xmod_span_collision.py` | 3 | 147 | Cross-module span-collision false-guard (PROBE 5, PR #986 review). |
| `test_xmod_where_helper_import_991.py` | 3 | 155 | #991 round 4 (PR #1013 review): a non-generic where-helper's name must no longer suppress a same-named IMPORT's bare emission. |
| `test_z3_finalizer_thread_1673.py` | 27 | 135 | A Z3 object the cyclic garbage collector reclaims on another thread is released on the test's own thread (#1673). |
| `test_zero_size_operands_1870.py` | 779 | 1,430 | An operand with no WebAssembly value, at every lowering (#1870). |
<!-- render_status:end test-files -->

## Conformance Suite

The conformance suite is a collection of small, focused programs in `tests/conformance/`, named by spec chapter and feature, that validate the language against the spec. Most programs are self-contained; the module-focused Chapter 8 cases use `import` statements where needed, and `ch07_cross_module_contracts.vera` depends on `ch07_cross_module_contracts_lib.vera`. Each program tests one feature or a small group of related features.

Simon Willison [argues](https://simonwillison.net/tags/conformance-suites/) that a conformance suite moves a language project from trusting an implementation to verifying it. Vera's suite is the executable form of the specification, which any implementation, or an agent, can validate against.

### Three-layer testing model

Vera has three test layers, each with its own purpose:

![The three test layers (unit tests for compiler internals, spec-anchored conformance programs, end-to-end examples) and the four nested conformance levels: parse, check, verify, run.](assets/diagrams/testing-layers.svg)

| Layer | Location | Purpose | What it tests |
|-------|----------|---------|---------------|
| **Unit tests** | `tests/test_*.py` | Test compiler internals | Error paths, edge cases, internal APIs |
| **Conformance suite** | `tests/conformance/` | Spec-anchored feature validation | Programs named by spec chapter and feature (`chNN_feature.vera`) |
| **Example programs** | `examples/` | Showcase programs and demos | End-to-end usage, documentation |

Unit tests verify that the compiler works correctly. Conformance programs verify that the *language* works correctly. Examples demonstrate how to use the language. All three run in CI on every pull request, and again in the run the push event a merged pull request produces on `main`; a commit runs the test files it stages and the fast gates (see [Pre-commit Hooks](#pre-commit-hooks)).

### Test levels

Each conformance program declares the deepest pipeline stage it must pass:

| Level | What it validates |
|-------|-------------------|
| `parse` | Source text is syntactically valid |
| `check` | Parses and type-checks cleanly |
| `verify` | Type-checks and all contracts verified by Z3 |
| `run` | Compiles to WASM and executes correctly |

Most programs are at the `run` level: they compile and execute, producing correct results.  A program stops at an earlier level when it cannot go further.  A library module has no `main` of its own, so it is pinned at the deepest level it reaches: `verify` when it carries contracts to prove, `check` otherwise.  A program with typed holes type-checks but never compiles.  A feature can need what CI does not have: `ch09_http` makes outbound HTTP requests and `ch09_inference` needs a provider key.  And a **negative fixture** must fail: the negative fixtures are the entries with `expected_error` in `tests/conformance/manifest.json`, each declared at `check` and required to fail with that diagnostic code at the stage `expected_error_stage` names: `parse` for a program the parser refuses, `check` by default, or `compile` for a diagnostic the checker accepts and code generation refuses, where the harness also asserts that the program type-checks cleanly first ([Manifest](#manifest)).  The [status block](#overview) counts the programs at each level and the negative fixtures.

### Skipped tests

A conformance program skips every stage past its declared level: a `check`-level program skips `verify` and `run`, and a `verify`-level one skips `run`.  The table below is generated at release by calling each stage method of `tests/test_conformance.py` on each manifest entry, so it is the suite's own decision rather than a restatement of that rule, and the message is the one pytest reports.  The suite's other skips are platform- or tool-gated and documented beside the tests that declare them.

<!-- render_status:begin skipped-tests -->
The suite skips 197 conformance-stage tests:

| Test | Program | Declared level | Message | What the program is |
|------|---------|----------------|---------|---------------------|
| `test_parse[ch01_float_literal_too_large]` | `ch01_float_literal_too_large.vera` | `check` | refused at parse | A float literal whose nearest Float64 is not finite is refused (#2021); negative: `expected_error: E041` at `parse` |
| `test_verify[ch01_float_literal_too_large]` | `ch01_float_literal_too_large.vera` | `check` | check-only | A float literal whose nearest Float64 is not finite is refused (#2021); negative: `expected_error: E041` at `parse` |
| `test_run[ch01_float_literal_too_large]` | `ch01_float_literal_too_large.vera` | `check` | check-only | A float literal whose nearest Float64 is not finite is refused (#2021); negative: `expected_error: E041` at `parse` |
| `test_format_idempotent[ch01_float_literal_too_large]` | `ch01_float_literal_too_large.vera` | `check` | refused at parse | A float literal whose nearest Float64 is not finite is refused (#2021); negative: `expected_error: E041` at `parse` |
| `test_parse[ch01_whitespace_nbsp_rejected]` | `ch01_whitespace_nbsp_rejected.vera` | `check` | refused at parse | A no-break space between tokens is a lexical error (#1853); negative: `expected_error: E006` at `parse` |
| `test_verify[ch01_whitespace_nbsp_rejected]` | `ch01_whitespace_nbsp_rejected.vera` | `check` | check-only | A no-break space between tokens is a lexical error (#1853); negative: `expected_error: E006` at `parse` |
| `test_run[ch01_whitespace_nbsp_rejected]` | `ch01_whitespace_nbsp_rejected.vera` | `check` | check-only | A no-break space between tokens is a lexical error (#1853); negative: `expected_error: E006` at `parse` |
| `test_format_idempotent[ch01_whitespace_nbsp_rejected]` | `ch01_whitespace_nbsp_rejected.vera` | `check` | refused at parse | A no-break space between tokens is a lexical error (#1853); negative: `expected_error: E006` at `parse` |
| `test_verify[ch02_alias_cycle_rejected]` | `ch02_alias_cycle_rejected.vera` | `check` | check-only | A cyclic type alias is rejected at check; negative: `expected_error: E132` |
| `test_run[ch02_alias_cycle_rejected]` | `ch02_alias_cycle_rejected.vera` | `check` | check-only | A cyclic type alias is rejected at check; negative: `expected_error: E132` |
| `test_verify[ch02_generic_over_unit_rejected]` | `ch02_generic_over_unit_rejected.vera` | `check` | check-only | Instantiating a generic at the zero-size Unit type is a checker error (#900); negative: `expected_error: E206` |
| `test_run[ch02_generic_over_unit_rejected]` | `ch02_generic_over_unit_rejected.vera` | `check` | check-only | Instantiating a generic at the zero-size Unit type is a checker error (#900); negative: `expected_error: E206` |
| `test_verify[ch02_map_unit_value_rejected]` | `ch02_map_unit_value_rejected.vera` | `check` | check-only | A Map with a zero-size value type is a checker error (#1075); negative: `expected_error: E135` |
| `test_run[ch02_map_unit_value_rejected]` | `ch02_map_unit_value_rejected.vera` | `check` | check-only | A Map with a zero-size value type is a checker error (#1075); negative: `expected_error: E135` |
| `test_verify[ch02_nonregular_data_rejected]` | `ch02_nonregular_data_rejected.vera` | `check` | check-only | A data declaration may not recurse non-regularly; negative: `expected_error: E129` |
| `test_run[ch02_nonregular_data_rejected]` | `ch02_nonregular_data_rejected.vera` | `check` | check-only | A data declaration may not recurse non-regularly; negative: `expected_error: E129` |
| `test_verify[ch02_type_argument_count_rejected]` | `ch02_type_argument_count_rejected.vera` | `check` | check-only | A type written with the wrong number of type arguments is a checker error (#1732); negative: `expected_error: E133` |
| `test_run[ch02_type_argument_count_rejected]` | `ch02_type_argument_count_rejected.vera` | `check` | check-only | A type written with the wrong number of type arguments is a checker error (#1732); negative: `expected_error: E133` |
| `test_verify[ch03_result_reference_type]` | `ch03_result_reference_type.vera` | `check` | check-only | A result reference whose type is not the function's return type is a checker error (#1517); negative: `expected_error: E163` |
| `test_run[ch03_result_reference_type]` | `ch03_result_reference_type.vera` | `check` | check-only | A result reference whose type is not the function's return type is a checker error (#1517); negative: `expected_error: E163` |
| `test_run[ch03_slot_let_chains]` | `ch03_slot_let_chains.vera` | `verify` | verify-only | Deep let-chain slot indexing |
| `test_run[ch03_slot_noncommutative]` | `ch03_slot_noncommutative.vera` | `verify` | verify-only | Non-commutative slot indexing |
| `test_verify[ch03_typed_holes]` | `ch03_typed_holes.vera` | `check` | check-only | Typed holes |
| `test_run[ch03_typed_holes]` | `ch03_typed_holes.vera` | `check` | check-only | Typed holes |
| `test_verify[ch04_array_literal_element_type]` | `ch04_array_literal_element_type.vera` | `check` | check-only | An array literal element whose type is not the literal's element type is a checker error (#1584); negative: `expected_error: E162` |
| `test_run[ch04_array_literal_element_type]` | `ch04_array_literal_element_type.vera` | `check` | check-only | An array literal element whose type is not the literal's element type is a checker error (#1584); negative: `expected_error: E162` |
| `test_verify[ch04_array_literal_open_position]` | `ch04_array_literal_open_position.vera` | `check` | check-only | An array literal element that contradicts the type a later element gives an open position is a checker error (#1668); negative: `expected_error: E162` |
| `test_run[ch04_array_literal_open_position]` | `ch04_array_literal_open_position.vera` | `check` | check-only | An array literal element that contradicts the type a later element gives an open position is a checker error (#1668); negative: `expected_error: E162` |
| `test_verify[ch04_let_destructure_component_mismatch]` | `ch04_let_destructure_component_mismatch.vera` | `check` | check-only | A destructuring let's binding its component does not fit is a checker error (#1545); negative: `expected_error: E170` |
| `test_run[ch04_let_destructure_component_mismatch]` | `ch04_let_destructure_component_mismatch.vera` | `check` | check-only | A destructuring let's binding its component does not fit is a checker error (#1545); negative: `expected_error: E170` |
| `test_verify[ch04_let_unit_rejected]` | `ch04_let_unit_rejected.vera` | `check` | check-only | A let binding of the zero-size type Unit is a checker error (#1006); negative: `expected_error: E183` |
| `test_run[ch04_let_unit_rejected]` | `ch04_let_unit_rejected.vera` | `check` | check-only | A let binding of the zero-size type Unit is a checker error (#1006); negative: `expected_error: E183` |
| `test_verify[ch04_literal_above_i64]` | `ch04_literal_above_i64.vera` | `check` | check-only | An integer literal above i64 is out of range in a `@Nat` context (E149); negative: `expected_error: E149` |
| `test_run[ch04_literal_above_i64]` | `ch04_literal_above_i64.vera` | `check` | check-only | An integer literal above i64 is out of range in a `@Nat` context (E149); negative: `expected_error: E149` |
| `test_verify[ch04_match_nested_missing]` | `ch04_match_nested_missing.vera` | `check` | check-only | A case missing inside a nested constructor pattern is a checker error (#1697); negative: `expected_error: E311` |
| `test_run[ch04_match_nested_missing]` | `ch04_match_nested_missing.vera` | `check` | check-only | A case missing inside a nested constructor pattern is a checker error (#1697); negative: `expected_error: E311` |
| `test_run[ch04_nested_option_ctor]` | `ch04_nested_option_ctor.vera` | `verify` | verify-only | Nested same-ADT constructor sort selection (#918) |
| `test_verify[ch04_pattern_binder_narrower_row_rejected]` | `ch04_pattern_binder_narrower_row_rejected.vera` | `check` | check-only | A binding pattern at a function type with a narrower effect row than its value's is a checker error (#1896); negative: `expected_error: E314` |
| `test_run[ch04_pattern_binder_narrower_row_rejected]` | `ch04_pattern_binder_narrower_row_rejected.vera` | `check` | check-only | A binding pattern at a function type with a narrower effect row than its value's is a checker error (#1896); negative: `expected_error: E314` |
| `test_verify[ch04_pattern_binder_type_parameter_rejected]` | `ch04_pattern_binder_type_parameter_rejected.vera` | `check` | check-only | A binding pattern claiming a concrete type of a value typed by the function's own type parameter is a checker error (#1896); negative: `expected_error: E314` |
| `test_run[ch04_pattern_binder_type_parameter_rejected]` | `ch04_pattern_binder_type_parameter_rejected.vera` | `check` | check-only | A binding pattern claiming a concrete type of a value typed by the function's own type parameter is a checker error (#1896); negative: `expected_error: E314` |
| `test_verify[ch04_pattern_ctor_over_container_rejected]` | `ch04_pattern_ctor_over_container_rejected.vera` | `check` | check-only | A constructor pattern over a scrutinee whose type declares no such constructor is a checker error (#1315); negative: `expected_error: E314` |
| `test_run[ch04_pattern_ctor_over_container_rejected]` | `ch04_pattern_ctor_over_container_rejected.vera` | `check` | check-only | A constructor pattern over a scrutinee whose type declares no such constructor is a checker error (#1315); negative: `expected_error: E314` |
| `test_verify[ch04_pattern_head_over_type_parameter_rejected]` | `ch04_pattern_head_over_type_parameter_rejected.vera` | `check` | check-only | A constructor pattern over a value typed by the function's own type parameter is a checker error (#1896); negative: `expected_error: E314` |
| `test_run[ch04_pattern_head_over_type_parameter_rejected]` | `ch04_pattern_head_over_type_parameter_rejected.vera` | `check` | check-only | A constructor pattern over a value typed by the function's own type parameter is a checker error (#1896); negative: `expected_error: E314` |
| `test_verify[ch04_pattern_literal_type_rejected]` | `ch04_pattern_literal_type_rejected.vera` | `check` | check-only | A literal pattern whose type is not the scrutinee's is a checker error (#1320); negative: `expected_error: E314` |
| `test_run[ch04_pattern_literal_type_rejected]` | `ch04_pattern_literal_type_rejected.vera` | `check` | check-only | A literal pattern whose type is not the scrutinee's is a checker error (#1320); negative: `expected_error: E314` |
| `test_run[ch04_primitive_obligations]` | `ch04_primitive_obligations.vera` | `verify` | verify-only | Primitive operation safety obligations (#680) |
| `test_verify[ch05_apply_fn_arity]` | `ch05_apply_fn_arity.vera` | `check` | check-only | apply_fn arity is checked (#854); negative: `expected_error: E201` |
| `test_run[ch05_apply_fn_arity]` | `ch05_apply_fn_arity.vera` | `check` | check-only | apply_fn arity is checked (#854); negative: `expected_error: E201` |
| `test_run[ch05_apply_fn_typing]` | `ch05_apply_fn_typing.vera` | `verify` | verify-only | apply_fn typing as a checker special form (#854) |
| `test_verify[ch05_decreases_float_rejected]` | `ch05_decreases_float_rejected.vera` | `check` | check-only | A Float64 decreases measure has no well-founded ordering and is a checker error (#1172); negative: `expected_error: E127` |
| `test_run[ch05_decreases_float_rejected]` | `ch05_decreases_float_rejected.vera` | `check` | check-only | A Float64 decreases measure has no well-founded ordering and is a checker error (#1172); negative: `expected_error: E127` |
| `test_verify[ch05_generic_argument_parameter_row_rejected]` | `ch05_generic_argument_parameter_row_rejected.vera` | `check` | check-only | A generic call's argument whose function type takes a narrower effect row in a parameter is a checker error (#1896); negative: `expected_error: E202` |
| `test_run[ch05_generic_argument_parameter_row_rejected]` | `ch05_generic_argument_parameter_row_rejected.vera` | `check` | check-only | A generic call's argument whose function type takes a narrower effect row in a parameter is a checker error (#1896); negative: `expected_error: E202` |
| `test_verify[ch05_reserved_contextual_keyword_fn_rejected]` | `ch05_reserved_contextual_keyword_fn_rejected.vera` | `check` | check-only | A function named after a contextual grammar keyword is a checker error (#1296); negative: `expected_error: E153` |
| `test_run[ch05_reserved_contextual_keyword_fn_rejected]` | `ch05_reserved_contextual_keyword_fn_rejected.vera` | `check` | check-only | A function named after a contextual grammar keyword is a checker error (#1296); negative: `expected_error: E153` |
| `test_verify[ch05_reserved_fn_name_rejected]` | `ch05_reserved_fn_name_rejected.vera` | `check` | check-only | A function named after a reserved contract state form is a checker error (#1181); negative: `expected_error: E153` |
| `test_run[ch05_reserved_fn_name_rejected]` | `ch05_reserved_fn_name_rejected.vera` | `check` | check-only | A function named after a reserved contract state form is a checker error (#1181); negative: `expected_error: E153` |
| `test_verify[ch05_reserved_keyword_fn_rejected]` | `ch05_reserved_keyword_fn_rejected.vera` | `check` | check-only | A function named after a grammar keyword is a checker error (#1187); negative: `expected_error: E153` |
| `test_run[ch05_reserved_keyword_fn_rejected]` | `ch05_reserved_keyword_fn_rejected.vera` | `check` | check-only | A function named after a grammar keyword is a checker error (#1187); negative: `expected_error: E153` |
| `test_verify[ch05_reserved_resume_fn_rejected]` | `ch05_reserved_resume_fn_rejected.vera` | `check` | check-only | A function named after the handler-clause resume operator is a checker error; negative: `expected_error: E153` |
| `test_run[ch05_reserved_resume_fn_rejected]` | `ch05_reserved_resume_fn_rejected.vera` | `check` | check-only | A function named after the handler-clause resume operator is a checker error; negative: `expected_error: E153` |
| `test_verify[ch05_where_helper_duplicate_rejected]` | `ch05_where_helper_duplicate_rejected.vera` | `check` | check-only | Two `where` helpers of one name in one block are a checker error (#1433); negative: `expected_error: E184` |
| `test_run[ch05_where_helper_duplicate_rejected]` | `ch05_where_helper_duplicate_rejected.vera` | `check` | check-only | Two `where` helpers of one name in one block are a checker error (#1433); negative: `expected_error: E184` |
| `test_verify[ch05_where_helper_outer_slot_rejected]` | `ch05_where_helper_outer_slot_rejected.vera` | `check` | check-only | Reading the outer function's parameter slot in a where-helper body is a checker error (#969); negative: `expected_error: E130` |
| `test_run[ch05_where_helper_outer_slot_rejected]` | `ch05_where_helper_outer_slot_rejected.vera` | `check` | check-only | Reading the outer function's parameter slot in a where-helper body is a checker error (#969); negative: `expected_error: E130` |
| `test_verify[ch05_where_helper_sibling_call_rejected]` | `ch05_where_helper_sibling_call_rejected.vera` | `check` | check-only | A bare call to another declaration's where-helper is a checker error (#1307); negative: `expected_error: E178` |
| `test_run[ch05_where_helper_sibling_call_rejected]` | `ch05_where_helper_sibling_call_rejected.vera` | `check` | check-only | A bare call to another declaration's where-helper is a checker error (#1307); negative: `expected_error: E178` |
| `test_run[ch06_adt_sort_disambiguation]` | `ch06_adt_sort_disambiguation.vera` | `verify` | verify-only | ADT sort disambiguation (generic vs flat-ADT name collision) |
| `test_verify[ch06_quantifier_array_domain_rejected]` | `ch06_quantifier_array_domain_rejected.vera` | `check` | check-only | An array-typed quantifier domain is a check-time E128 (#1204); negative: `expected_error: E128` |
| `test_run[ch06_quantifier_array_domain_rejected]` | `ch06_quantifier_array_domain_rejected.vera` | `check` | check-only | An array-typed quantifier domain is a check-time E128 (#1204); negative: `expected_error: E128` |
| `test_verify[ch06_quantifier_predicate_signature]` | `ch06_quantifier_predicate_signature.vera` | `check` | check-only | A quantifier predicate whose parameter is a type parameter is a checker error (#1506); negative: `expected_error: E179` |
| `test_run[ch06_quantifier_predicate_signature]` | `ch06_quantifier_predicate_signature.vera` | `check` | check-only | A quantifier predicate whose parameter is a type parameter is a checker error (#1506); negative: `expected_error: E179` |
| `test_verify[ch07_bare_effect_op_rejected]` | `ch07_bare_effect_op_rejected.vera` | `check` | check-only | Bare (unqualified) effect-op call the WASM backend cannot route is a checker error; negative: `expected_error: E217` |
| `test_run[ch07_bare_effect_op_rejected]` | `ch07_bare_effect_op_rejected.vera` | `check` | check-only | Bare (unqualified) effect-op call the WASM backend cannot route is a checker error; negative: `expected_error: E217` |
| `test_verify[ch07_clause_param_type_rejected]` | `ch07_clause_param_type_rejected.vera` | `check` | check-only | A handler clause's parameter at a type the operation's value does not fit is a checker error (#1896); negative: `expected_error: E342` |
| `test_run[ch07_clause_param_type_rejected]` | `ch07_clause_param_type_rejected.vera` | `check` | check-only | A handler clause's parameter at a type the operation's value does not fit is a checker error (#1896); negative: `expected_error: E342` |
| `test_run[ch07_cross_module_contracts]` | `ch07_cross_module_contracts.vera` | `verify` | verify-only | Cross-module contract verification |
| `test_verify[ch07_cross_module_contracts_lib]` | `ch07_cross_module_contracts_lib.vera` | `check` | check-only | Cross-module contract library |
| `test_run[ch07_cross_module_contracts_lib]` | `ch07_cross_module_contracts_lib.vera` | `check` | check-only | Cross-module contract library |
| `test_verify[ch07_effect_row_unlowerable]` | `ch07_effect_row_unlowerable.vera` | `check` | check-only | An effect row naming a user-declared effect is a checker error (#1681); negative: `expected_error: E340` |
| `test_run[ch07_effect_row_unlowerable]` | `ch07_effect_row_unlowerable.vera` | `check` | check-only | An effect row naming a user-declared effect is a checker error (#1681); negative: `expected_error: E340` |
| `test_verify[ch07_generic_state_cell_nesting]` | `ch07_generic_state_cell_nesting.vera` | `check` | check-only | A clause-body State operation a type-parameter cell can shadow is a checker error (#1522); negative: `expected_error: E339` |
| `test_run[ch07_generic_state_cell_nesting]` | `ch07_generic_state_cell_nesting.vera` | `check` | check-only | A clause-body State operation a type-parameter cell can shadow is a checker error (#1522); negative: `expected_error: E339` |
| `test_verify[ch07_handler_effect_unlowerable]` | `ch07_handler_effect_unlowerable.vera` | `check` | check-only | A handler for an effect other than State or Exn is a checker error (#1597); negative: `expected_error: E340` |
| `test_run[ch07_handler_effect_unlowerable]` | `ch07_handler_effect_unlowerable.vera` | `check` | check-only | A handler for an effect other than State or Exn is a checker error (#1597); negative: `expected_error: E340` |
| `test_verify[ch07_handler_state_body_scope_rejected]` | `ch07_handler_state_body_scope_rejected.vera` | `check` | check-only | Reading handler state as a slot in the handled body is a checker error (#973); negative: `expected_error: E130` |
| `test_run[ch07_handler_state_body_scope_rejected]` | `ch07_handler_state_body_scope_rejected.vera` | `check` | check-only | Reading handler state as a slot in the handled body is a checker error (#973); negative: `expected_error: E130` |
| `test_verify[ch07_handler_state_type_mismatch_rejected]` | `ch07_handler_state_type_mismatch_rejected.vera` | `check` | check-only | Handler state diverging from the State<T> cell type is a checker error; negative: `expected_error: E336` |
| `test_run[ch07_handler_state_type_mismatch_rejected]` | `ch07_handler_state_type_mismatch_rejected.vera` | `check` | check-only | Handler state diverging from the State<T> cell type is a checker error; negative: `expected_error: E336` |
| `test_run[ch07_invisible_import_op_name_lib]` | `ch07_invisible_import_op_name_lib.vera` | `verify` | verify-only | Module with a private helper named like an effect op |
| `test_run[ch07_io_read_char]` | `ch07_io_read_char.vera` | `verify` | verify-only | IO.read_char operation (#618) |
| `test_run[ch07_io_read_line]` | `ch07_io_read_line.vera` | `verify` | verify-only | IO.read_line and the standard-input byte operations (#1731) |
| `test_run[ch07_io_sleep]` | `ch07_io_sleep.vera` | `verify` | verify-only | IO.sleep operation (#463) |
| `test_verify[ch07_old_outside_ensures_rejected]` | `ch07_old_outside_ensures_rejected.vera` | `check` | check-only | old() outside an ensures clause is rejected (#1173); negative: `expected_error: E174` |
| `test_run[ch07_old_outside_ensures_rejected]` | `ch07_old_outside_ensures_rejected.vera` | `check` | check-only | old() outside an ensures clause is rejected (#1173); negative: `expected_error: E174` |
| `test_verify[ch07_operation_outside_row]` | `ch07_operation_outside_row.vera` | `check` | check-only | An effect operation performed where the row in force does not name its effect is a checker error (#1702); negative: `expected_error: E125` |
| `test_run[ch07_operation_outside_row]` | `ch07_operation_outside_row.vera` | `check` | check-only | An effect operation performed where the row in force does not name its effect is a checker error (#1702); negative: `expected_error: E125` |
| `test_run[ch07_random_effect]` | `ch07_random_effect.vera` | `verify` | verify-only | Random effect (#465) |
| `test_verify[ch07_state_cell_unlowerable]` | `ch07_state_cell_unlowerable.vera` | `check` | check-only | A State cell whose value is a (ptr, len) pair is a checker error (#1512); negative: `expected_error: E340` |
| `test_run[ch07_state_cell_unlowerable]` | `ch07_state_cell_unlowerable.vera` | `check` | check-only | A State cell whose value is a (ptr, len) pair is a checker error (#1512); negative: `expected_error: E340` |
| `test_verify[ch07_state_unit_op_param_read_rejected]` | `ch07_state_unit_op_param_read_rejected.vera` | `check` | check-only | Reading a get clause's @Unit op parameter is a checker error (#1005); negative: `expected_error: E182` |
| `test_run[ch07_state_unit_op_param_read_rejected]` | `ch07_state_unit_op_param_read_rejected.vera` | `check` | check-only | Reading a get clause's @Unit op parameter is a checker error (#1005); negative: `expected_error: E182` |
| `test_verify[ch08_alias_shadows_prelude_adt_name]` | `ch08_alias_shadows_prelude_adt_name.vera` | `check` | check-only | A type alias may not take a prelude data type's name; negative: `expected_error: E158` |
| `test_run[ch08_alias_shadows_prelude_adt_name]` | `ch08_alias_shadows_prelude_adt_name.vera` | `check` | check-only | A type alias may not take a prelude data type's name; negative: `expected_error: E158` |
| `test_verify[ch08_ambiguous_import_adt_lib_bool]` | `ch08_ambiguous_import_adt_lib_bool.vera` | `check` | check-only | The sibling dependency exporting that same data name |
| `test_run[ch08_ambiguous_import_adt_lib_bool]` | `ch08_ambiguous_import_adt_lib_bool.vera` | `check` | check-only | The sibling dependency exporting that same data name |
| `test_verify[ch08_ambiguous_import_adt_lib_int]` | `ch08_ambiguous_import_adt_lib_int.vera` | `check` | check-only | Dependency exporting a data name a sibling also exports |
| `test_run[ch08_ambiguous_import_adt_lib_int]` | `ch08_ambiguous_import_adt_lib_int.vera` | `check` | check-only | Dependency exporting a data name a sibling also exports |
| `test_verify[ch08_ambiguous_import_adt_rejected]` | `ch08_ambiguous_import_adt_rejected.vera` | `check` | check-only | Two imports supplying one bare data name are refused; negative: `expected_error: E156` |
| `test_run[ch08_ambiguous_import_adt_rejected]` | `ch08_ambiguous_import_adt_rejected.vera` | `check` | check-only | Two imports supplying one bare data name are refused; negative: `expected_error: E156` |
| `test_verify[ch08_ambiguous_import_adt_swapped_rejected]` | `ch08_ambiguous_import_adt_swapped_rejected.vera` | `check` | check-only | The same data refusal with the imports written the other way; negative: `expected_error: E156` |
| `test_run[ch08_ambiguous_import_adt_swapped_rejected]` | `ch08_ambiguous_import_adt_swapped_rejected.vera` | `check` | check-only | The same data refusal with the imports written the other way; negative: `expected_error: E156` |
| `test_verify[ch08_ambiguous_import_lib_bool]` | `ch08_ambiguous_import_lib_bool.vera` | `check` | check-only | The sibling dependency exporting that same name |
| `test_run[ch08_ambiguous_import_lib_bool]` | `ch08_ambiguous_import_lib_bool.vera` | `check` | check-only | The sibling dependency exporting that same name |
| `test_verify[ch08_ambiguous_import_lib_int]` | `ch08_ambiguous_import_lib_int.vera` | `check` | check-only | Dependency exporting a name a sibling also exports |
| `test_run[ch08_ambiguous_import_lib_int]` | `ch08_ambiguous_import_lib_int.vera` | `check` | check-only | Dependency exporting a name a sibling also exports |
| `test_verify[ch08_ambiguous_import_rejected]` | `ch08_ambiguous_import_rejected.vera` | `check` | check-only | Two imports supplying one bare name are refused; negative: `expected_error: E155` |
| `test_run[ch08_ambiguous_import_rejected]` | `ch08_ambiguous_import_rejected.vera` | `check` | check-only | Two imports supplying one bare name are refused; negative: `expected_error: E155` |
| `test_verify[ch08_ambiguous_import_swapped_rejected]` | `ch08_ambiguous_import_swapped_rejected.vera` | `check` | check-only | The same refusal with the imports written the other way; negative: `expected_error: E155` |
| `test_run[ch08_ambiguous_import_swapped_rejected]` | `ch08_ambiguous_import_swapped_rejected.vera` | `check` | check-only | The same refusal with the imports written the other way; negative: `expected_error: E155` |
| `test_verify[ch08_builtin_adt_redefinition_rejected]` | `ch08_builtin_adt_redefinition_rejected.vera` | `check` | check-only | A data type may not redefine a special-cased built-in ADT; negative: `expected_error: E158` |
| `test_run[ch08_builtin_adt_redefinition_rejected]` | `ch08_builtin_adt_redefinition_rejected.vera` | `check` | check-only | A data type may not redefine a special-cased built-in ADT; negative: `expected_error: E158` |
| `test_verify[ch08_builtin_container_redefinition_rejected]` | `ch08_builtin_container_redefinition_rejected.vera` | `check` | check-only | A data type may not take a built-in container's name; negative: `expected_error: E158` |
| `test_run[ch08_builtin_container_redefinition_rejected]` | `ch08_builtin_container_redefinition_rejected.vera` | `check` | check-only | A data type may not take a built-in container's name; negative: `expected_error: E158` |
| `test_verify[ch08_builtin_ctor_redefinition_rejected]` | `ch08_builtin_ctor_redefinition_rejected.vera` | `check` | check-only | A constructor may not take a special-cased built-in ADT name; negative: `expected_error: E158` |
| `test_run[ch08_builtin_ctor_redefinition_rejected]` | `ch08_builtin_ctor_redefinition_rejected.vera` | `check` | check-only | A constructor may not take a special-cased built-in ADT name; negative: `expected_error: E158` |
| `test_verify[ch08_builtin_tuple_redefinition_rejected]` | `ch08_builtin_tuple_redefinition_rejected.vera` | `check` | check-only | A data type may not redefine the built-in Tuple carrier; negative: `expected_error: E158` |
| `test_run[ch08_builtin_tuple_redefinition_rejected]` | `ch08_builtin_tuple_redefinition_rejected.vera` | `check` | check-only | A data type may not redefine the built-in Tuple carrier; negative: `expected_error: E158` |
| `test_verify[ch08_circular_import]` | `ch08_circular_import.vera` | `check` | check-only | Circular import detection; negative: `expected_error: E011` |
| `test_run[ch08_circular_import]` | `ch08_circular_import.vera` | `check` | check-only | Circular import detection; negative: `expected_error: E011` |
| `test_verify[ch08_cross_module_generic_lib]` | `ch08_cross_module_generic_lib.vera` | `check` | check-only | Cross-module generic library |
| `test_run[ch08_cross_module_generic_lib]` | `ch08_cross_module_generic_lib.vera` | `check` | check-only | Cross-module generic library |
| `test_verify[ch08_module_generic_diamond_base]` | `ch08_module_generic_diamond_base.vera` | `check` | check-only | Shared base of the same-named-generic diamond |
| `test_run[ch08_module_generic_diamond_base]` | `ch08_module_generic_diamond_base.vera` | `check` | check-only | Shared base of the same-named-generic diamond |
| `test_run[ch08_module_generic_diamond_mid1]` | `ch08_module_generic_diamond_mid1.vera` | `verify` | verify-only | Private generic shadowing an imported same-named one |
| `test_run[ch08_module_generic_diamond_mid2]` | `ch08_module_generic_diamond_mid2.vera` | `verify` | verify-only | Bare call to a dependency's public generic |
| `test_verify[ch08_module_prelude_adt_contention_rejected]` | `ch08_module_prelude_adt_contention_rejected.vera` | `check` | check-only | A module data type named after a prelude one is refused at check; negative: `expected_error: E158` |
| `test_run[ch08_module_prelude_adt_contention_rejected]` | `ch08_module_prelude_adt_contention_rejected.vera` | `check` | check-only | A module data type named after a prelude one is refused at check; negative: `expected_error: E158` |
| `test_verify[ch08_module_prelude_adt_name]` | `ch08_module_prelude_adt_name.vera` | `check` | check-only | A module may not declare a data type named after a prelude one; negative: `expected_error: E158` |
| `test_run[ch08_module_prelude_adt_name]` | `ch08_module_prelude_adt_name.vera` | `check` | check-only | A module may not declare a data type named after a prelude one; negative: `expected_error: E158` |
| `test_verify[ch08_prelude_adt_name_alias]` | `ch08_prelude_adt_name_alias.vera` | `check` | check-only | A type alias may not reuse a prelude data type's name; negative: `expected_error: E158` |
| `test_run[ch08_prelude_adt_name_alias]` | `ch08_prelude_adt_name_alias.vera` | `check` | check-only | A type alias may not reuse a prelude data type's name; negative: `expected_error: E158` |
| `test_verify[ch08_reserved_vera_prefix_ability_rejected]` | `ch08_reserved_vera_prefix_ability_rejected.vera` | `check` | check-only | An ability name in the prelude's reserved Vera namespace is a checker error (#1260); negative: `expected_error: E154` |
| `test_run[ch08_reserved_vera_prefix_ability_rejected]` | `ch08_reserved_vera_prefix_ability_rejected.vera` | `check` | check-only | An ability name in the prelude's reserved Vera namespace is a checker error (#1260); negative: `expected_error: E154` |
| `test_verify[ch08_reserved_vera_prefix_binder_rejected]` | `ch08_reserved_vera_prefix_binder_rejected.vera` | `check` | check-only | A type parameter bound in the prelude's reserved Vera namespace is a checker error (#1221 review); negative: `expected_error: E154` |
| `test_run[ch08_reserved_vera_prefix_binder_rejected]` | `ch08_reserved_vera_prefix_binder_rejected.vera` | `check` | check-only | A type parameter bound in the prelude's reserved Vera namespace is a checker error (#1221 review); negative: `expected_error: E154` |
| `test_verify[ch08_reserved_vera_prefix_constructor_rejected]` | `ch08_reserved_vera_prefix_constructor_rejected.vera` | `check` | check-only | A constructor name in the prelude's reserved Vera namespace is a checker error (#1260); negative: `expected_error: E154` |
| `test_run[ch08_reserved_vera_prefix_constructor_rejected]` | `ch08_reserved_vera_prefix_constructor_rejected.vera` | `check` | check-only | A constructor name in the prelude's reserved Vera namespace is a checker error (#1260); negative: `expected_error: E154` |
| `test_verify[ch08_reserved_vera_prefix_effect_rejected]` | `ch08_reserved_vera_prefix_effect_rejected.vera` | `check` | check-only | An effect name in the prelude's reserved Vera namespace is a checker error (#1260); negative: `expected_error: E154` |
| `test_run[ch08_reserved_vera_prefix_effect_rejected]` | `ch08_reserved_vera_prefix_effect_rejected.vera` | `check` | check-only | An effect name in the prelude's reserved Vera namespace is a checker error (#1260); negative: `expected_error: E154` |
| `test_verify[ch08_reserved_vera_prefix_reference_rejected]` | `ch08_reserved_vera_prefix_reference_rejected.vera` | `check` | check-only | A type reference into the prelude's reserved Vera namespace is a checker error (#1221); negative: `expected_error: E154` |
| `test_run[ch08_reserved_vera_prefix_reference_rejected]` | `ch08_reserved_vera_prefix_reference_rejected.vera` | `check` | check-only | A type reference into the prelude's reserved Vera namespace is a checker error (#1221); negative: `expected_error: E154` |
| `test_verify[ch08_reserved_vera_prefix_rejected]` | `ch08_reserved_vera_prefix_rejected.vera` | `check` | check-only | A type name in the prelude's reserved Vera namespace is a checker error (#1184 review); negative: `expected_error: E154` |
| `test_run[ch08_reserved_vera_prefix_rejected]` | `ch08_reserved_vera_prefix_rejected.vera` | `check` | check-only | A type name in the prelude's reserved Vera namespace is a checker error (#1184 review); negative: `expected_error: E154` |
| `test_verify[ch08_sibling_ctor_collision_rejected]` | `ch08_sibling_ctor_collision_rejected.vera` | `check` | check-only | Two data declarations in one namespace may not share a constructor name; negative: `expected_error: E159` |
| `test_run[ch08_sibling_ctor_collision_rejected]` | `ch08_sibling_ctor_collision_rejected.vera` | `check` | check-only | Two data declarations in one namespace may not share a constructor name; negative: `expected_error: E159` |
| `test_run[ch08_state_alias_module_table_lib]` | `ch08_state_alias_module_table_lib.vera` | `verify` | verify-only | Same-name alias library (Count = Nat) |
| `test_run[ch08_state_alias_per_module_lib]` | `ch08_state_alias_per_module_lib.vera` | `verify` | verify-only | Per-module alias table library (private Hid<T> = T) |
| `test_verify[ch08_transitive_module_import_base]` | `ch08_transitive_module_import_base.vera` | `check` | check-only | Transitive import chain — base module |
| `test_run[ch08_transitive_module_import_base]` | `ch08_transitive_module_import_base.vera` | `check` | check-only | Transitive import chain — base module |
| `test_run[ch08_transitive_module_import_mid]` | `ch08_transitive_module_import_mid.vera` | `verify` | verify-only | Transitive import chain — middle module |
| `test_verify[ch08_visibility_private]` | `ch08_visibility_private.vera` | `check` | check-only | Private declarations are not importable; negative: `expected_error: E150` |
| `test_run[ch08_visibility_private]` | `ch08_visibility_private.vera` | `check` | check-only | Private declarations are not importable; negative: `expected_error: E150` |
| `test_verify[ch08_xmod_widen_lib]` | `ch08_xmod_widen_lib.vera` | `check` | check-only | Cross-module @Nat -> @Int widening library |
| `test_run[ch08_xmod_widen_lib]` | `ch08_xmod_widen_lib.vera` | `check` | check-only | Cross-module @Nat -> @Int widening library |
| `test_verify[ch09_ability_operation_call]` | `ch09_ability_operation_call.vera` | `check` | check-only | A call to an operation of a user-declared ability is a checker error (#1499); negative: `expected_error: E340` |
| `test_run[ch09_ability_operation_call]` | `ch09_ability_operation_call.vera` | `check` | check-only | A call to an operation of a user-declared ability is a checker error (#1499); negative: `expected_error: E340` |
| `test_verify[ch09_builtin_effect_redefinition_rejected]` | `ch09_builtin_effect_redefinition_rejected.vera` | `check` | check-only | Redeclaring a built-in effect is a checker error; negative: `expected_error: E152` |
| `test_run[ch09_builtin_effect_redefinition_rejected]` | `ch09_builtin_effect_redefinition_rejected.vera` | `check` | check-only | Redeclaring a built-in effect is a checker error; negative: `expected_error: E152` |
| `test_verify[ch09_builtin_redefinition]` | `ch09_builtin_redefinition.vera` | `check` | check-only | Redefining a built-in is a checker error; negative: `expected_error: E151` |
| `test_run[ch09_builtin_redefinition]` | `ch09_builtin_redefinition.vera` | `check` | check-only | Redefining a built-in is a checker error; negative: `expected_error: E151` |
| `test_verify[ch09_eq_non_derivable_rejected]` | `ch09_eq_non_derivable_rejected.vera` | `check` | check-only | == / Eq on a non-Eq-derivable type is a checker error; negative: `expected_error: E243` |
| `test_run[ch09_eq_non_derivable_rejected]` | `ch09_eq_non_derivable_rejected.vera` | `check` | check-only | == / Eq on a non-Eq-derivable type is a checker error; negative: `expected_error: E243` |
| `test_verify[ch09_hash_without_ability_rejected]` | `ch09_hash_without_ability_rejected.vera` | `check` | check-only | hash of a type that does not satisfy Hash is a checker error (#1732); negative: `expected_error: E244` |
| `test_run[ch09_hash_without_ability_rejected]` | `ch09_hash_without_ability_rejected.vera` | `check` | check-only | hash of a type that does not satisfy Hash is a checker error (#1732); negative: `expected_error: E244` |
| `test_verify[ch09_http]` | `ch09_http.vera` | `check` | check-only | Http effect (get, post, composition with Json) |
| `test_run[ch09_http]` | `ch09_http.vera` | `check` | check-only | Http effect (get, post, composition with Json) |
| `test_run[ch09_http_server]` | `ch09_http_server.vera` | `verify` | verify-only | HttpServer effect (Request/Response handling, State composition) |
| `test_verify[ch09_inference]` | `ch09_inference.vera` | `check` | check-only | Inference effect (complete, Result return type, composition with IO) |
| `test_run[ch09_inference]` | `ch09_inference.vera` | `check` | check-only | Inference effect (complete, Result return type, composition with IO) |
| `test_run[ch09_invisible_import_ability_op_lib]` | `ch09_invisible_import_ability_op_lib.vera` | `verify` | verify-only | Module with a private helper named after an ability op |
| `test_verify[ch09_map_key_type_rejected]` | `ch09_map_key_type_rejected.vera` | `check` | check-only | A Map key of a type no map is keyed by is a checker error (#1732); negative: `expected_error: E135` |
| `test_run[ch09_map_key_type_rejected]` | `ch09_map_key_type_rejected.vera` | `check` | check-only | A Map key of a type no map is keyed by is a checker error (#1732); negative: `expected_error: E135` |
| `test_run[ch09_math_builtins]` | `ch09_math_builtins.vera` | `verify` | verify-only | Math built-ins: log, trig, constants, utilities (#467) |
| `test_run[ch09_nested_helper_family_op_name_lib]` | `ch09_nested_helper_family_op_name_lib.vera` | `verify` | verify-only | Module with a private op-named helper, for the family shape |
| `test_verify[ch09_ord_adt_rejected]` | `ch09_ord_adt_rejected.vera` | `check` | check-only | compare / Ord on a user ADT is a checker error; negative: `expected_error: E242` |
| `test_run[ch09_ord_adt_rejected]` | `ch09_ord_adt_rejected.vera` | `check` | check-only | compare / Ord on a user ADT is a checker error; negative: `expected_error: E242` |
| `test_verify[ch09_sql_injection_rejected]` | `ch09_sql_injection_rejected.vera` | `check` | check-only | Non-literal SQL argument is a checker error (SQL injection prevention); negative: `expected_error: E207` |
| `test_run[ch09_sql_injection_rejected]` | `ch09_sql_injection_rejected.vera` | `check` | check-only | Non-literal SQL argument is a checker error (SQL injection prevention); negative: `expected_error: E207` |
| `test_verify[ch09_sql_numbered_placeholder_rejected]` | `ch09_sql_numbered_placeholder_rejected.vera` | `check` | check-only | Numbered/named SQL placeholder is a checker error (anonymous ? only); negative: `expected_error: E209` |
| `test_run[ch09_sql_numbered_placeholder_rejected]` | `ch09_sql_numbered_placeholder_rejected.vera` | `check` | check-only | Numbered/named SQL placeholder is a checker error (anonymous ? only); negative: `expected_error: E209` |
| `test_verify[ch09_sql_placeholder_let_mismatch_rejected]` | `ch09_sql_placeholder_let_mismatch_rejected.vera` | `check` | check-only | SQL placeholder / parameter count mismatch through a let binding is a checker error; negative: `expected_error: E208` |
| `test_run[ch09_sql_placeholder_let_mismatch_rejected]` | `ch09_sql_placeholder_let_mismatch_rejected.vera` | `check` | check-only | SQL placeholder / parameter count mismatch through a let binding is a checker error; negative: `expected_error: E208` |
| `test_verify[ch09_sql_placeholder_mismatch_rejected]` | `ch09_sql_placeholder_mismatch_rejected.vera` | `check` | check-only | SQL placeholder / parameter count mismatch is a checker error; negative: `expected_error: E208` |
| `test_run[ch09_sql_placeholder_mismatch_rejected]` | `ch09_sql_placeholder_mismatch_rejected.vera` | `check` | check-only | SQL placeholder / parameter count mismatch is a checker error; negative: `expected_error: E208` |
<!-- render_status:end skipped-tests -->

To run the environment-gated programs locally: set `VERA_ANTHROPIC_API_KEY` (or another provider key) and ensure outbound HTTP is available, then `vera run tests/conformance/ch09_http.vera` / `vera run tests/conformance/ch09_inference.vera`.

### Directory structure

```text
tests/conformance/
├── manifest.json              # Machine-readable test metadata
├── ch01_int_literals.vera     # Chapter 1: Integer literals
├── ch01_float_literals.vera   # Chapter 1: Float64 literals
├── ch01_string_escapes.vera   # Chapter 1: String escape sequences
├── ...                        # one program per feature, organised by spec chapter
├── ch07_state_handler.vera    # Chapter 7: State<T> effect handler
├── ch07_exn_handler.vera      # Chapter 7: Exn<E> effect handler
├── ch09_numeric_builtins.vera # Chapter 9: Numeric built-in functions
├── ch09_type_conversions.vera # Chapter 9: Numeric type conversions
├── ch09_markdown.vera         # Chapter 9: Markdown standard library
├── ch09_regex.vera            # Chapter 9: Regular expression matching
├── ch09_decimal.vera          # Chapter 9: Decimal type operations
├── ch09_json.vera             # Chapter 9: JSON standard library
├── ch09_http.vera             # Chapter 9: Http effect (check level)
└── ch09_float_predicates.vera # Chapter 9: Float64 predicates and constants
```

### Manifest

`manifest.json` maps each program to its spec chapter, test level, and feature tags:

```json
{
  "id": "ch04_arithmetic",
  "file": "ch04_arithmetic.vera",
  "chapter": 4,
  "title": "Arithmetic operators",
  "level": "run",
  "spec_ref": "Section 4.1",
  "expected_stdout": "add 15\nsub 5\nmul 50\ndiv 2\nmod 1\nneg -42\n",
  "expected_exit": 0,
  "features": ["add", "sub", "mul", "div", "mod", "unary_neg"]
}
```

The manifest is the machine-readable feature inventory: an agent can query it to find which features exist and where they are tested.

A run-level entry also declares what its run does, and the run stage holds the program to it: `expected_exit` is the exit status of `vera run <file>`, and `expected_stdout` is everything the run writes to stdout, exactly, as a JSON string (above, every line the program prints, each ended by a newline).  An exit status of 0 is not a pass on its own: a program that prints the wrong value, or nothing, exits 0 too, and so does a self-checking `main` that returns its failure code, which `vera run` prints rather than exits with.  A program whose output is not a function of its source carries `"nondeterministic_stdout": "<reason>"` in place of `expected_stdout`, as `ch07_io_time_stderr` does because it prints the wall clock; the reason is required, never a bare flag, and the exit status is still compared.  No entry carries both, and no entry below the run level carries any of the three, which `test_every_run_level_entry_declares_its_run` enforces.  `scripts/conformance_golden.py` holds the rule, and `tests/test_conformance.py` and `scripts/check_conformance.py` both use it, so the two cannot disagree.  The run reads an empty stdin and gets the inherited environment less the variables that change what a program does (`VERA_DB_URL` and the provider keys, the list `scripts/check_examples_run.py` keeps); `VERA_EAGER_GC` passes through, so the eager-GC lane holds every program to the same output.  The suite runs `vera run` in process, into a stream that writes as a process's stdout does, so stdout is compared as the bytes a pipe from `vera` carries: the program's own bytes on every platform (spec §9.5.1), with no newline translated.  A run still going after its budget (`RUN_TIMEOUT_SECONDS`) ends the worker that holds it, with its traceback in the log, and pytest-xdist reports the test it was running; `scripts/check_conformance.py` runs each program as a process and stops one past the same budget as a mismatch naming the program, so neither stalls the job.  A value is pinned from what the program prints today only once it has been checked against the program's source, since a wrong output pinned is a wrong output enforced.

A negative entry (`expected_error`) is declared at `check`, and `expected_error_stage` names the stage it fails at: `parse` for a program the parser refuses (a lexical or syntax error, as `ch01_whitespace_nbsp_rejected` is refused with E006), `check` (the default) for one the checker refuses, or `compile` for one the checker accepts and code generation refuses.  A parse-stage entry is held to its code by the parse and transform alone (`vera ast --json` in `scripts/check_conformance.py`); a check- or compile-stage entry must parse, so a program the parser refuses is declared at `parse`.  A sweep that enumerates the conformance programs and parses, checks, formats or compiles what it finds leaves the parse-stage entries out by reading the manifest, never by name: a test takes its list through `parseable` in `tests/corpus_helpers.py`, and a script through `unparsed_programs` in `scripts/conformance_golden.py`, which `parseable` reads; `test_parse` and `test_format_idempotent` skip such an entry.  The negatives the parser accepts stay in every sweep.  `tests/test_corpus_sweeps_parse.py` finds every file in `tests/` and `scripts/` that enumerates the conformance programs and requires each to take its list that way, or to be named in its `NOT_HELD` with the reason it needs no hold (it parses nothing, or reads only entries no parse-stage negative is among), and reads every corpus list a held suite module builds for a program refused at parse.

### Running the conformance suite

```bash
# Via pytest (parametrized: five stages for each manifest entry)
pytest tests/test_conformance.py -v

# Via standalone script (each program as a process)
python scripts/check_conformance.py
```

The pytest runner (`test_conformance.py`) parametrizes over every manifest entry and runs five checks per program, in process: parse, check, verify, run, and format idempotency.  The programs its `CLI_SMOKE` names also run through `python -m vera.cli` as a process, and each command's exit status and output is held to the in-process CLI's, byte for byte.

### Adding a conformance test

1. Write a `.vera` program in `tests/conformance/` following the naming convention `chNN_feature_name.vera`
2. Include a header comment indicating the spec chapter and what the program tests
3. Ensure the program has a `main` function (for `run`-level tests)
4. Format it: `vera fmt --write tests/conformance/your_file.vera`
5. Add an entry to `manifest.json` with the appropriate level and feature tags; a `run`-level entry also gets `expected_stdout`, what `vera run` prints, checked against the program rather than copied unread, and `expected_exit`, or a `nondeterministic_stdout` reason in place of `expected_stdout` (see [Manifest](#manifest))
6. Run `python scripts/check_conformance.py` to validate

When implementing a new language feature, write the conformance program *first*: test-driven development against the spec.

## Compiler Code Coverage

Coverage by module, measured by `pytest --cov=vera`.  A test's child Python processes count too: `pyproject.toml`'s `[tool.coverage.run]` sets `patch = ["subprocess"]`, so coverage.py starts itself in each child, and the CLI smoke's `python -m vera.cli` and the other processes a test starts on this checkout's compiler add what they run to the total.  A child that runs another tree's compiler, as the scratch copy `tests/test_field_layout_one_source_1466.py` builds does, adds nothing.

| Module | Stmts | Miss | Coverage |
|--------|------:|-----:|---------:|
| `wasm/` | 12,559 | 467 | 96% |
| `checker/` | 4,907 | 121 | 98% |
| `codegen/` | 4,447 | 212 | 95% |
| `verifier.py` | 4,364 | 185 | 96% |
| `smt.py` | 1,753 | 59 | 97% |
| `runtime/` | 1,574 | 48 | 97% |
| `obligations/` | 1,357 | 27 | 98% |
| `cli.py` | 1,003 | 22 | 98% |
| `formatter.py` | 922 | 23 | 98% |
| `typed.py` | 829 | 25 | 97% |
| `tester.py` | 795 | 13 | 98% |
| `transform.py` | 708 | 21 | 97% |
| `lsp/` | 690 | 18 | 97% |
| `monomorphize.py` | 563 | 23 | 96% |
| `types.py` | 560 | 21 | 96% |
| `ast.py` | 446 | 1 | 100% |
| `markdown.py` | 438 | 3 | 99% |
| `binding.py` | 435 | 5 | 99% |
| `narrowing.py` | 404 | 23 | 94% |
| `naming.py` | 397 | 10 | 97% |
| `reconcile.py` | 342 | 5 | 99% |
| `errors.py` | 285 | 2 | 99% |
| `environment.py` | 273 | 6 | 98% |
| `fold.py` | 224 | 7 | 97% |
| `builtins.py` | 216 | 2 | 99% |
| `trap_registry.py` | 200 | 9 | 96% |
| `callgraph.py` | 195 | 2 | 99% |
| `regularity.py` | 185 | 10 | 95% |
| The other 22 modules and packages | 1,490 | 41 | 97% |
| **Total** | **42,561** | **1,411** | **97%** |

Measured by the coverage job on `main` at 559ca8fb.  The lowest-coverage files of any size are in `wasm/`: `inference.py` at 81% (deep type-dispatch branches for specific built-in return types), `calls.py` at 88%, `calls_containers.py` at 88% and `data.py` at 88%.

## Contract Verification Coverage

Vera's verifier classifies each contract into one of three tiers. **Tier 1** contracts are proved statically by Z3; the non-trivial runtime check is still emitted as a defensive backstop wherever code generation can express it (code generation is tier-agnostic, spec §11.8), so a Tier 1 proof means the guard provably never fires, not that it is absent. **Tier 3** contracts cannot be decided by the SMT solver, so their runtime check is the only line of defence. The verifier never rejects a valid program; it warns when a contract drops to Tier 3.

Across the example programs (the sums of `vera verify --json`'s `verification` block over `examples/*.vera`):

These totals are measured at the default per-query Z3 budget of 10,000 ms, with `VERA_Z3_TIMEOUT_MS` unset and no `--timeout-ms` flag. The budget is part of the measurement: an obligation whose proof lands near it is Tier 1 on a fast host and Tier 3 on a slow one, so a re-derived total that disagrees with the figures below should be checked against the budget before it is treated as drift.

| Metric | Value |
|--------|-------|
| **Tier 1 (static)** | 478 obligations, proved automatically by Z3 |
| **Tier 3 (runtime)** | 105 obligations, checked at runtime |
| **Total** | 583 obligations (82.0% static; the summary's `total` field equals `tier1_verified + tier3_runtime`, derived from the reified obligation stream) |

Measured at 9d71d17e.  A few built-in-heavy examples hold most of the Tier 3 population (`life.vera` 15, `maximum_syntax.vera` 13, `ephemeris.vera` 13, `collections.vera` 8, `array_utilities.vera` 7), with a long tail of one to five per example across nineteen more.  The recurring reasons are postconditions over collection, string and HTML built-in pipelines outside the decidable fragment, `decreases` metrics the fragment cannot express, `old`/`new` state modelling (not implemented), and generic type parameters without a Z3 sort.

The Tier 1 fragment covers integer and Boolean arithmetic, comparisons, if/else, let bindings, match expressions, ADT constructors, function calls (modular postcondition), `array_length`, and `decreases` clauses (self-recursive, mutual recursion through where-blocks, Nat and structural ADT measures).

## Language Feature Coverage

How Vera language features (by spec chapter) map to test files and example programs:

| Spec chapter | Feature | Test files | Conformance | Examples |
|-------------|---------|-----------|-------------|----------|
| Ch 1: Lexical | Literals (Int, Float64, Bool, Byte, String) | test_ast, test_codegen_* | ch01_int_literals, ch01_float_literals, ch01_bool_literals, ch01_byte_literals | most examples |
| Ch 1: Lexical | String escape sequences (`\n`, `\t`, `\\`, `\"`, `\r`, `\0`, `\u{XXXX}`) | test_ast, test_codegen_* | ch01_string_escapes | io_operations, file_io |
| Ch 1: Lexical | Comments | test_parser | ch01_comments | none |
| Ch 2: Types | Int, Nat, Bool, String, Float64, Byte, Unit | test_codegen_*, test_checker_* | ch02_builtin_types | most examples |
| Ch 2: Types | ADTs (algebraic data types), Option, Result | test_codegen_*, test_checker_* | ch02_adt_basic, ch02_adt_recursive, ch02_option_result | pattern_matching, list_ops |
| Ch 2: Types | Refinement types | test_codegen_*, test_verifier_* | ch02_refinement_types | refinement_types, safe_divide |
| Ch 2: Types | Generics (`forall<T>`) | test_codegen_monomorphize, test_checker_* | ch02_generics | generics |
| Ch 3: Slots | `@T.n` references, De Bruijn indexing | test_checker_*, test_codegen_* | ch03_slot_basic, ch03_slot_indexing, ch03_slot_result | every example |
| Ch 4: Expressions | Arithmetic, comparison, boolean, unary ops | test_codegen_*, test_checker_* | ch04_arithmetic, ch04_comparison, ch04_boolean_ops, ch04_int_overflow | factorial, absolute_value |
| Ch 4: Expressions | If/else, let, match, pipe operator | test_codegen_*, test_checker_* | ch04_if_else, ch04_let_binding, ch04_match_basic, ch04_match_nested, ch04_pipe_operator | pattern_matching |
| Ch 4: Expressions | String and array builtins | test_codegen_* | ch04_string_builtins, ch04_array_ops | string_ops |
| Ch 5: Functions | Declarations, recursion, mutual recursion | test_codegen_*, test_checker_* | ch05_basic_function, ch05_recursion, ch05_mutual_recursion | factorial, mutual_recursion |
| Ch 5: Functions | Closures, higher-order functions | test_codegen_closures | ch05_closures | closures |
| Ch 5: Functions | Visibility (`public`/`private`) | test_checker_* | ch05_visibility | modules |
| Ch 6: Contracts | Preconditions (`requires`) | test_codegen_contracts, test_verifier_* | ch06_requires | safe_divide |
| Ch 6: Contracts | Postconditions (`ensures`) | test_codegen_contracts, test_verifier_* | ch06_ensures | absolute_value |
| Ch 6: Contracts | Decreases clauses, assert/assume | test_verifier_*, test_codegen_* | ch06_decreases, ch06_assert_assume | factorial |
| Ch 6: Contracts | Quantifiers (forall, exists) | test_codegen_*, test_verifier_* | ch06_quantifiers | quantifiers |
| Ch 7: Effects | Pure, IO, State\<T\> | test_codegen_*, test_checker_* | ch07_pure, ch07_io, ch07_state_handler | hello_world, increment, io_operations, file_io |
| Ch 7: Effects | Effect handlers (State\<T\>, Exn\<E\>) | test_codegen_*, test_checker_* | ch07_state_handler, ch07_exn_handler | effect_handler |
| Ch 9: Stdlib | Numeric builtins (abs, min, max, floor, ceil, round, sqrt, pow) | test_codegen_*, test_checker_* | ch09_numeric_builtins | none |
| Ch 9: Stdlib | Unicode in the text functions: case, classes, white space, grapheme clusters (§9.6.22) | test_unicode_text_509, test_unicode_tables_509 | ch09_unicode_text, ch09_string_char_utilities | string_utilities |
| Ch 9: Stdlib | Type conversions (int_to_float, float_to_int, nat_to_int, int_to_nat, byte_to_int, int_to_byte) | test_codegen_*, test_checker_* | ch09_type_conversions | none |
| Ch 9: Stdlib | Float64 predicates (float_is_nan, float_is_infinite, nan, infinity) | test_codegen_*, test_checker_* | ch09_float_predicates | none |
| Ch 7: Effects | Effect subtyping (§7.8), call-site checking | test_types, test_checker_* | none | none |
| Ch 2: Types | Bidirectional type checking (local inference) | test_checker_* | none | none |
| Ch 4: Expressions | Nested constructor patterns in match | test_codegen_* | ch04_match_nested | pattern_matching |
| Ch 8: Modules | Imports, cross-module typing and codegen | test_codegen_modules, test_resolver | none | modules |
| Ch 11: Compilation | Every declaration under its link name: two modules' same-named declarations compile apart | test_resolver_1694, test_codegen_modules | none | none |
| Ch 9: Stdlib | Markdown (md_parse, md_render, md_has_heading, md_has_code_block, md_extract_code_blocks) | test_codegen_*, test_markdown_in_module_1731, test_markdown_round_trip_1731 | ch09_markdown | markdown |
| Ch 9: Stdlib | Regex (regex_match, regex_find, regex_find_all, regex_replace) | test_codegen_*, test_checker_* | ch09_regex | regex |
| Ch 9: Stdlib | Map, Set, Decimal collections | test_codegen_*, test_checker_*, test_decimal_in_module_1731 | ch09_map, ch09_set, ch09_decimal, ch09_decimal_generics | collections |
| Ch 9: Stdlib | Json (json_parse, json_stringify, json_get, json_array_get, json_array_length, json_keys, json_has_field, json_type) | test_codegen_*, test_checker_* | ch09_json | json |
| Ch 9: Stdlib | Html (html_parse, html_to_string, html_query, html_text, html_attr) | test_codegen_*, test_checker_*, test_html_in_module_1731, test_html_parse_in_module_1731 | ch09_html | html |
| Ch 9: Stdlib | Http effect (Http.get, Http.post) | test_codegen_*, test_checker_* | ch09_http | http |
| Ch 9: Stdlib | Async/Future\<T\> effect (async, await, #841 concurrency) | test_checker_effects, test_codegen_effects | ch09_async | none |
| Ch 7: Effects | HttpServer marker effect, `vera serve` (§7.7.5) | test_serve, test_checker_effects | ch09_http_server | http_server |
| Ch 11: Compilation | Contract-driven testing (Z3 input gen + WASM execution) | test_tester, test_tester_distrust, test_distrust_corpus, test_cli | none | safe_divide, factorial |
| Ch 12: Runtime | Browser runtime parity (JS host bindings match Python) | test_browser | none | none |
| Ch 13: WASI | WASI Preview 2 target (component emission, wasip2 host runner, dual-target differential); `--world server` wasi:http components (§13.7) | test_wasi_target | run-level suite via the dual-target differential | none |

## Test Helpers

`tests/pipeline.py` is the suite's one driver for the compiler pipeline.  It has one function per stage (`parse`, `check`, `verify`, `compile`, `run` and `contract_test`), each of which runs the stages before it in process, wired as the CLI wires them, and returns the stage's result: `ok`, the diagnostics in the order the CLI reports them, the artefact the stage made, and `envelope()`, the object `vera <stage> --json` prints.  A stage takes source text or a path, and a path's imports resolve from its directory, as the CLI resolves them.  Reading an artefact a stage did not make raises what stopped it: the parse error, the trap, or `StageFailed` naming the errors of the stage that refused the program.  `cli()` runs `vera.cli.main` in process for a test that crosses the CLI.  `tests/checker_helpers.py`, `tests/verifier_helpers.py`, `tests/codegen_helpers.py` and `tests/module_fixture_helpers.py` are layers over it.  Every stage after the check runs on a program the check accepts, with the checker's tables, as the commands do.  `verify` is the verification stage, as `vera verify --no-reconcile` runs it; `verify(..., reconcile=True)` also compiles the program and joins its records with the module's checks, as `vera verify` does by default, and its diagnostics and envelope are that command's.  `checks` reads the runtime checks a compiled module holds from its record, `CompileResult.emitted_checks`, by trap kind, emitter, obligation, function, path or prelude, which is how a test asks whether a module holds a check; the WAT text answers how a check is rendered, and `scripts/check_record_assertions.py` fails a test that asks the text what the record answers.  `tests/test_pipeline.py` holds `check`, `verify` in both modes and `compile` to their commands over the whole corpus, `run` over every conformance program whose run is pinned and over programs that trap or exit through `IO.exit`, `compile` also over a program that compiles to no export, and `contract_test` over three examples, and `scripts/check_test_drivers.py` fails a test helper that drives a stage itself ([Test Fixture Conventions](#test-fixture-conventions)).

A test module's other helpers are its own rather than shared through `conftest.py`.  `conftest.py` holds four autouse fixtures and three hooks of its own.  Three fixtures are session-scoped: the scrub of an inherited `VERA_Z3_TIMEOUT_MS`, so a tier assertion that names no budget of its own measures the default (an explicit `timeout_ms=` still outranks the environment); the scrub of every inherited `GIT_*` variable, so a test's git never reaches the repository being committed ([A test's git must not reach the repository being committed](#a-tests-git-must-not-reach-the-repository-being-committed)); and the opt-in JS coverage directory.  The fourth, `_marked_budget`, runs a test under the budget its `budget` or `stress` marker names.  `pytest_configure` hands the watchdog its stderr and installs `tests/z3_finalizers.py`, which holds a Z3 object's finalizer when the garbage collector runs it on a thread other than the test's, since a Z3 context is not thread-safe (#1673).  `pytest_runtest_teardown`, once a test's fixtures and their patches are undone, runs those held finalizers on the test's thread and empties `vera.disclosure`'s manifest cache, whose key covers a manifest's inputs but not a compiler a test has patched (#1665).  `pytest_terminal_summary` sums the counts `test_distrust_corpus.py` records into a single session line.  It loads two plugins: `tests/shard.py`, and `tests/memory.py` ([A test process keeps a bounded number of results](#a-test-process-keeps-a-bounded-number-of-results)).

Three groups of test files share helpers through a module of their own: the `test_checker_*.py` files import theirs from `tests/checker_helpers.py`; the `test_codegen_*.py` feature files import theirs, with the `_INLINE_BUILTIN_NAMES` fixture constant, from `tests/codegen_helpers.py`; and the `test_verifier_*.py` theme files import theirs, with the `EXAMPLES_DIR` / `ALL_EXAMPLES` corpus constants and the `_MK` source template, from `tests/verifier_helpers.py`.  `tests/json_spec_oracle.py` is not a shared helper but an oracle: spec §9.7.1's rules written in Python from the specification's text, which `tests/test_json_in_module_1731.py` holds the in-module `json_parse` and `json_stringify` to, `tests/md_spec_oracle.py` is spec §9.7.3's, which `tests/test_markdown_in_module_1731.py` holds the five in-module Markdown functions to and `tests/test_markdown_round_trip_1731.py` holds the rendering of built blocks to, `tests/html_spec_oracle.py` is spec §9.7.4's, which `tests/test_html_in_module_1731.py` holds the three in-module HTML readers to, and `tests/unicode_spec_oracle.py` is spec §9.6.14's and §9.6.22's, which `tests/test_unicode_text_509.py` holds the functions of `vera/library/unicode.vera` to, over the property values `scripts/unicode_tables.py` pins.  `tests/fixtures/unicode/` holds one file of the Unicode Character Database itself, its test of the grapheme cluster rules, copied byte for byte (`.gitattributes` and the whitespace hooks leave it alone); its licence is in `THIRD_PARTY_LICENSES.md`.

A test file that runs a compiled module in the browser harness under Node reads whether it can from `tests/node_helpers.py`: `NODE`, `HARNESS`, and `needs_node`, a skip that holds unless the `node` on `PATH` starts with `--experimental-wasm-exnref`.  A Node that lacks the flag (Node 18, say) exits before it loads the module, so a file that asks only whether `node` exists fails there instead of skipping.  The harness reads no argument text.  A test that calls a function with arguments gives `harness_command` or `run_harness` the options `fn_call` returns: it reads and checks the arguments with `vera.codegen.api.host_arguments`, as `vera run --fn` does, raises `ArgumentRefusal` for a call that command refuses, and hands the harness the values in a JSON file (`--fn-args-file`).  The harness refuses a string there, so a function with a `String` parameter is called from a `main` in the test's program.

`tests/md_parse_corpus.py` holds the `md_parse` corpus once: the known
divergence classes, every block-opening line template taken one, two and three
at a time, every inline shape in the positions that reach the inline parser, a
carriage-return leg, a seeded fuzz leg, and the inputs and trees the retired
host implementation's own tests pinned.  `tests/test_markdown_in_module_1731.py`
parses each case on every runtime and compares the tree with the oracle's.

`tests/program_generator.py` is the program generator ([Program
Generator](#program-generator)): it writes a program's files and its edits
from a seed and drives no stage itself, and it holds the minimiser and the
night's report (`summarize`).  `tests/test_program_generator.py` is the one module that runs
its programs, through `tests/pipeline.py`.

`tests/guard_emitter_scan.py` is the one derivation of WHERE code generation
plants a guard, read by two rosters that would otherwise each keep a list:
`carriers.ELEMENT_GUARD_SITES` and the boundary-guard roster in
`test_boundary_guard_correctness_1466.py`.  It ENUMERATES the
code-generation layer (`vera/codegen/*.py` and `vera/wasm/*.py`) rather
than naming files, with the files known to wire an emitter asserted to lie
inside that enumeration, and it matches an emitter's name on a WORD boundary
so a `functools.partial` wiring counts as a site.  It answers two more
questions beside it.  Which modules outside `vera/wasm/helpers.py` declare a
heap-field size or alignment table of their own, matched on the dict's
SHAPE through the AST, so a rename, a requoting, a reordering or a
`dict(...)` call cannot hide one.  And where every guarded value's local
comes from: each guard emitter's value argument is traced back to the
assignments that produce it within the enclosing function, through a list it
is appended to, a comprehension that unpacks it, a keyword argument and the
emitter that is INSTALLED rather than called by name, so a pair bound on the
adjacency of two `alloc_local` calls (in any of the ways Python binds one to
a name, since an annotated assignment keeps its target in a different
field), or a route the walk cannot follow at all, is a finding rather than a
silence.  Cells of the boundary-guard matrix read all three answers as
data; the module itself asserts nothing.

`tests/naming_helpers.py` holds one fixture constructor rather than a suite's
shared helpers: `alias_env_from_declarations(decls, base=None)` builds a
`vera.naming.AliasEnv` by walking a parsed program's declarations.  Every
production consumer builds its environment from a namespace it already holds
(the checker and the verifier from a live `TypeEnv`, codegen from its own flat
alias maps), so this walk lives test-side, where it cannot become a second
source of truth for declaration-index assignment.

`tests/module_fixture_helpers.py` cuts across the suites: it builds the
`ResolvedModule` fixtures the multi-module tests need, and its two functions
are two different things rather than one with an option.  What separates them
is **parse provenance**, not whether a file survives the call: **neither
leaves one on disk, and neither `file_path` can be opened after it returns**.
`resolved_module(path, source)` writes the source to a real temporary file,
parses THAT via `parse_file`, and deletes it before returning: the module keeps
a program that came through the on-disk parse path, under a realistic absolute
path.  `fake_resolved_module(path, source)` parses in memory via `parse_to_ast`
and labels the module `/fake/<path>.vera`, which is cheaper and correct wherever the
parse path does not matter; the label is conspicuously synthetic, so a path in
a failure message is recognisable as a fixture's.

Deleting is safe because nothing downstream reopens `file_path`: `compile()`
and the checker work off the parsed program and the in-memory `source` string
and keep the path only as a diagnostic label.  A test that
needs a module file to EXIST while it runs must write one itself.
`TestModuleFixtureBuilders` in `test_checker_modules.py` pins all of that,
including a cross-module type-check against an already-deleted path.

Both are the canonical implementation of the tempfile, encoding and path rules
in [Test Fixture Conventions](#test-fixture-conventions) below, and a new
multi-module test imports from here rather than writing its own copy.

```python
# test_checker_*.py pattern (helpers from tests/checker_helpers.py):
_check_ok(source)              # assert no type errors
_check_err(source, "match")    # assert at least one error matching substring

# test_verifier_*.py pattern (helpers from tests/verifier_helpers.py):
_verify_ok(source)             # assert no verification errors
_verify_err(source, "match")   # assert at least one verification error
_verify_warn(source, "match")  # assert at least one warning

# test_codegen_*.py pattern (helpers from tests/codegen_helpers.py):
_compile_ok(source)            # assert compilation succeeds
_run(source, fn, args)         # compile + execute, return result
_run_io(source, fn, args)      # compile + execute, return captured stdout
_run_trap(source, fn, args)    # compile + execute, assert WASM trap
```

`tests/pipeline.py`'s `compile`, and therefore every helper built on it,
`_compile()` among them, asserts an invariant on the emitted WAT: a module that contains a `call_indirect` must
declare a function table.  This is a differential over the two sides that have
to agree (the instruction stream and the table section), so a future desync
fails wherever it is introduced rather than at the next `vera run`.
Only that direction is universal: a table with no indirect call is inert and
happens legitimately when a lift succeeds but the sole carrier is dropped for
an unrelated reason.  Fixtures where the table's presence is itself under test
use `_assert_call_indirect_iff_table` for the biconditional.

## Round-Trip Testing

Parametrised tests that glob `examples/` carry every example program through the front of the pipeline, so a new `.vera` example joins them as soon as it is added: parsing (`test_parser.py`), AST transformation (`test_ast.py`), type checking (`test_checker_functions.py`), contract verification (`test_verifier_contracts.py`), and canonical form (`test_formatter.py`).

No directory glob covers the back of the pipeline, compilation and execution; the next section describes what does.

The formatter has **idempotency tests**: `format(format(x)) == format(x)` for all tested programs.

### Example execution coverage

An example that parses, type-checks, verifies and compiles can still trap the instant it runs. Six layers cover `examples/`, and only the last three execute anything:

| Layer | Mechanism | Reach |
|-------|-----------|-------|
| Check + verify | `scripts/check_examples.py` | all |
| Canonical form, parse, transform, check, verify | the directory-globbing parametrised tests above | all |
| Compilation to WASM | `scripts/check_e602_clean.py`: it polices `[E600]`/`[E601]`/`[E602]` silent skips, and to do so compiles every example with `--json` and treats an `ok: false` envelope as a hard failure | all |
| Execution under both runtimes | `tests/test_browser.py`, from two explicit lists: `EXAMPLES_WITH_MAIN` (compared on stdout) and `FUNCTION_CALL_EXAMPLES` (compared on return value) | the examples the two lists name |
| Execution with pinned output | dedicated tests, each asserting a specific value or rendering (see the table) | the examples the table names a pinning test for |
| Execution asserted trap-free | `scripts/check_examples_run.py`, the harness gate | every example without a skip property |

The gate is what makes the set closed. It enumerates `examples/*.vera` from disk and requires every name to be either run or matched to a documented skip property, so **an unclassified example fails the gate** and adding an example forces the author to classify it. The table below is cross-checked against the script's own tables on every run: a row that disagrees, a missing row, or a renamed example is an error.

The gate asserts that an example *runs green*, not that it *prints what it used to*: output pinning stays in the dedicated tests, which is why `sqlitedb.vera`'s rendered city table and `inference_json.vera`'s score line are pinned there and only trap-freedom here.

Trap-freedom is two signals, as `check_examples.py` also applies, because an exit code alone accepts two failures. First, every spec names its entry point rather than relying on `vera run`'s first-export fallback, because a `main` that is privatised or renamed otherwise runs *some other function* at exit 0. Second, the examples that reach outside the process (`sqlitedb.vera` for its committed fixture, `database.vera` for an in-memory database, `file_io.vera` and `copy_bytes.vera` for the filesystem) answer a failure by printing a message and completing normally, so each pins a substring only its success path prints. Deleting `examples/sqlitedb.sqlite` fails the gate on that sentinel rather than passing on the graceful in-memory arm.

| Example | Executed by | Harness gate |
|---------|-------------|--------------|
| `absolute_value.vera` | browser parity (return value); `test_codegen_infrastructure.py` pins three results | runs |
| `array_utilities.vera` | the harness gate alone | runs |
| `async_futures.vera` | browser parity (stdout) | runs |
| `async_http_fanout.vera` | nothing | skip: network |
| `base64.vera` | browser parity (stdout) | runs |
| `closures.vera` | browser parity (return value); `test_codegen_closures.py` pins 15 and 105 | runs |
| `collections.vera` | the harness gate alone | runs |
| `copy_bytes.vera` | the harness gate, natively | runs |
| `database.vera` | the harness gate alone | runs |
| `effect_handler.vera` | browser parity (stdout + State round-trips); `test_codegen_effects.py` pins six results | runs |
| `ephemeris.vera` | `test_examples_ephemeris.py` pins the full stdout, both geocentric distances, agreement with ERFA to 30″, and the per-function tier statuses: the eccentricity binds verified, `wrap_deg` at Tier 1, the transcendentals exactly `tier3` at a low, the default and a generous budget, `kepler_solve`'s termination proved | runs |
| `factorial.vera` | browser parity (return value); `test_codegen_infrastructure.py` pins 120 | runs |
| `file_io.vera` | the harness gate, natively; the browser runtime, where file IO is a documented `Err` stub | runs |
| `fizzbuzz.vera` | the harness gate alone | runs |
| `gc_pressure.vera` | browser parity (stdout) | runs |
| `generics.vera` | browser parity (return value); `test_codegen_monomorphize.py` compiles it without running it | runs |
| `hello_world.vera` | browser parity (stdout); `test_codegen_strings.py` pins the greeting | runs |
| `html.vera` | the harness gate alone | runs |
| `http.vera` | nothing | skip: network |
| `http_server.vera` | `test_wasi_target.py` serves the emitted component under stock `wasmtime serve` and pins three request round-trips | skip: non-scalar-entry |
| `increment.vera` | browser parity (return value + State); `test_codegen_effects.py` | runs |
| `inference.vera` | nothing | skip: api-key |
| `inference_json.vera` | `test_codegen_host_effects.py` pins seven score renderings and the bad-response arm against a mocked provider | skip: api-key |
| `io_operations.vera` | nothing | skip: stdin |
| `json.vera` | the harness gate alone | runs |
| `life.vera` | nothing | skip: long-running |
| `list_ops.vera` | browser parity (return value); `test_codegen_monomorphize.py` pins 60 | runs |
| `markdown.vera` | browser parity (stdout) | runs |
| `maximum_syntax.vera` | the harness gate alone | runs |
| `modules.vera` | the harness gate alone | runs |
| `mutual_recursion.vera` | browser parity (return value); `test_codegen_infrastructure.py` pins three results | runs |
| `nested_closures.vera` | the harness gate alone | runs |
| `pattern_matching.vera` | browser parity (return value) | runs |
| `quantifiers.vera` | browser parity (return value) | runs |
| `read_char.vera` | nothing | skip: stdin |
| `refinement_types.vera` | browser parity (return value) | runs |
| `regex.vera` | browser parity (stdout) | runs |
| `safe_divide.vera` | browser parity (return value + precondition failure); `test_codegen_infrastructure.py` pins the result and the trap | runs |
| `scoreboard.vera` | the harness gate alone | runs |
| `sqlitedb.vera` | `test_db_runtime.py` pins the rendered city table against the committed fixture | runs |
| `string_ops.vera` | browser parity (stdout) | runs |
| `string_utilities.vera` | the harness gate alone | runs |
| `url_encoding.vera` | browser parity (stdout) | runs |
| `url_parsing.vera` | browser parity (stdout) | runs |

Each skip cites a property, and the gate prints the property and its reason on every run:

| Property | Examples | Why the harness cannot run it |
|----------|----------|-------------------------------|
| `network` | `async_http_fanout.vera`, `http.vera` | live outbound HTTP, so a run would depend on network reachability and a third party's uptime |
| `api-key` | `inference.vera`, `inference_json.vera` | with a provider key configured the gate would issue a real, billed request; without one it would only exercise the not-configured arm |
| `stdin` | `io_operations.vera`, `read_char.vera` | reads interactive input, so what runs is a property of the invoking terminal |
| `non-scalar-entry` | `http_server.vera` | no `main`, and `handle` takes a `Request` ADT that `vera run` cannot build from CLI arguments |
| `long-running` | `life.vera` | its only public entry point animates 300 generations at 100 ms a frame |

Skipping is for programs the harness structurally cannot drive. An example that *can* be driven and fails is a bug in the compiler or in the example, not a candidate for the skip table.

## Stress Tests

Scale-dependent regression tests live in `tests/test_stress.py`.  They run Vera programs at the sizes where each bug class they guard (iterative-builder shadow-stack overflow at about 4,000 elements, a GC self-fault under sustained allocation, Conway's Life corruption at 12×30 and above) first appeared, with a margin of two to three times.

### The nine stress programs

Each test compiles a self-contained Vera program, executes it through the in-process API, and asserts on a SPECIFIC observable.  Iteration counts are the smallest scale at which each bug class appeared.

Tests marked **[eager-GC]** also run under the `VERA_EAGER_GC=1` lane (see below).

**1. `test_array_map_over_10k_int_array`** **[eager-GC]**: `array_map` over a 10,000-element `Array<Int>`, each element incremented by 1.  Asserts `array_length` of the result is 10,000.  This class of program overflowed the shadow stack at about 4,000 elements before the iterative builder, so 10,000 is a margin of 2.5 times; the test is an early warning for any regression in shadow-stack hygiene under `array_map`.

**2. `test_array_map_over_5k_nested_bool_array`** **[eager-GC]**: `array_map` over a 5,000-element `Array<Int>` producing a fresh `Array<Bool>` (`[true, false, true]`) per iteration.  Asserts the outer length is 5,000.  It tests per-iteration allocation pressure, where each closure call allocates and the result must stay rooted across the loop.

**3. `test_deep_tail_recursion_with_allocating_arg`** **[eager-GC]**: 1,000-deep tail recursion over `loop(@Int, @Int -> @Int)` where each iteration allocates a fresh `let @Array<Int> = [@Int.0, @Int.1]` before recursing.  Asserts the final accumulator is 2,000 (1,000 × `array_length([_, _])`).  It tests the interaction of tail calls and the GC: tail-call optimisation must not discard the shadow-stack roots that keep the allocating argument live.  The body allocates a real heap array each iteration (a string-pool literal would not set `needs_alloc`), so the eager-GC lane fires on every iteration.

**4. `test_conways_life_grid_alloc_and_count_alive_20x20`** **[eager-GC]**: a synthetic test of the Life corruption at 12×30.  The program builds a 20×20 all-false `Array<Array<Bool>>` through nested `array_map` of `array_range`, then runs a single `count_alive` pass, an `array_fold` over `array_fold` that walks every cell.  Asserts the count is 0.  It is a **structural-shape** test, not a Life simulation, and runs no generations.  The shape is what matters (400-cell allocation, nested `array_fold` of `array_fold`, captured outer-binding references inside the inner closure); the all-false grid makes the outcome fast and unambiguous while still exercising the code paths the corruption hit.

**5. `test_array_fold_100k_iterations`**: `array_fold` over `array_range(0, 100000)` summing all values.  Asserts the result is 4,999,950,000 (the closed-form sum of 0..99999).  It tests the fold accumulator across many GC cycles, with the heap grown over several pages.  The closed-form assertion catches a regression that silently short-circuits or skips iterations.  *Not in the eager-GC lane*: its target is allocation pressure, not GC rooting, and 100,000 forced collections would inflate the suite's time without strengthening detection.

**6. `test_10k_string_allocations`** **[eager-GC]**: `array_fold` over `array_range(0, 10000)` where each iteration produces a fresh String with `let @String = "\(@Int.0)"` and accumulates `string_length`.  Asserts the total is 38,890 (10 × 1-digit + 90 × 2-digit + 900 × 3-digit + 9000 × 4-digit).  It guards wrapper-table compaction and host-store reclamation under sustained String allocation.  The digit-count assertion is sensitive to any short-circuit, because it varies non-linearly with the iteration count.

**7. `test_state_handler_1k_ops`** **[eager-GC]**: 1,000 `State<Int>` get/put cycles within a single `handle[State<Int>](@Int = 0) { ... } in { ... }` scope, driven by a `count_up(@Int -> @Int)` helper that does `get(()); put(state + 1); count_up(n - 1)`.  Asserts the final state is 1,000.  It covers handler installation and the resume continuation at a sustained rate of cell reads and writes, where captured-frame roots must not accumulate without bound.

**8. `test_10k_io_print_calls`**: 10,000 `IO.print("x\n")` calls in sequence through a `loop(@Int -> @Unit)` helper, with `tee_stdout=True` so the captured output buffer grows in step.  Asserts the captured stdout holds exactly 10,000 `x` characters.  It exercises the `host_print` bridge at a sustained rate, the growth of the in-process stdout capture buffer, and the host-import call path under load.  Counting characters rather than lines makes it robust to buffering.  *Not in the eager-GC lane*: its target is the host import, and the `host_print` bridge allocates no Vera-heap data.

**9. `test_tco_with_allocation_1m_iterations`** **[eager-GC]**: 1,000,000-deep tail recursion over `loop(@Int, @Int -> @Int)` with a fresh `let @Array<Int> = [_, _]` per iteration.  Asserts the final accumulator is 2,000,000.  It is the high-volume companion to test 3.  A million plain `call`s would exhaust the WASM call stack at about 30,000 frames; `return_call` and the `$gc_sp` restore keep shadow-stack use flat, so the million iterations complete in constant memory, in about 190 ms in both modes.  A shadow-stack leak per iteration would trip the overflow guard at about 1,300 iterations (16K shadow stack, about 12 bytes per leaked frame), so completing all of them proves the invariant.

### Eager-GC lane

Seven of the nine tests target GC-rooting bug classes.  Each of those runs in **two parameter modes**: default GC and `VERA_EAGER_GC=1`.  The `VERA_EAGER_GC` variable, read at compile time by `vera/codegen/assembly.py`, emits a `call $gc_collect` as the first instruction of the runtime's `$alloc` function, forcing a full GC pass on every allocation.

A missing shadow root then fails on the next allocation rather than occasionally at scale, so a regression that would take thousands of iterations to surface under default GC fails on the first or second iteration under eager GC.

The lane is a `pytest.mark.parametrize("eager_gc", [False, True], ids=["default_gc", "eager_gc"])` decorator plus a `monkeypatch` fixture that scopes the variable to the parametrised test instance.  The two tests left out, `test_array_fold_100k_iterations` (allocation pressure) and `test_10k_io_print_calls` (host import), would inflate the suite under eager GC without strengthening detection of their bug class.

### Counting work instead of time

A test that bounds the runtime's cost counts its work, never its time: a loaded CI runner can take several times as long as a laptop on the same cell.  `VERA_WORK_COUNTERS=1` at compile time gives the module an exported counter for allocations, the bytes they take, collections, the bytes each collection walks and marks, free-list steps, and the bytes copied ([ENVIRONMENT.md](ENVIRONMENT.md)); `execute()` returns them as `ExecuteResult.work`.  `tests/test_gc_heap_growth_1731.py` holds the collector's bytes per allocated byte to a bound at two sizes of each program, so a cost that grows with the heap fails a count, not a clock.  `tests/test_extend_in_place_1731.py` holds the bytes allocated and copied in building a value by appends to a linear bound, the same way.

### Configuration and behaviour

**Default behaviour**: stress tests are skipped from the per-PR pytest run via `addopts = "-m 'not stress'"` in `pyproject.toml`.  Local invocation:

```bash
pytest -m stress                    # every marker-carrying instance: test_stress.py's 16 (9 logical tests, 7 with an eager-GC twin), TestHostHandleReclamation573's 10, and test_gc_mark_width_1510.py's 40 stress cells (a matrix file, sampled unless --matrix=full)
pytest tests/test_stress.py -m stress -v   # test_stress.py alone, verbose
pytest tests/test_stress.py::test_array_map_over_10k_int_array -m stress -v   # both modes of one test
pytest "tests/test_stress.py::test_array_map_over_10k_int_array[eager_gc]" -m stress -v   # one mode only
```

**CI integration**: `.github/workflows/nightly-stress.yml` runs them in three triggers:

1. **Nightly cron** (`0 6 * * *` UTC), the primary safety net: it catches drift in a daily window, so bisection stays cheap.  **A failure files (or comments on) a tracking issue** with the `stress-regression` label, so the regression is visible in the issue feed.  See the failure reporting below.
2. **Path-filtered PRs** touching `vera/codegen/**`, `vera/wasm/**`, `vera/checker/**`, `tests/test_stress.py`, `tests/test_codegen_gc_reclamation.py`, `tests/conftest.py`, `tests/pipeline.py`, or the workflow file itself: a fast failure for the pull requests most likely to break a stress invariant.  `vera/checker/**` is included because the AST shape it produces flows into codegen, so a checker change that alters the AST can break runtime invariants without touching `vera/codegen/` or `vera/wasm/`.  `tests/conftest.py` and `tests/pipeline.py` are included because they decide the budget a stress test runs under.  A pull request's failure shows in its checks; no tracking issue is filed.
3. **`workflow_dispatch`**: a manual trigger from the Actions tab.  A failure is visible to whoever started the run; no tracking issue is filed.

**The distrust corpus**: once the stress tests have run, pass or fail, the job runs `tests/test_distrust_corpus.py` at 1,000 trials per proved function (`VERA_DISTRUST_TRIALS`), against the pull request's 5, with a ten-minute stop.  At c9235415 it took 27.6 s on four local workers and 1 min 44 s on the runner.

**Failure reporting (cron only)**: when the nightly cron fails, the workflow opens an issue titled "Nightly stress regression on main (tracking)" with the `stress-regression` label, including the commit SHA, the run URL and which of the two test steps failed.  If an open issue with that label exists, the new failure comments on it instead of filing a duplicate, so the issue persists across days of failures until a maintainer closes it.  The `stress-regression` label is created on the first failure.  The step uses `actions/github-script@v9` with job-scoped `issues: write` permission.

**Budget**: the workflow's suite is every `stress`-marked test under `tests/` (`pytest -v -m stress tests/`): `test_stress.py`'s 16 instances, `TestHostHandleReclamation573`'s 10 in `test_codegen_gc_reclamation.py`, and `test_gc_mark_width_1510.py`'s stress cells, a matrix file of which the run draws a sample (24 of its 40 cells).  Its target is five minutes, which it does not meet: over the five nights to 21 October 2026 the job took 11.0 to 16.5 minutes (its pytest step 10.7 to 16.1).  `test_stress.py` takes **0.66 s in process** on a developer laptop for its 16 instances; `test_gc_mark_width_1510.py`'s eager-collection cells take 2.5 s to 40 s each and its native `Map` cells 5 s to 15 s.  Iteration counts are the smallest scale at which each bug class appeared, with a margin of two to three times, not the largest the budget allows: the goal is reliable detection, not benchmarking.  If `test_stress.py`'s time moves by more than about twice in either direction, either iteration counts have grown without a reason (see rule 2 under "Adding a stress test") or the runtime has slowed.

**Assertion shape**: each test asserts on a SPECIFIC observable (for example `array_fold` returning the closed-form sum `4999950000`, or `IO.print` producing exactly 10,000 `x` characters), not just "completed without crashing".  This catches a future regression where the loop silently short-circuits or skips iterations.

### Adding a stress test

A new stress test should:

1. **Target a specific scale axis** (iteration count, allocation pressure, recursion depth, handler-op rate) and **name the bug class it guards against** in its docstring, with the issue number.
2. **Pick the smallest scale at which the bug class reliably appears**, with a margin of two to three times.  Do not maximise: a bigger scale inflates the suite and detects nothing more.
3. **Assert on a SPECIFIC observable** with a closed-form or otherwise unambiguous expected value.  Avoid "no exception raised", which passes silently when the loop short-circuits.
4. **Use the `_run` helper** (or a parallel helper for tests that are not pure): it handles parsing, compilation, error checking and execution.
5. **Carry `pytestmark = pytest.mark.stress` at module level** (the file already does) so the test is collected only under `pytest -m stress`.
6. **Opt into the eager-GC lane** if the target bug class is GC-rooting-related (shadow-stack, captured-frame, alloc-pressure-root-loss).  Add `@EAGER_GC_PARAMS` above the function, change the signature to `(eager_gc: bool, monkeypatch: pytest.MonkeyPatch)`, and pass both through to `_run(src, eager_gc=eager_gc, monkeypatch=monkeypatch)`.  Leave the lane out if the bug class is unrelated to GC rooting (host-import call rate, parser speed): it doubles the test's cost without strengthening detection.

## Mutation Testing

A passing suite is necessary, not sufficient: a green test can pass *for the wrong reason*.  Mutation testing checks the tests: it breaks each line of `vera/` on purpose and confirms a test turns red.  A surviving mutant is a test gap, either a **weak test** to strengthen or an **equivalent mutant** to annotate (`# pragma: no mutate`).

[`MUTATION.md`](MUTATION.md) is the runbook: the tool (`mutmut`, the `[mutation]` extra, the `[tool.mutmut]` config), the **in-process oracle** (subprocess suites import the un-mutated package, so they cannot kill mutants), resuming after a hard kill, the Z3 flakiness guard, and the triage of a survivor.

**The committed score.**  `mutation-summary.csv` (per module) and the README badge's `mutation.json`, which a release pull request writes from the nightly sweep's last closed cycle (`scripts/mutate_sweep.py summary`).  Until a release pull request first writes them, they hold the soundness-core baseline of June 2026.  The soundness-core baseline that came before the sweep, with its survivor inventory and per-module chart, is attached to [#387](https://github.com/aallan/vera/issues/387).

**The nightly sweep.**  `.github/workflows/mutation-nightly.yml` runs `scripts/mutate_sweep.py` in seven jobs, each running its slice of the night's plan over a 2% sample of the tree's mutants (a line of a function is in a cycle's sample by a hash of the cycle, the function and the line, with every mutant on it), and folds the slices into a state it keeps as an artifact.  A cycle takes a night or two.  A scheduled night whose engine or lane fails, or the second in a row that decides nothing, files or updates a tracking issue (`mutation-sweep`), and a closed cycle's score, with its 95% interval, reaches the badge through a pull request (`MUTATION.md` § The measure-all baseline).  Every scheduled night comments its result on one standing issue, and a closed cycle comments its survivors there as a task list (`MUTATION.md` § The cycle's survivors).

**The diff lane.**  On a pull request that changes a `vera/**/*.py` file, `.github/workflows/mutation-diff.yml` runs `scripts/mutate_diff.py` over the lines the pull request writes: the mutants whose node starts on a line the diff adds or, where a hunk removes lines and adds none, on the line that now follows the removal, or on the first line of a call, match, assignment, operation, comparison, conditional expression or lambda that spans one of those lines, in the functions that hold them.  It lists survivors and passes, with a `Listed:` headline and a notice annotation; it fails only on a run that the engine, a mutant it cannot place or the lane itself stops (exit 2), and a run its 1,200 s budget stops passes, with a headline and an annotation saying it is incomplete.  A survivor it lists whose mutant makes the compiler accept, assume or prove more, or check less, gets a test that fails on it, on whichever of those lines mutmut places it; any other stays listed, in the run's job summary and `mutation-diff` artifact and, once the pull request merges, in a comment on the standing issue.  It is not a required check, and no mutation result holds a merge (`MUTATION.md` § CI: the diff lane).

Both lanes install `uv.lock` (`uv sync --locked --extra mutation`), so the engine and everything it runs with are the lock's; a new version reaches a lane only through a lock bump, on whose pull request the diff lane runs both lanes' self-tests against the bumped engine.  Both lanes run every pytest session in a process of its own (`process_isolation = "forkserver"`), and `tests/mutation_oracle.py` keeps a test that starts a Python or `vera` process, or reads the compiler's source, out of the oracle inside mutmut's copy (`MUTATION.md` § Oracle).

## Test Fixture Conventions

Traps in how a fixture is written or run: most are cross-platform, two concern which checkout a suite measures and which repository its git commands reach, and one concerns reaching a drop the check refuses.  Each has a workaround that makes the fixture portable across Linux, macOS and Windows.  This section is the one place they are stated; for building a `ResolvedModule` fixture, `tests/module_fixture_helpers.py` applies all of them and is what a multi-module test should import.

### A test drives the pipeline through `tests/pipeline.py`

A new test parses, checks, verifies, compiles, runs or contract-tests a program through `tests/pipeline.py`, or through a `tests/*_helpers.py` helper built on it.  A test function may call the stage it is about directly; a helper that tests share does not drive a stage itself.  One driver means every test exercises the pipeline the CLI runs, wired one way, and a fixture's source text needs no temporary file, since a stage takes source text as it takes a path.  `scripts/check_test_drivers.py` fails a helper in `tests/test_*.py` (a top-level function, or a method of a top-level class, not named `test*`) that calls a stage function, a stage method, `vera.cli.main` or a `cmd_*` command, by its name or through a value (a dict's value, a list's or tuple's element, a parameter's default, or an argument a call to the helper hands it), or a subprocess running `vera`, unless its `ALLOWED` list names that helper with the reason it stays, and an entry that no longer names a driver fails it too, so the list only shrinks.

### A test starts a process only where the process boundary is what it measures

A test drives the pipeline in process: a stage call where it reads a stage's result, and `pipeline.cli()` where it reads what a command prints or the status it exits with, which `vera.cli.main` writes, in process, to streams that write as a process's text-mode stdout does, reading its stdin from a pipe or a file as a process reads it.  A new test starts `vera` as a process only where the boundary is what it measures, and `scripts/check_test_drivers.py`'s `ALLOWED` list names each helper that does, with the reason: the CLI smoke (`CLI_SMOKE` and `CLI_EXIT_SHAPES` in `tests/test_conformance.py`), which runs a few corpus programs, and a program for each exit the corpus lacks, through `python -m vera.cli` and holds each command's exit status and output to the in-process CLI's, byte for byte; a sweep of `PYTHONHASHSEED`, which an interpreter fixes when it starts; a program that faults the host interpreter, or never stops, whose failure only a child turns into an exit status or a timeout; a deadline that is itself the assertion; a solver history built before a shown model is asked for, which only a fresh interpreter starts without one of its own; and a scratch copy of the compiler, which only another interpreter imports.  `tests/test_cli.py`, the CLI's own suite, crosses the boundary too.

Each stage call and each `pipeline.cli()` call runs under a budget, as a process runs under its caller's timeout: `budget_s=` seconds, or 120 when the caller passes none, and a file whose calls had another timeout as processes passes that.  A test whose own work takes longer names a budget with the `budget(seconds)` marker, and `tests/conftest.py` runs the whole test under it, so each call in the test that passes no `budget_s=` runs under the test's budget in place of 120, and a call that passes one keeps its own.  A `stress`-marked test that names none runs under 600 s, since at scale one call can take longer than 120 s on a slow runner.  A call still running at the end of its budget ends the process, after writing every thread's traceback to the stderr the run started with, which `tests/conftest.py` hands the watchdog at `pytest_configure`.  The watchdog is a thread that writes the traceback holding the GIL, so no thread changes the frames it reads, with `faulthandler`'s timer armed ten seconds behind it for a thread that holds the GIL in C code: `faulthandler` reads frames without the GIL, and a dump of a thread in recursion tore, or stopped for good before its exit, and left the process running; under pytest-xdist the report names the test the worker was running, and a plain `pytest` run without xdist ends there, with that traceback and no summary.

### A test process keeps a bounded number of results

A test helper that remembers its results by argument is decorated with `kept` (`tests/kept.py`).  Every such helper shares one store, which holds the `KEPT` results a process used most recently, so a generated matrix does not hold the program of every cell until its worker exits.  `tests/test_kept.py` fails a `functools.cache` or `functools.lru_cache` on a function that takes a parameter.  A cache whose keys are a small set fixed by construction may stay, with the comment `# kept-exempt: <the set>` on its line.  A function of no parameters may use `functools.cache`.

`tests/memory.py` gives each test file a memory budget.  A file that raises one process's peak memory by more than `BUDGET_MIB` fails the test that crossed it, by name and with the number, and its remaining tests do not run in that process.  A test whose teardown raises is counted to its file too, and reports its own exception.  A file that has to pass the budget is in the module's `EXEMPT` table, with a budget of its own and the reason.  The summary of every run names the files that raised a process's peak the most.  The peak is the kernel's `VmHWM` on Linux and `getrusage`'s on macOS.  Linux's `getrusage` also counts the image that started the process.  By that figure a run started by a larger process reads no rise.  Windows does not say a process's peak, so no budget is held there.  The module also has the tests' garbage collected in time.  It keeps what collection left alive out of the garbage collector's sight, because CPython otherwise lets cyclic garbage wait until it is a quarter of everything alive.  It collects the young garbage after each test, so the memory of one WebAssembly run does not wait beside the next one's.

### A function code generation drops is dropped by injection

The constructs code generation cannot lower are refused at check, at the written type, the operation or the call that instantiates a generic, so a test of the drop machinery (the `[E602]` skip, its `[E620]` propagation to every caller and the refusal of a dropped entry) injects the skip: the `skip_map_inserts` fixture (`tests/codegen_helpers.py`) makes `map_insert`'s translator raise the skip an `Array`-valued map raised, and the fixture program writes a map the check accepts.  No check-green shape is known to be dropped there, which is why the skip is injected.

### A parametrised test takes a list, never a generator

`pytest.mark.parametrize` over a generator (or any one-shot iterable) collects its cells once per process: the generator is consumed at the first collection, and a second `pytest.main` in the same process imports no fresh module, so the test then has no parameter sets.  mutmut runs its stats pass, its listing and its clean run as sessions of one process and asks the clean run for the ids the stats pass recorded, so a generator-parametrised test turns the clean run into pytest's usage-error exit (`ERROR: not found: …`).  pytest names every such usage under `PytestRemovedIn10Warning`, which the suite's configuration makes an error, so the pull-request gate refuses it at collection; `tests/test_mutate_diff.py::TestASecondCollectionInOneProcess` collects the oracle twice in one interpreter and asks for every recorded id the second time, the mechanism's own differential.  Wrap the iterable: `list(cells())`.

### Running against ANOTHER checkout: the argument decides, not `PYTHONPATH`

To measure a test file against a different revision (a baseline worktree, to
prove a new cell is red before a fix), it is not enough to set `PYTHONPATH` to
that checkout and pass the test file by path:

```bash
# WRONG — silently measures the CURRENT checkout
cd /path/to/baseline
PYTHONPATH=/path/to/baseline pytest /path/to/current/tests/test_x.py
```

pytest resolves its rootdir from the ARGUMENTS, finds the current checkout's
`pyproject.toml`, and inserts that directory at `sys.path[0]`, ahead of
`PYTHONPATH`.  `import vera` then loads the tree the file came from, so the
"baseline" run exercises the code under test and passes.  Nothing warns; the
run proves the opposite of what it appears to.

```bash
# RIGHT — copy the file in, so rootdir and sys.path[0] are the baseline.
# The SOURCE path is absolute: a relative one resolves against whatever
# directory you are in, and the block above has already left you in the
# baseline — where it would copy the file over itself and measure nothing.
cp /path/to/current/tests/test_x.py /path/to/baseline/tests/
cd /path/to/baseline && pytest tests/test_x.py
```

The same trap has a second form, and it is the one most people meet first:
for `python -c` and `python -m`, `sys.path[0]` is the process's CWD, so those
invocations follow the directory you are standing in and ignore a `PYTHONPATH`
that points elsewhere, the canary below included, which is why the canary
must be run from the tree you mean to measure.

Assert the canary rather than trusting it: `python -c "import vera;
print(vera.__file__)"`, run from the baseline directory, must name the
baseline.  A red-proof is worth exactly as much as the certainty about which
compiler produced it.

### A test's git must not reach the repository being committed

When pre-commit runs the suite, git exports `GIT_DIR` and `GIT_INDEX_FILE` for the repository being committed, and git honours them ahead of a subprocess's `cwd` or `-C`.  A test that runs git against a temporary repository with them inherited acts on the developer's repository instead.  A `git init` re-initialises it, and from a linked worktree, whose gitdir does not end in `.git`, marks the shared repository `core.bare = true`, so every worktree of it fails with "this operation must be run in a work tree" until the setting is reset.  A `git add` writes into the index being committed.

`tests/conftest.py` clears every `GIT_*` variable at session start, so a test's git reaches only the repository its `cwd` names.  `test_git_hermetic.py` holds the suite to that.  It runs the tests that spawn git in a child session whose environment points at a decoy linked worktree, as a hook's does, and requires the decoy's config, index, `HEAD` and refs unchanged, beside a control that proves a `git init` under that environment does damage the decoy.  A new test that runs git joins its `GIT_SPAWNING_TESTS` list.  A script that runs git against a repository it is handed, rather than the one it runs in, clears the repository selectors itself (`check_doc_examples.git_env`), because outside the suite nothing clears them.

### Tempfiles handed off to subprocesses must use `delete=False`

Windows cannot reopen a file while another handle is still held; if a test fixture writes to a tempfile via `with tempfile.NamedTemporaryFile(delete=True) as f:` and then runs `subprocess.run([..., f.name])` inside the `with` block, the subprocess fails with a `PermissionError` because the parent still holds the handle.  Unix allows concurrent handles so the same fixture works there.

```python
# Wrong — fails on Windows:
with tempfile.NamedTemporaryFile(mode="w", suffix=".vera", delete=True) as f:
    f.write(content)
    f.flush()
    subprocess.run([sys.executable, "-m", "vera.cli", "check", f.name])

# Right — portable:
f = tempfile.NamedTemporaryFile(mode="w", suffix=".vera", delete=False)
try:
    f.write(content)
    f.close()
    subprocess.run([sys.executable, "-m", "vera.cli", "check", f.name])
finally:
    Path(f.name).unlink(missing_ok=True)
```

**Corollary: the cleanup must be sequenced, not just present.** `delete=False` means the file outlives its `with`, so a failure *inside* the block leaves it behind and the fixture needs its own cleanup. It is tempting to put that in an `except` next to the write, but Windows cannot delete a file whose handle is still open, so an unlink there is `PermissionError` (WinError 32) rather than a cleanup. Both rules are satisfied by capturing the name first, letting the `with` close the handle on its way out however it leaves, and unlinking once afterwards:

```python
# Wrong — cleans up on failure, but while the handle is still open:
with tempfile.NamedTemporaryFile(mode="w", delete=False, encoding="utf-8") as f:
    fp = f.name
    try:
        f.write(source)
    except BaseException:
        os.unlink(fp)          # WinError 32 on Windows
        raise

# Right — one cleanup site, after the handle is closed, on every path:
tmp = tempfile.NamedTemporaryFile(mode="w", delete=False, encoding="utf-8")
fp = tmp.name
try:
    with tmp as f:             # closes the handle however this block exits
        f.write(source)
    ...
finally:
    Path(fp).unlink(missing_ok=True)
```

The ordering is observable without a Windows machine, by recording whether the handle is closed at the moment each unlink is issued, which is how `TestModuleFixtureBuilders::test_the_handle_is_closed_before_every_unlink` pins it on every platform.  A fixture that unlinks too early is green on POSIX and red on every Windows cell.

### Paths embedded into Vera string literals must use POSIX form

Windows tempfile paths look like `C:\Users\runner\AppData\Local\Temp\...`.  Vera's grammar (correctly) rejects `\U` as an invalid string-literal escape, so embedding such a path via f-string interpolation trips `[E009] Invalid escape sequence: \U` at parse time.  Convert to POSIX form before embedding:

```python
# Wrong — fails on Windows:
source = f'IO.read_file("{tmp_path}")'

# Right — portable (Windows file APIs accept forward slashes).
# `Path(tmp_path).as_posix()` works whether `tmp_path` is a str
# (from `tempfile.NamedTemporaryFile().name`) or a `pathlib.Path`
# (from pytest's `tmp_path` fixture).  Don't use `tmp_path.replace`
# — that's `str.replace` on a string but `Path.replace` (the
# rename method!) on a Path, which would silently move the file.
vera_path = Path(tmp_path).as_posix()
source = f'IO.read_file("{vera_path}")'
```

### Repo-relative paths COMPARED as strings must be POSIX form

The rule above is about a path *embedded in Vera source*; this one is about a path used as a **key**.  `str(path.relative_to(ROOT))` renders `tests\conformance\x.vera` on Windows, so any later `startswith("tests/conformance/")`, `"examples/" in origin`, or dict lookup against a POSIX-spelled literal matches **nothing**, and matching nothing is silent.  A filter that classifies zero files does not raise; it reports an empty population, which reads as "the thing you were counting shrank", not "your comparison is broken".  It is also invisible to a local hook run, because macOS and Linux satisfy the POSIX spelling.

```python
# Wrong — the string is native-separator, so every POSIX prefix misses on Windows:
origin = str(path.relative_to(ROOT))
maintained = [o for o in origins if o.startswith("examples/")]   # [] on Windows

# Right — POSIX by construction, at the point the path becomes a string:
origin = path.relative_to(ROOT).as_posix()
```

Do the conversion where the string is *created*, not at each comparison: one `as_posix()` makes the property hold for every consumer, where a per-comparison fix has to be remembered by each new one.  `Path.parts` tuples are an equally portable alternative when you are matching whole segments rather than a prefix.

On Windows, a corpus walk that collects every file can classify none of them, and the assertion reads `(0, n)`.  `tests/test_slot_naming_differential.py::test_corpus_is_almost_entirely_parseable` also asserts no origin contains a backslash, so such a regression names its own cause.

### A path a converter RETURNED must not be asserted by its POSIX shape

The two rules above are about paths the test *constructs*, embedded into Vera source or compared as a repo-relative key.  This is their assertion-side twin: a path handed back by a standard-library converter is in the **platform's** spelling, so pinning it against a literal `/`-shaped string passes on Linux and macOS and fails on all three Windows cells.  `urllib.request.url2pathname("/tmp/x.vera")` is `/tmp/x.vera` on POSIX and `\tmp\x.vera` on Windows; `url2pathname("/")` is `/` and `\`.  The POSIX cells greening proves nothing about the Windows ones, which is what makes this class of assertion easy to write and impossible to notice locally.

Assert the **property**, relationally, so no shape is named:

```python
# Wrong — a POSIX shape, so red on every Windows cell:
assert uri_to_path("FILE:///tmp/x.vera") == "/tmp/x.vera"
assert uri_to_path("file:///") == "/"

# Right — case-insensitivity is "every spelling gives the same answer as
# the lowercase one", and the inequality keeps three non-conversions from
# satisfying it by all agreeing:
lowercase = uri_to_path("file:///tmp/x.vera")
assert uri_to_path("FILE:///tmp/x.vera") == lowercase
assert uri_to_path("FILE:///tmp/x.vera") != "FILE:///tmp/x.vera"

# Right — "is a root" holds of `/` and `\` alike:
root = Path(uri_to_path("file:///"))
assert root.name == "" and root.parent == root
```

Assertions that compare against a path the test itself built (`str(tmp_path / "x.vera")`, or a round-trip through `Path.as_uri()`) are already portable, since the expected value is in the same spelling as the actual.  So are assertions that the INPUT comes back unchanged, which is how the opaque and pass-through cases are pinned (`tests/test_lsp.py::TestUriToPath`).

### File I/O without explicit encoding falls back to the locale default

Python's text-mode `open()` / `read_text()` / `write_text()` without an explicit `encoding=` kwarg defaults to `locale.getpreferredencoding()`, which is **cp1252 on en-US Windows**.  Tests that read or write files containing `→` (right arrow), `—` (em-dash), or other non-ASCII characters fail on Windows with `UnicodeEncodeError: 'charmap' codec can't encode '→'` or `UnicodeDecodeError: ... 0x97`.

Every text-mode `open()` / `read_text()` / `write_text()` under `vera/`, `scripts/` and `tests/`, **and** every `subprocess.run/Popen/check_output(..., text=True)` capture and text-mode `tempfile.NamedTemporaryFile`, therefore MUST pass an explicit `encoding="utf-8"`, enforced by `scripts/check_explicit_encoding.py` (pre-commit and CI lint).  The `vera` CLI also reconfigures its stdin, stdout and stderr to UTF-8 at startup, so a Vera program reading or printing `→` is UTF-8 on any locale.  Together these make text I/O independent of the locale, with no `PYTHONUTF8=1` in CI.  Use the explicit form (a deliberate non-UTF-8 site can opt out with `# encoding-exempt: <reason>`):

```python
# Implicit — locale-dependent (cp1252 on Windows); rejected by the gate:
text = path.read_text()

# Explicit — works everywhere:
text = path.read_text(encoding="utf-8")
```

### Evidence about temp files must name them, not sweep a shared directory

CI runs `pytest -v -n auto`, so several xdist workers build fixtures at the same time, each creating its own `tmp*.vera` in the **one** system temp directory.  A test that asserts over the *contents* of that directory is therefore reading other workers' files, and a sibling's fixture that lives for the microseconds between the snapshot and the assertion reads as litter this test left:

```python
# Wrong — the evidence set includes every worker's files:
pattern = str(Path(tempfile.gettempdir()) / "*.vera")
before = set(glob.glob(pattern))
...
assert set(glob.glob(pattern)) - before == set()

# Right — the evidence is the path THIS call created:
created: list[str] = []
monkeypatch.setattr(helpers.tempfile, "NamedTemporaryFile", recording_ntf)
...
assert len(created) == 1, created          # else the check is vacuous
assert [n for n in created if Path(n).exists()] == []
```

The sweep form is flaky rather than wrong: it can pass for a whole pull request and fail on a later run over another worker's `tmp*.vera`.  Capturing the name removes the race instead of relocating it, since no shared directory is read at all, and a `len(...) == 1` guard keeps it from passing vacuously if the builder stops creating its file that way.  Redirecting `TMPDIR`/`TEMP`/`TMP` at a private directory is the other cure, but it costs an env triple plus a reset of `tempfile.tempdir` (which caches the resolved directory, so the env alone changes nothing) and still asserts over a directory rather than a file.

## Class Instruments

A bug fix closes a class rather than the reported instance when one mechanism
bounds that class (`CONTRIBUTING.md` § Bugs: the class, not the instance), so
the test that proves it ranges over that class.  Two shapes do that, and each
is worth only as much as what makes its cells able to fail.  A class whose
boundary is architectural (two phases re-deriving the same fact) is not
fixed per site at all: it carries the milestone of the release that removes
the mechanism, and closes there.

### The exhaustive matrix

Enumerate the dimensions the class spans (for a cache-invalidation fault,
every kind of thing a cached result depends on, crossed with every kind of
edit that can move one) and parametrise a single test over the product,
rather than adding a cell per case as it occurs to you.  The enumeration
comes from the code that makes the decision (what the key is built out of,
which arms the dispatch has), so a dimension the code has and the matrix does
not shows up as a missing row instead of as silence.  Every product that is
NOT a cell is stated with its reason in the pull request body: a vacuous cell,
one whose premise cannot fail, is worse than an absent one, because it reads
as coverage.

Label a cell by what it can hold to account, and assert the label.  A cell
whose edit leaves the input valid exercises the machinery under test; one
whose only reachable edit makes an earlier stage refuse (the checker, the
parser) exercises that refusal instead, and since the earlier stage runs on
both sides of any comparison, agreement there is architecture rather than the
thing being tested.  Both are worth keeping; conflating them is what turns a
matrix into a count.

Each cell needs a premise beside its assertion.  An equality cell ("the fast
path agrees with the slow path") is satisfied by two sides that are equally
wrong, so pair it with a status premise: the fixture verifies clean before
the edit, and the edit actually moves what the slow path reports.  A cell
that asserts a LITERAL status instead goes green for a compiler that has
stopped working.

`tests/test_composite_coercion_guards.py` is this shape for a rule code
generation applies off the typed program, the composite coercion: every
position the checker records a target type at (twenty, the pattern binders
among them, each at its nesting depth) crossed with fourteen composite shapes,
two forms (built in place, or opaque behind a slot) and three inputs, each
cell asserting the run (a negative component traps with the narrowing guard's
message, an allowed one runs to its value, an empty value passes the walk) and
the record (exactly one narrowing guard per coercion, each answered by its
row's record).  Its negative space is the three guards the obligation table
keeps apart from the walk's: a leaf the checker typed at `Nat` in place and
the construction hand-down, whose rows keep the store's own sign guard, and a
function boundary's tuple-component guard, whose entry rows answer the
argument's, each keeping its one guard.

`tests/test_obligation_table_1695.py` is the obligation table's instrument.  Its architectural cells hold the shape: every emitted
check names its row, every row a held function lists has one check or a
reason it has none, the verifier makes no guard claim of its own and
defines no mirror of code generation's decisions, it keeps no walk that
finds its own sites, no fallback for a row no discharge reaches and no
roster of guarded positions beside the row, and the corpus gate's
`KNOWN` and the generator's `KNOWN_CLASSES` are empty.  Its identity
differential runs over the corpus, the doc blocks and generator seeds 0 to
999, in both directions: every row of a verified function has exactly one
record and every record names rows (every record is keyed to its rows
where it is made and none reaches the settling without one), every `violated` record has its error and no site has more
errors than records, and every value leaf that narrows has a row (the
census for a site the table does not list, which the identity alone
cannot see).

### The verdict-signature diff

When a change moves *where* a decision is made rather than what it decides
(extracting a helper, rerouting callers, replacing one gate with another), run
the whole gate over a broad corpus at both revisions and diff the per-item
verdicts.  Name the deliberate movers in advance; everything else must be
identical.  A green suite cannot do this job, because it says every case it
happens to cover still passes, not that no case changed its answer.
`scripts/check_corpus_differential.py` is this shape for emitted WAT.

### The distrust corpus

`tests/test_distrust_corpus.py` is the instrument for the invariant that a
Tier-1 proof is never contradicted when the program runs.  It runs
`vera test --distrust` over every example and every `run`-level conformance
program, so each proved public function the generator can serve is executed
against the checks code generation emits for it, and a refuted proof fails its
program.  A proved function it cannot run is reported not exercised: one whose
parameters the generator does not encode (a generic, an `Array<UrlParts>`) or
whose precondition it cannot translate.  It can refute a proof only where a check exists and the generator
reaches the input (`@Int` and `@Nat` within 2^53); a missing check is the
reconciliation's class.  A trap is read against the reconciliation's
relation between a check and the records it stands for, so a check
whose record sits at another node (a refined parameter's guard and the
argument, a binder and the value it takes apart, a refined return and the
body, an arm and its join, a measure and its tail call) is attributed; a trap
at a check the relation joins to no record is counted as unattributed rather
than asserted away.  An entry check, a `requires` clause or a refined
parameter's guard, stands in a trial for the calls the trial's run can make
alone (`Reconciliation.entry_calls`), so another caller's record is neither
its proof nor its guard, and a reached call whose precondition the verifier
discharged without a record keeps a trap there unattributed.  The pull
request's suite runs it at 5 trials per function, and the nightly stress
workflow at 1,000.

### The architectural cell

A class whose boundary is architectural closes when its mechanism is gone,
and its instrument holds the tree to that rather than any one program: it
reads the source for the mechanism.  The class cell of
`tests/test_typed_program_1525.py` reads every function in `vera/` outside
`vera/checker/` and `vera/typed.py`, and fails on one that dispatches on an
expression's or a type expression's class (an `isinstance`, a `match` class
pattern or a table keyed by `type(...)`, however its file imports `vera.ast`)
and returns a type (a `vera.types` type or a type expression by its
annotation, or a string naming one: a primitive's or a WASM value's name, a
type expression's `.name`, a slot's `.type_name`), which is a second
derivation of a type the typed program holds.  Its exceptions are two
lists, each entry a function with its reason: `DELIBERATE`, the derivations
that stay (naming's slot names, which the check binds before any table
exists, the clone substitution, which writes the type expressions the typed
program then types, and `vera fmt`'s rendering of a type expression as its
source text), and `KNOWN`, code generation's seventeen readers of a written
type that [#1525](https://github.com/aallan/vera/issues/1525) still lists.  An entry whose function no longer derives a
type fails too, so the lists only shrink.

### Where an instrument runs

A class instrument is a burndown tool: it proves the class closed at the fix,
and it is not a cost every pull request pays on every platform.  Its file
carries the `matrix` marker at module level, naming the modules where its
class is decided, as paths from the repository root (the modules the fix
changed to close it):

```python
pytestmark = pytest.mark.matrix(decides=["vera/narrowing.py"])
```

The nightly lane, the full OS × Python matrix of a release and the coverage job
run every marked cell (`--matrix=full`), and so does any pull request that changes the
file or a module it names: CI's `plan` job lists the files under `vera/`,
the `tests/test_*.py` files and the scripts a matrix decides on (the job's
own `git diff` names them) that the pull request changes since its merge base,
and the shards hand that list to the suite as `VERA_MATRIX_CHANGED`
(one path per line).  Every other pull request runs a stratified sample of
the file (`tests/matrix_sample.py`), pinned for a week: a cell is chosen by a
hash of the ISO week and its node id, so every worker and every shard draws
the same sample, which the shards divide between them, and the next week draws another.
`--matrix-seed` names a past week to reproduce its sample, and
`--matrix=sample` samples every marked file whatever changed.

The sample keeps every test that is not parametrised, and every cell of a
parametrised function of at most twenty cells or one named for a `repro`.  Of
each larger function it keeps at least a tenth of the cells and never fewer
than twenty: the first and the last; every strict `xfail`, which pins an
open instance; every cell whose id carries `repro`, `red`, `mutant` or
`named` as a whole word; one cell for each value of every dimension no larger
than the sample; and one from each run of the collection order, which spreads
it across the loops the generator nests.

The cells that must run on every pull request (those that reproduce a
report, were red before the fix or kill a documented mutant) are kept by
three of those rules, so write each one as an unparametrised test, in a
function named for a `repro`, or as a strict `xfail`.  The keep words are a
fourth way in, but no cell id of a marked file uses `repro`, `red` or
`mutant` as a word (the one that carries `named` does so by accident),
and they match whole words only: as a substring, `red` would keep every
`declared` and `required` cell.

A test named on the command line below its file (`file.py::test_x`) runs in
full whatever the flag, and the pre-commit hook runs a staged test file with
`--matrix=full`.  The sample is drawn after `-k` and `-m` have selected, so a
`-k` that keeps part of a function keeps at least the floor of what it
selected.  A run's summary names each file it ran in full and the
change that put it there, and counts the cells it left out ("N matrix cells
sampled out"); they are deselected, never reported as skipped.

### When the class keeps widening

A fix whose review keeps finding new members of its class, each round's
instrument reaching what the last one could not, sits at the wrong layer.
Review is capped at three rounds; a fourth needs a written answer to "which
mechanism produces these members, and does this PR remove it?", and a class
that keeps widening goes to its mechanism's release.  A bug found in review is
filed, not folded in, unless it is a regression or a defect in the pull
request's own code.

## Program Generator

`tests/program_generator.py` writes a whole Vera program from a seed, and
`tests/test_program_generator.py` runs it in process through
`tests/pipeline.py`.  It samples programs the corpus does not hold: every
slot reference is computed from the generator's own binding stack, and every
contract is true of every input its `requires` admits, so a refutation, a trap
or a mismatch is the toolchain's or the generator's, never the program's own.

The generator (version two) writes type aliases (`type Score = Int;`, and refinements such as
`type Span = { @Int | @Int.0 >= -3 && @Int.0 <= 9 };`), up to three `data`
declarations beside a generic one (`Box<T>`) and a recursive one (`Chain`),
private generic helpers, `State` and `Exn` helpers (each written only where a
handler of its cell calls it), two to six functions, a module beside the entry
(`gen_lib.vera`, which the entry imports by a selective list of what it uses),
and a `main` that prints each public function's value.
A function is one of five kinds:

| Kind | What it is | Why its contract holds |
|---|---|---|
| Plain | version one's: `let`, `if`, `match` (constructor patterns with binders and wildcards, and `Int` and `Bool` literal patterns), arithmetic with `@Nat` narrowing and provable `@Nat` subtraction, division by a literal and by a divisor the verifier sees is positive, comparisons, the Boolean operators, constructions, and calls along a call graph without cycles | the `ensures` is written from what the verifier sees of the body |
| Recursive | a `@Nat` measure its `requires` bounds: if the measure is zero the base case, else a step that calls the function on the measure less one | the measure decreases; the `ensures` is a linear step's closed form, or the fixpoint of the body's interval with the call read at what the `ensures` states |
| Mutual | a parent and its `where` helper, each measured on a `@Nat`, each step calling the other | the same, over the two |
| Structural | a private function over `Chain` with `decreases(@Chain.0)`, recursing on the tail its pattern binds | the measure is structural, and every construction of `Chain` nests at most three deep |
| Non-commutative | two parameters of one type whose `requires` intervals cannot overlap, under `-`, `/`, `<` or `>` | the `ensures` holds for the operands' order the generator meant and not for the other |

A body adds to version one's the containers (`Array<Int>`, `Array<Option<Nat>>`,
an array of a data type, `Map<String, Int>`, `Set<Nat>` and a `Tuple`), read by
`array_length`, an index under the bound that proves it, `array_fold` with a
closure over its own two parameters, a `match` on `map_get`, `set_contains` and
`set_size`; `handle[State<Int>]` and `handle[State<Nat>]` with the canonical
clauses, where every `put` keeps the cell inside its bound, and a `State`
helper's call under one; `handle[Exn<Int>]` and `handle[Exn<Nat>]` over a
`throw` or an `Exn` helper's call; calls of the generics, each at a type its
`where` clause admits, and of the module's functions; and slots named by
aliases, a refined parameter and a refined `let` among them.  A public function
takes `Int`, `Nat` and `Bool` parameters, and aliases of them, the types
`vera test` generates.  A generic's call, a fold, an element read and an `Exn`
handler's value are stand-ins to the verifier, carrying their type's facts
alone, so a contract the generator writes rests on one only through those
facts: a `State<Nat>` cell's read is a `Nat`, a `State` handler with the
canonical clauses has its body's value, a `match` on `map_get`'s result has
its arms' value, a literal keeps its length whatever its elements, a call
taking a stand-in keeps its `ensures`, and a `let` of any of them holds the
value's own term.  A construction is a term of
the sort of its checked type, whatever file declares the type, so a contract
may rest on one in place.  A fold is an `@Int`, its
closure's return type, whatever its initial value (spec §4.2), and the
generator writes no `let @Nat` of one.

Each program is held to the generator's contract and four differentials:

| Check | Holds | A failure is |
|---|---|---|
| Contract | each file passes `vera check` with no diagnostic and is in `vera fmt`'s canonical form, and `vera verify` answers every query of the entry and of the module inside its default budget with no error | a program the generator wrote wrong, or a true contract the verifier refuted |
| (1) Load | the module compiles with no E6xx diagnostic, exports exactly the public functions, and runs each on the arguments the generator chose for it | a program that checks and does not compile, load or run |
| (2) Reconcile | `vera/reconcile.py`'s join reports no mismatch outside the known classes | a runtime check claimed with no guard, or a guard with no record |
| (3) Distrust | `vera test --distrust` reports no refuted proof (E703), no trap it cannot attribute, and no failing trial | a Tier 1 proof, or a true contract, contradicted at run time |
| (4) Warm | the program and the four edits `program_generator.edits` writes for it (a literal moved inside its interval, a `let` added, a non-commutative pair's operands swapped, a function added with a call to it, a `requires` tightened inside its callers' arguments, a contract broken and then restored) go in order to one `VerificationSession`, as the language server sends a document's text, and each text alone to a fresh session; the two report the same obligations, with the same statuses at the same places, and the same diagnostics | a warm session that replays a stale verdict |

A counterexample's values are read from the query in a new solver context, so
the values a diagnostic lists are the same after any history
([#1785](https://github.com/aallan/vera/issues/1785)).  Where that context's
check does not return `sat` inside the query's budget, the diagnostic lists no
value and says they are withheld; its verdict, code and location stand.  The
warm differential compares each diagnostic whole: an edit whose two sessions
differ in a counterexample's values alone disagrees, and so does one where a
single session withheld them.

**Known classes.**  `KNOWN_CLASSES` reads `scripts/check_reconciliation.py`'s
`KNOWN` as classes, each by its mismatch's kind, obligation and emitter and by
the shape of its site, which its predicate reads from the program as written.
Both are empty: the join keys on the rows the records and the checks share,
and each class it could report (an `@Int` division, a division by a non-zero
literal, a narrowing into a refinement of `Nat`, a refinement check on a value
the declarations already give the refinement, a join of a refined arm with an
unrefined one, a composite coercion, a later array element) is a repro in
`_RETIRED_CLASSES` that reports nothing.  A `nat_bind` guard at a `@Nat`
binder of a field the declarations type `Nat` makes no find, since code
generation and the verifier both read the binder's source.
A find of the load, reconcile or distrust differential is a class of code
generation's own reading of a value's type when it vanishes with each fold and
each handler a branch takes bound in place by a `let` of the type the checker
gives it (`{ let @Int = …; @Int.0 }`; `program_generator.bind_in_place`),
provided that program checks, verifies and makes no find outside the known
classes that the program does not; a find it makes again, in a known class or
not, has not vanished (a known guard at a value it binds is its own), and the
distrust run counted is then that program's.  Code generation reads every
value's type off the typed program, so no such class is open: the fold and
handler shapes make no find, and the classification's cells hold it to these
rules over a class they inject.
A find at those shapes that does not vanish under the `let` is reported.
A find inside a known class is counted under its issue, with its class and the
evidence in its record, and fails nothing; the night's report gives each class
its count, its programs and its first seeds.  No known class is left: the
reconciliation classes are retired, and each one's repro cell reports
nothing.

**Where it runs.**  Every pull request runs the contract and the four
differentials over twelve pinned seeds, which between them write every construct
of the grammar, with the instrument's own cells: a seed writes its program, its
module included, byte for byte, in the test's process and under two string hash
seeds; a hundred seeds reach every construct and keep the generator's
invariants; each differential reports a hand-written program that breaks it,
or a session built to break it, and passes its nearest neighbour that does not;
the retired classes' cells and the warm-model classification; the fold,
handler, `Nat` field binder and construction shapes that make no find, and
the classification's cells over a class they inject; and the minimiser's cells.  A pull request that
changes the generator, its instrument or the workflow also runs the short
night below; no other generator work runs on a pull request.
[`nightly-generator.yml`](.github/workflows/nightly-generator.yml)
runs the night's 1,400 seeds, a short night of 1,000 seeds on a pull request
that changes the generator, its instrument or the workflow, and any seeds
`workflow_dispatch` names.  The night is scheduled at 14:17 UTC and starts
when GitHub runs it, hours later on this repository.  A night's seeds start at
its day's offset from 2026-10-01 times 100,000, so no two nights share one.
On the runner's four workers the short night takes 1.24 s a program, so a
night of 1,400 is about 29 minutes of the step's 75 (nights on `main` have taken 27 to 41, and a slow runner 1.6 times that); on a laptop the warm differential is 0.87 s of a program's 1.20 s.

**A find.**  A find outside the known classes is minimised: a function, a
module's function or the module dropped with a literal standing in for each
call, a data declaration, an alias, a print, a statement or a `let` dropped,
an expression replaced by a smaller one (a handler, a recursive call or a fold
by a literal of its type), one change at a time while the find holds and the
program stays one the generator could have written
(`program_generator.well_formed`).  Its record, under
`VERA_GENERATOR_OUT` and in the run's `program-generator-night` artifact,
names the seed and the differential, and gives the minimal program and what
the generator expected of each of its functions: the contract it wrote, the
interval the verifier can see, the one a run can reach, and the value an exact
`ensures` states on the failing arguments.  A failed scheduled night files or
updates one issue, labelled `generator-find`, carrying the night's report.

```bash
python -m tests.program_generator 1234                                  # the program seed 1234 writes, its module after it
VERA_GENERATOR_SEEDS=1234 pytest tests/test_program_generator.py        # the contract and the four differentials over it
VERA_GENERATOR_SEEDS=0-999 VERA_GENERATOR_OUT=out pytest tests/test_program_generator.py -n 4
python -m tests.program_generator summarize out                         # the report a night posts
```

Closures beyond `array_fold`'s argument, effect-row variables, parameterised
aliases, user-declared effects and abilities, `String`, `Float64` and `Byte`
values beyond `main`'s output and a map's keys, relational preconditions and
the product of two variables are outside version two's grammar, and so is an
index into anything but a `let`-bound array literal.  A fold as a scrutinee or
as a constructor's argument, and a branch whose every arm is a fold, a `throw`
or a handler, are inside it and make no find (the `test_repro_*_makes_no_find`
cells); so is an arithmetic argument at a generic's type variable, whose call
runs against the instance the checker chose.

## Adding Tests

When extending the compiler, add tests following the existing patterns:

1. **New grammar construct:** Add parser tests to `test_parser.py` (positive and negative)
2. **New AST node:** Add transformation tests to `test_ast.py` (check node fields, spans, serialisation)
3. **New type rule:** Add checker tests to the matching `test_checker_*.py` phase file using `_check_ok()`/`_check_err()` (imported from `tests/checker_helpers.py`)
4. **New SMT support:** Add verifier tests to the matching `test_verifier_*.py` theme file using `_verify_ok()`/`_verify_err()` (imported from `tests/verifier_helpers.py`)
5. **New codegen support:** Add compilation tests to the matching `test_codegen_*.py` feature file using `_compile_ok()`/`_run()`/`_run_trap()` (imported from `tests/codegen_helpers.py`)
5a. **New multi-module test (any suite):** Build the imported modules with `resolved_module()` / `fake_resolved_module()` from `tests/module_fixture_helpers.py`, never a local tempfile copy
6. **New example program:** Add to `examples/`; the round-trip tests include it automatically
7. **New error pattern:** Add formatting tests to `test_errors.py`
8. **New tester feature:** Add tests to `test_tester.py` using `_test(source)` helper
9. **New host binding:** Add parity tests to `test_browser.py` to ensure the JavaScript runtime stays in sync with the Python runtime

## Validation Scripts

The scripts in `scripts/` validate cross-cutting concerns beyond unit tests.  `build_site.py`, `render_status.py` and `render_lists.py` generate rather than check, and the documentation gates share the fence-marker reader `scripts/doc_annotations.py`, a helper module rather than a gate:

| Script | Runs | What it validates |
|--------|------|-------------------|
| `check_conformance.py` | local (CI runs the suite's `tests/test_conformance.py` instead) | Every conformance entry holds at its declared level (parse/check/verify/run): positives pass; the negatives fail at the stage their `expected_error_stage` names (`parse`, `check` by default, or `compile`, which also asserts the program type-checks cleanly) with their `expected_error` E-code, and a `check`- or `compile`-stage negative must parse |
| `check_examples.py` | local (CI runs the suite's `tests/test_verifier_contracts.py` and `tests/test_pipeline.py` instead) | Every `.vera` example passes `vera check` + `vera verify` |
| `check_corpus_canonical.py` | hook, CI `lint` | Every corpus program (recursive over `examples/` + `tests/conformance/`) is in canonical form under `vera fmt` |
| `check_examples_readme.py` | hook, CI `lint` | Every `vera run` command in examples/README.md references an existing file and exported function |
| `check_doc_examples.py` | hook (CI runs the suite's `tests/test_check_doc_examples.py` instead) | Every Vera block in the agent-facing documents (SKILL.md, README.md, FAQ.md, EXAMPLES.md, DE_BRUIJN.md, PYPI_README.md, `spec/*.md`, `docs/index.html`, `docs/index.md`) parses, passes `vera check` (with no warning outside a named benign set) and `vera verify`, and prints exactly what each `vera:run` marker says, or carries a `vera:skip-<stage>` marker naming the stage and the codes it fails with; a block that exports a function names an invocation or a `vera:no-run` property that holds of each export it does not run; every `vera run examples/...` a document names is run unless `check_examples_run.py` already runs that exact invocation or skips that example by property; a block with no language tag fails it; a fragment is compiled inside the template it names; a tracked document with Vera blocks in neither `DOC_GATES` nor `NOT_GATED` fails it (see "Documentation example pipeline" below) |
| `check_diagnostic_examples.py` | hook, CI `lint` | Every `vera:diagnostic`-annotated ```` ```text ```` fence is byte-identical to the live diagnostic its program produces |
| `check_site_assets.py` | hook, CI `lint` | Generated site assets under `docs/` are up-to-date, and `check_fact_coherence()` verifies the load-bearing facts of `docs/index.html` and `docs/index.md` agree |
| `check_history_rows.py` | hook, CI `lint` | Every row of HISTORY.md's stage tables, a version's or an unversioned change's, is one sentence of at most 35 words, with at most one issue link and no em dash, and each stage's prose, its tagline included, is at most 85 words (#1880) |
| `check_doc_counts.py` | CI `plan` and `lint`; the release PR | The documentation's release-time checks, and nothing else: with `--release` (which CI turns on for the change that raises `[project].version`, `--release-if-version-raised`), that TESTING.md's generated status is what `render_status.py` writes now, save the scorecard's network and junit rows, which must each state the window they were measured over, and every `render_lists` block what `render_lists.py` writes now; with `--check-bug-issues`, that KNOWN_ISSUES.md's Bugs table has one row per open `bug`-labelled issue (it needs the GitHub API); with `--print-release-mode`, the release-mode answer ci.yml's `plan` job reads.  No hook runs it |
| `render_status.py` | the release PR | Writes TESTING.md's generated status, between `render_status` markers: the test totals from a `--matrix=full` collection, the per-file and skipped-tests tables, the counts of conformance programs, examples, corpus programs, built-ins, effects, spec chapters, hooks, CI jobs and gate scripts, and the scorecard (`scripts/scorecard.py`), whose rows that need the GitHub API or Codecov's `--github` measures, and whose worker-seconds and subprocess share `--junit PATH` reads from the junit file of a sample-mode run that loaded `tests/subprocess_census.py`.  The release PR runs it |
| `render_lists.py` | `--write` by hand when a source changes; `--check` in the release PR, through `check_doc_counts.py --release` | Writes the lists that have one source, each between `render_lists` markers: the built-in effect names, from the registry `vera effects --json` publishes, into the editor grammars under `editors/` and the two extension READMEs; the built-in type names, from `vera.types.PRIMITIVES` and `vera.prelude.reserved_type_names()`, and the built-in constructor names, from `vera.prelude.builtin_constructor_names()`, into the same grammars; and the limitation tables, from `limitations.json`, into KNOWN_ISSUES.md, vera/README.md, spec chapters 8, 9 and 12, SKILL.md and LSP_SERVER.md.  `--check` names each block that is not what `--write` writes |
| `check_limitations_sync.py` | hook, CI `lint`; weekly with `--check-states` (`limitations-sync.yml`) | `limitations.json` loads, and KNOWN_ISSUES.md's and SKILL.md's Bugs headings survive; with `--check-states`, every issue `limitations.json` names, and every issue in the Issue column of those two Bugs tables, is still open (it needs the GitHub API) |
| `check_changelog_updated.py` | pre-push hook, CI `lint` | A branch that changes substantive files adds a `changelog.d/` fragment, or a CHANGELOG.md entry (`Skip-changelog:` trailer to bypass), against the base its argument names: CI names the pull request's base branch, and with no argument it is `origin/main` |
| `check_changelog_fragments.py` | hook, CI `lint` | Every file under `changelog.d/` other than its README is a CHANGELOG fragment: named `<issue>.<section>.md` or `+<slug>.<section>.md` for a Keep a Changelog section, holding bullets and space-indented continuation lines only, with no blank line and one trailing newline |
| `check_diagnostic_fields.py` | hook, CI `lint` | Every diagnostic in `vera/` carries rationale + spec_ref, and errors also a `fix` (warnings exempt); every present spec_ref resolves to a real spec section; every literal `error_code` is registered in `ERROR_CODES`, and every `error_code` emitted from more than one distinct `(file, enclosing-function)` site has that exact site set declared in `KNOWN_MULTI_SITE_ERROR_CODES`, an undeclared or drifted reuse failing the gate; `# diag-fields-exempt: <reason>` waives missing or unresolvable fields only, never a wrong-but-resolving spec_ref or an unregistered error_code; and every location and quoted source line is built by `vera.errors.locate` / `locate_at`, every slice of a fix's text by `span_bounds` / `span_text`, outside the sites `PLACEMENT_EXCEPTIONS` names (#1636); and every code `ERROR_CODES` registers has a live site in `vera/` that can raise it |
| `check_explicit_encoding.py` | hook, CI `lint` | Every text-mode `open()` / `read_text()` / `write_text()`, `subprocess.run/Popen/check_output` text capture, and text-mode `tempfile.NamedTemporaryFile` under `vera/`, `scripts/` and `tests/` passes an explicit `encoding="utf-8"`; `# encoding-exempt: <reason>` opts a deliberate non-UTF-8 site out |
| `check_locked_installs.py` | hook, CI `lint` | Every install step in `.github/workflows/` takes its versions from `uv.lock` (`uv sync --locked`), is the runtime line `uv pip install --upgrade -e .` that follows it, pins its tool exactly (`name==1.2.3`, `npx name@1.2.3`), or carries a `# lock-exempt: <reason>` comment saying why it resolves afresh, which never lifts a tool named without an exact pin; every exact pin of `uv` names the same version.  It reads each `run:` value as the runner does (PyYAML, then the shell's command splitting, then `shlex`) and decides by an allow-list: an installer (`pip`, `uv`, `uvx`, `pipx`, `npm`, `npx` and the other package managers it names) in a form it does not recognise is refused ([How CI gets its tools](#how-ci-gets-its-tools)) |
| `check_pragma_placement.py` | hook, CI `lint` | Every `# pragma: no mutate` under `vera/` is filed by mutmut under the line it is written on: one after the closing bracket of a statement that spans lines is filed under the statement's first line, a bare one alone on its line protects no node, and a `block`, `start` or `end` inside brackets is read by no visitor (#1838).  It reads the comments with `tokenize`, without the engine; its tests hold it to mutmut's own visitor where mutmut is installed |
| `unicode_tables.py --check` | hook, CI `lint` | The generated tables of `vera/library/unicode.vera` are the Unicode Character Database's, in the version `VERSION` names (#509): the block is decoded, each property's values over every scalar value are held to the digest the script pins, and the values encoded again must give the block as it stands.  It needs no data file, and none is in the repository; `--write DATA` makes the block from the seven files, each held to its checksum |
| `check_test_drivers.py` | hook, CI `lint` | Every helper in `tests/test_*.py` (a top-level function, or a method of a top-level class, not named `test*`) drives the compiler pipeline through `tests/pipeline.py` rather than itself: through a stage function under whatever name it is imported as, `TypeChecker.check_program`, `CodeGenerator.compile_program`, `ContractVerifier.verify_program`, `ModuleResolver.resolve_imports`, `vera.cli.main` or a `cmd_*` command, or a subprocess whose command names `vera`; a stage function or a command counts when the helper reaches it through a value too: a dict's value, a list's or tuple's element, a parameter's default, or an argument a call to the helper hands it.  Its `ALLOWED` list names each helper that stays, with the reason, among them the CLI smoke's process driver (`CLI_SMOKE` in `tests/test_conformance.py`) and the helpers whose process boundary is what they measure, and an entry that names no driver fails the gate |
| `check_record_assertions.py` | hook, CI `lint` | Every test that asks whether a compiled module holds a runtime check (of a trap kind, from an emitter, for an obligation, how many, in which function) reads the module's record, `CompileResult.emitted_checks`, through `tests/pipeline.py`'s `checks`, rather than the WAT text: a site in `tests/*.py` that refers to `signal_call_pattern`, `TRAP_SIGNAL` or `CONTRACT_SIGNAL`, holds a string naming `vera.trap` or `contract_fail` outside a docstring, or uses a module-level name bound to one, fails it unless its `KEPT` list names the site with the reason it stays on the text (the oracle in `tests/test_emitted_checks_1479.py` and `tests/test_named_traps_1479.py` that holds the record to the signals the text calls, a test of how a check is rendered, the module `vera compile --wat` prints, a host-side name), and an entry that names no site fails the gate |
| `check_e602_clean.py` | CI `lint` | No unexpected E600/E601/E602 silent-skip sites outside the explicit allowlist |
| `ci_changes.py` | CI `plan` | Whether every file a pull request changes, from its merge base, is one of the VS Code extension's own (under `editors/vscode/`, its code, manifests and icon, not its grammar or documents), which no filtered job reads; `inert=true` stands those jobs down ([CI Pipeline](#ci-pipeline)) |
| `check_examples_run.py` | local (CI runs the suite's `tests/test_check_examples_run.py` instead, its `TestRealExamples` in `eager-gc` under `VERA_EAGER_GC=1` too) | Every `examples/*.vera` either runs trap-free under the native runtime or carries a documented skip property.  Two signals, as in `check_examples.py`: the exit code, and an output signal (every spec names its entry point (so a privatised or renamed `main` exits 1 instead of silently running another export) and every example that declares a resource effect or calls a resource operation pins a success sentinel (so a vanished fixture fails rather than passing on a graceful arm), the set being derived from those declarations rather than named).  An unclassified example is an error, and TESTING.md's execution-coverage table must match the script's own classification |
| `check_reconciliation.py` | local, and the burndown (CI runs `tests/test_reconciliation.py` instead) | Every corpus program's runtime-check claims against the checks its compiled module holds: each program goes through check, verify, compile and `vera.reconcile.join` in process, exactly as `vera verify` runs them, and the gate fails on a mismatch its `KNOWN` allowlist does not name (a `tier3` record no emitted check answers, a check no record accounts for, a site the join cannot place), on a `KNOWN` entry the join no longer reports (its issue is fixed, so the entry comes out), and on a program stopping before the join where the manifest does not say it should.  Every `KNOWN` entry names its open issue, the mismatch kind, the obligation kind and the site |
| `check_doc_builtin_shadowing.py` | hook, CI `lint` | No documentation example defines a function named after an opaque verifier-modelled built-in (would fail `vera check` with E151); the `spec/09` signature reference is exempt |
| `check_grammar_alignment.py` | hook, CI `lint` | Every rule header in `spec/10-grammar.md`'s EBNF has a same-named rule in `vera/grammar.lark`, and the reverse; every terminal is declared and referenced within its own file, every regex-bodied terminal carries the same pattern in both, and each shared production's right-hand side refers to the same rules and terminals.  The *shape* of a right-hand side (alternation, grouping, repetition) is not compared |
| `check_distribution.py` | CI `package-distribution`; `release.yml`'s build | The built wheel and sdist carry the project's own name and version, ship the files the installed package needs plus a packaged LICENSE, and exclude `tests/` and generated Python files |
| `check_wheel_availability.py` | CI `wheel-preflight` | Every runtime dependency ships wheels for all supported platforms |
| `check_licenses.py` | hook, CI `lint` | All installed packages have MIT-compatible licenses |
| `build_site.py` | hook (CI checks its output with `check_site_assets.py`) | Regenerates the AI-readable site assets that `check_site_assets.py` verifies |
| `check_corpus_differential.py` | local, by hand: a burndown instrument | Compiles every corpus program at two revisions and reports the ones whose WAT moved, including the ones that compile on only one side (below) |
| `matrix_gate.py` | CI `matrix-gate` | Whether the full test matrix ran wherever the change raises `[project].version`, and passed: a verdict from the plan job's result and release answer and the matrix's result and, wherever the matrix ran, the run's job listing (read by `run_jobs.py`), which must hold every cell the matrix runs, each part of each image and Python version once, each blocking one concluding `success`; it hands the failed cells to `matrix-issue`.  On the push of a release merge whose matrix `plan` told to stand down, the verdict is the same reading of the release pull request's run, which it finds itself; `--find-proof` is `plan`'s question, whether there is such a run |
| `matrix_rerun.py` | `matrix-rerun.yml`, when a run of CI or of Nightly matrix on `main` completes in failure | Whether the run lost only jobs GitHub dropped unrun (cancelled, no steps, the annotation that no runner took it) and matrix-gate failing on them, on Nightly matrix's scheduled run or CI's push run, below the third attempt; if so, re-runs its failed jobs |
| `run_jobs.py` | `matrix_gate.py`, `matrix_rerun.py` and `scorecard.py` import it | The one reader of a run's job listing: 20 jobs a page, since GitHub ends a request at about ten seconds; taken only when it holds as many jobs as its `total_count` and none twice; a read that fails for a reason that passes made again, up to eight times, 20 seconds apart, none starting after 30 minutes |
| `await_ci.py` | `release.yml`'s first job, on a dispatched production recovery | Waits for CI's run on the commit a recovery publishes, and fails unless that run succeeded: a completed run passes only with the conclusion `success`, and no run, or one still going, at 180 minutes fails |
| `release.py` | `release.yml`; the release PR | Plans a release from `[project].version` and its CHANGELOG section, writes the notes and the checksum manifest, and verifies the registry's files and hashes; the release PR assembles the CHANGELOG section from the `changelog.d/` fragments with `assemble` ([RELEASING.md](RELEASING.md)) |
| `mutate_diff.py` | `mutation-diff.yml`, on a pull request that changes a `vera/**/*.py` file, `uv.lock` or either mutation lane's files; local ([MUTATION.md](MUTATION.md) § CI) | mutmut over the lines a diff writes, the mutants whose node starts on a line the diff adds or, where a hunk removes lines and adds none, on the line that now follows the removal, or on the first line of a call, match, assignment, operation, comparison, conditional expression or lambda that spans one of those lines, in the functions that hold them, in a scratch tree of its head: the selection's counts, a row per changed function, the survivors' `mutmut show` diffs and a JSON record, and the exit code 2 (the engine, a mutant it cannot place or the lane itself stopped the run) or 0, survivors included, the headline listing the survivors with a notice annotation, counting any function no in-process test reaches, or saying, with a warning annotation, that the run is incomplete when the budget ran out or a mutant was left undecided |
| `mutate_sweep.py` | `mutation-nightly.yml`, nightly at 21:00 UTC and on demand; local ([MUTATION.md](MUTATION.md) § The measure-all baseline) | The nightly sweep over a sample of `vera/`'s mutants: counts every function's mutants with mutmut's own visitor through the engine, plans a night of the cycle's sample from the state the last night left and runs one job's slice of it (`night`), starts that slice under the memory bound and follows it across the job's steps, uploading its partial record in legs (`start`, `leg`, `finish`), folds the night's slices into the state (`stitch`), writes a closed cycle's `mutation-summary.csv`, `mutation.json` and survivor inventory with the score's 95% interval (`summary`), and prints the workflow's matrix (`matrix`); `night` exits 2 when a slice's engine or lane fails or its listing maps a mutant to no planned window, and `stitch` on any of the night's red rules ([MUTATION.md](MUTATION.md) § A night that stops short: those, records that disagree, more than two slices with no record, an empty plan with the cycle open, a second night in a row that decides no mutant, a slice lost two nights running on the same plan with nothing decided) |
| `mutation_report.py` | local ([MUTATION.md](MUTATION.md)) | Turns a local `mutmut` run of one module into `mutation-summary.csv`, the README badge's `mutation.json`, and the survivor inventory for [#387](https://github.com/aallan/vera/issues/387); the committed core baseline is its output, until the nightly sweep's first closed cycle replaces it |

The Runs column says where each script runs: *hook* is the commit stage of `.pre-commit-config.yaml` and *pre-push hook* its push stage, a CI job is the job in [`ci.yml`](.github/workflows/ci.yml) that runs the script, and *local* means nothing runs it for you.  `build_site.py` is the generator whose output `check_site_assets.py` verifies.

`check_corpus_differential.py` compiles every corpus program at two revisions and reports the ones whose WAT moved, including the ones that compile on only one side: the measurement behind a "codegen is unchanged" claim, and the scope list when output is meant to change. It takes minutes rather than milliseconds, so it is a burndown instrument run by hand (`--base-ref origin/main`), not a hook and not a CI gate; a test asserts its absence from `.pre-commit-config.yaml`. `check_doc_counts.py --check-bug-issues` is opt-in for a similar reason (it needs the GitHub API, which a commit hook must not use) and belongs to the release PR (see `RELEASING.md`).  So do `render_status.py` and `check_doc_counts.py --release`, for a different reason: the counts move with every pull request, so the release PR is the one that writes them, and the one that checks they are current.

### The zero form of the Bugs table

`KNOWN_ISSUES.md`'s `## Bugs` table has one row per open `bug`-labelled issue, and `check_doc_counts.py --check-bug-issues` holds the two together when a release is cut.  The table has to be readable at **zero**, the state a burndown aims for: the `## Bugs` heading stays, its standing description of what the table is stays, the table goes, and the section's last non-empty line is exactly `No known bugs.`

The marker is compared as a whole stripped line, so a quotation of it inside a sentence is not a claim, and text after it is an error.  A marker and a table cannot coexist in either order, not even a leftover header row, because such a section claims both some open bugs and none.  A table emptied *without* the marker stays unreadable, which keeps "the last row was deleted by accident" an error.  `SKILL.md`'s "Known Bugs and Workarounds" uses the same marker text by the same convention; nothing counts its rows, so only the heading surviving is gated there (by `check_limitations_sync.py`).

### Documentation example pipeline

`check_doc_examples.py` holds every agent-facing document to one standard.  Its `DOC_GATES` list names the documents; `NOT_GATED` names the tracked documents with Vera blocks it leaves alone (the generated `docs/SKILL.md` and `docs/llms-full.txt`, which `check_site_assets.py` holds equal to their gated sources, and the issue templates' empty fences), each with its reason.  A tracked document with Vera blocks in neither list fails the gate, and so does an entry that no longer matches a document.

Two parsers say which lines of a document are code, and no rule of the gate reads a line to find out: `markdown-it-py`, a CommonMark parser with GitHub's tables turned on, for Markdown, and Python's `html.parser` for an HTML page and for the HTML inside Markdown.  One function, `_read` in `scripts/doc_annotations.py`, says what a document's code blocks are and where.  The gate has them from `read_path`, and a script or test that needs the lines outside them too has the same blocks from `read_document` (a test through `tests/doc_fences.py`).  A block is read or its document is refused:

- a Markdown fence is read wherever the parser finds one, in a quote or a list item too, and refused when it never closes or holds the opening of another as long as itself;
- an indented code block states no language, and is refused;
- a `<pre>` has one written form: `<pre class="language-NAME">`, then text and `<span class="NAME">` with `</span>`, then `</pre>`.  A `<` in the text is `&lt;`, a new line is a line end, not `<br>` and not a reference such as `&#10;`, and each mark of a run of three backticks or tildes is `&#96;` or `&#126;`.  One function, `_judge_source` in `scripts/doc_annotations.py`, holds the source of the block to that form, both tags included, and refuses the document for anything else in it;
- `<samp>`, `<kbd>`, `<tt>`, `<textarea>`, `<xmp>`, `<listing>`, `<plaintext>`, any other element with a `language-` class, and one with a monospace or `white-space` style are refused.

Inline code is no block: a backtick span, or `<code>`, text on one line, and `</code>`, with nothing else in either tag, which the same function holds it to.  Text that a stylesheet alone shows as code is outside the gate.  The text of a Markdown comment that is no marker goes through the same reader, and a comment that holds code refuses its document: no page shows it, but an agent reads the file.  In HTML, each tag that the parser gave no element for (in an attribute, a comment, a declaration, a script, or anywhere else) is read by itself, and refuses its document where it is code.  A fence in an HTML page is text, and is not read.  A marker is a comment that the parser reads as one: marker text in a script or an attribute is text.

GitHub reads some Markdown otherwise than CommonMark does, and the gate may see more code than the page shows, never less.  A document is refused where a difference could move a block: a footnote definition, a `$$` or dollar-backtick formula, a white-space character other than a space or a tab, a fence inside an HTML block, markup inside a comment in a paragraph, and an alert or front matter that changes which lines are code.  `tests/test_doc_block_forms_2135.py` generates documents and holds the gate to pandoc's reading of each, which `tests/fixtures/doc_block_forms_pandoc.json` records.  It also puts a block in each region of HTML that is not an element's content, and holds the gate to every one that the line reader before the parser saw, which `tests/fixtures/doc_block_regions_main.json` records.  `tests/test_doc_pre_form_2135.py` puts each construct of HTML before a `<pre>`, in its opening tag, its text and its end tag, and after it, and holds the gate to reading or refusing whatever stands between the opening and the next `</pre>`.

A fence's language is its tag, the first word of its info string, and nothing else; an HTML `<pre>` block states its language as a `language-<name>` class.  A block with no tag fails the gate, with its file and line, and so does a tag outside the closed set `LANGUAGES` (`bash` is the tag for commands, with their output or without; `text` is the tag for output alone, diagrams and pseudocode).  The gate never guesses a language from what a block holds.  A tracked document in neither list may have no untagged block either, since one would hide a Vera block from the rule above.

A `vera` block is a whole program, or a fragment of one.  A fragment names a **template**, the program text it belongs in, written once in the same document as a comment that no reader sees:

```text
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
<!-- vera:run fn="example" stdout="3" -->
```

The hole, `$fence`, is on a line of its own and outside every comment and string, and a template has exactly one.  A fence that lists entries with nothing between them takes the other hole, `$line`, at the end of a line: each line of the fence that holds code takes what the template writes before the hole, so `, $line` inside `Tuple(() ... )` separates the entries where the reader sees no commas.  The gate puts the fence's lines there and infers nothing: the result goes through the stages a whole block goes through, every other marker applies to it, and a diagnostic names the document's own line.  `sample` is code that fits the hole.  A template passes parse, check and verify around its own sample or is refused, and no fence inside a refused template is compiled: that is the one decision about whose fault a failure is, so a skip marker excuses the fragment and never the program around it.  Whether the sample is the right one for the prose is a line of the diff for the reviewer.  A template that is unnamed, defined twice, named by no fence, or missing its hole fails the gate.

Each gated block goes through four stages in order, and stops at the first it fails:

| Stage | Passes when |
|-------|-------------|
| **parse** | the block parses |
| **check** | `vera check --json` accepts it, and it draws no warning outside `BENIGN_CHECK_WARNINGS` (W001 typed holes, W002 eager async, E310 unreachable arms).  Every other checker warning names something the block does not define, which code generation refuses; a warning the checker gains later fails here until it is classified |
| **verify** | `vera verify --json` accepts it |
| **run** | for each `<!-- vera:run fn="..." args="..." stdout="..." -->` marker, `vera run --fn` exits 0 and prints exactly `stdout`; a marker gives a `reason` in place of `stdout` only for a function whose result `vera run` prints as an address, since a scalar or a String prints as a value.  A block that reaches this stage and exports a public function carries run markers or a `<!-- vera:no-run category="..." reason="..." -->`.  Where it carries a no-run marker, the property is held per exported function, over the functions of the block that export reaches: each export either holds it or runs |

The check and verify stages call the CLI's own `cmd_check` and `cmd_verify` in process, so a block gets the verdict its reader would, import resolution included: the blocks resolve `vera.*` imports against the stub modules in `examples/vera/`.  The run stage starts `python -m vera.cli run` in a subprocess, with the environment variables that change what a program does removed.

A block that is deliberately wrong or partial carries `<!-- vera:skip-<stage> category="..." code="..." reason="..." -->` before its fence, one per stage.  A marker is a comment by itself, and belongs to the block that comes next in the same quote, list item or page.  `code` names the code of each diagnostic the failure carries, repeated once per diagnostic (`code="E200 E200"` for two), and is required at the check and verify stages and on a WRONG marker, so a marker excuses the failure it describes: a second failure in the same block still fails the gate, the same code included, and so does a marker naming a diagnostic the failure no longer carries.  A `vera:diagnostic` pair marks its program as failing at the pair's stage with its `error_code`, but only at a stage `check_diagnostic_examples.py` replays, and that script scans every gated Markdown document.  The gate still runs a marked stage, and a block that passes it carries a stale marker and fails the gate until the marker goes, so the skip surface shrinks as features land.  A category or reason must say something.  The skip categories are a closed vocabulary, defined in `scripts/doc_annotations.py`, and the gate prints each document's counts by stage and category on every run:

| Category | Meaning |
|----------|---------|
| FRAGMENT | not a complete program: an expression, a statement, a clause or a signature.  A template reads it instead, and `UNREAD_CEILING` holds the number that still carry this marker |
| INCOMPLETE | complete declarations that use a function, type or module the block does not define |
| FUTURE | syntax or a feature the spec describes that the reference compiler does not implement |
| ILLUSTRATIVE | a construct shown in a form the toolchain does not accept as written: a deliberately loose contract, or a declaration shown the way the compiler injects it |
| WRONG | a deliberate mistake the prose labels as one; the marked stage is where the toolchain rejects it |

The `vera:no-run` properties are a second closed vocabulary, `NO_RUN_PROPERTIES` in the gate.  A block carries at most one `vera:no-run` marker per category, so exports that need different properties each have one.  `network`, `api-key`, `stdin` and `long-running` take `check_examples_run.py`'s own definitions, and `non-scalar-entry`, `typed-hole` and `fixture` are the gate's.  Each property is held per exported function, over the functions of the block that export reaches through its calls: an export the property does not hold of runs under its own `vera:run` marker, and a marker that holds of no export the block leaves unrun is stale.  A typed hole is held of the whole block, because `vera run` refuses a program that holds one (E614).  A run marker gives a `reason` in place of `stdout` only for a function whose result `vera run` prints as an address (a returned array, `Option` or `Result`); a scalar or a String prints as a value, so its marker pins `stdout`.  An unpinned run still runs, so a trap still fails it.

A marker at the parse stage means nothing reads the block: no program was compiled from it.  The gate prints the number of those per category (WRONG apart, whose blocks are meant not to parse) and `UNREAD_CEILING` in the gate holds each one.  The constant equals the count: a run over every document fails when the count is above it, and when it is below, until the constant is lowered to match.  `tests/test_doc_fences_2135.py` holds that no constant exceeds its first value.  Nothing refuses a constant raised again within that value, and nothing can tell a Vera fragment that takes the `text` tag, or a marker of another category, from one that should: each is a line of the diff for the reviewer.

Every `vera run examples/<name>.vera` invocation a gated document names is run too, unless `check_examples_run.py` already runs that exact invocation or skips that example by property.

Markers travel with their fence through document edits, so there are no line numbers to maintain.  `build_site.py` strips them from the generated site assets.

## JSON Output Stability

`vera check`, `vera verify`, `vera test`, `vera compile` and `vera run` each take `--json` and emit structured JSON for downstream tooling (CI pipelines, IDE plugins, agent feedback loops).  The field set is a public API; [`spec/00-introduction.md` §0.5.8](spec/00-introduction.md#058-machine-readable-output---json) has the stability rules.  Tests in `tests/test_cli.py` assert on the documented field set, so a regression that drops a documented field will fail at least one test.

### `vera check --json` / `vera verify --json`

Top-level:

| Field | Type | Description |
|---|---|---|
| `ok` | bool | `true` iff the file passed all checks at the requested stage; the canonical exit-code signal |
| `file` | string | The source file checked (echoes the path argument) |
| `diagnostics` | array | List of error-severity `Diagnostic` objects (see below) |
| `warnings` | array | List of warning-severity `Diagnostic` objects |
| `verification` | object | Only on `vera verify --json`: the counts `tier1_verified`, `tier3_runtime` and `total`, the `assumptions` taken on trust, and the `timeout_ms` budget |
| `obligations` | array | Only on `vera verify --json`: one entry per reified obligation, with its `kind`, `status`, `description`, `location` and `error_code` |
| `reconciliation` | object | Only on `vera verify --json` without `--no-reconcile`: the join's counts and each mismatch, or `{"skipped": "<reason>"}` |
| `slot_environments` | array | Only when `--explain-slots` is passed: per-function slot tables |

`Diagnostic` shape: `severity`, `description`, `location`, `source_line`, `rationale`, `fix`, `spec_ref`, `error_code` (the `error_code` set is documented in `vera/errors.py::ERROR_CODES`).

### `vera test --json`

Top-level:

| Field | Type | Description |
|---|---|---|
| `ok` | bool | `true` iff `summary.failed == 0`, nothing is refuted, and no error diagnostics; the canonical exit-code signal |
| `file` | string | The source file tested |
| `functions` | array | Per-function `FunctionTestResult`: `name`, `category` (one of `"verified"`, `"tested"`, `"failed"`, `"skipped"`, and under `--distrust` `"refuted"`), `reason`, `trials_run`, `trials_passed`, `trials_failed`, `failures` (up to five failing trials, each with `args` (each argument by its slot reference, as the JSON value of its Vera value: a `Bool` is `true` or `false`, not the `1` or `0` the compiled function receives, a correction of the encoding spec §0.5.8 allows before 1.0 as a listed breaking change), `status` (`"fail"` for a broken contract, `"error"` for any other trap, and under `--distrust` `"refuted"` or `"unattributed"`), `message`, and `trap_kind`, the kind `vera run --json` names the same trap by).  Under `--distrust` only: each function's `proved` (the verifier proved its contracts), and each failure's `attribution` (what the trap stands for, in words) and `refutes` (the proved obligations it contradicts: `function`, `kind`, `expr`, `file`, `line`, `column`) |
| `distrust` | bool | Present, and `true`, only under `--distrust` |
| `summary` | object | Aggregate counts (see below) |
| `diagnostics` | array | Verifier-error diagnostics that fed into `"failed"` classifications |

`summary` field set:

| Field | Description |
|---|---|
| `verified` | Functions classified Tier 1 (proved by Z3) |
| `tested` | Functions exercised with Z3-generated inputs |
| `passed` | Subset of `tested` where all trials passed |
| `failed` | Verifier-refuted OR Tier-3-tested-with-trial-failures (under `--distrust`, also a proved function whose failing trials refute nothing) |
| `skipped` | Functions whose inputs cannot be Z3-generated (for example ADT parameters) |
| `total_trials` | Sum of trials run across all tested functions |
| `total_passes` | Sum of passing trials |
| `total_failures` | Sum of failing trials |
| `unlisted_errors` | Verifier-error diagnostics whose attributable function is not in the displayed `functions` list (`--fn` filtering, private helpers) |
| `refuted` | Only under `--distrust`: proved functions a trial refuted (each with an E703 error) |
| `unattributed` | Only under `--distrust`: proved functions with at least one trial whose trap could not be attributed to an obligation |

### `vera compile --json`

| Field | Type | Description |
|---|---|---|
| `ok` | bool | `true` iff the module was built |
| `file` | string | The source file compiled |
| `exports` | array | The names of the functions the module exports |
| `diagnostics` | array | Empty when the module was built; otherwise the error that refused it |
| `warnings` | array | Code generation's warning-severity `Diagnostic` objects |

### `vera run --json`

| Field | Type | Description |
|---|---|---|
| `ok` | bool | `true` iff the call returned |
| `file` | string | The source file run |
| `function` | string | The function called: the one `--fn` names, else `main`, else the first export |
| `value` | number, string or null | The value the function returned: a number, the text of a `String`, or `null` for `Unit`. An `Array` or data-type result is reported as its address in the module's memory |
| `stdout` | string | What the program printed |
| `stderr` | string | Present only when the program wrote to standard error |
| `exit_code` | int | Present only when the program ended through `IO.exit` |
| `warnings` | array | Present only when code generation warned |

A call that traps gives `ok: false` and one `E800` entry in `diagnostics`, which adds `trap_kind` and `frames` (the source backtrace) to the `Diagnostic` shape; `stdout` and `stderr` are present when the program wrote to them before it stopped.

### Stability contract

Per `spec/00-introduction.md` §0.5.8: fields MAY be added (consumers MUST tolerate unknowns), fields MUST NOT be removed or renamed without a major version bump, and field semantics MUST NOT change.  `ok` is the canonical gate; downstream CI SHOULD read it rather than parse field-by-field.

## Pre-commit Hooks

The hooks are defined in `.pre-commit-config.yaml`, the authority on each one's command and trigger; the table below follows its order.  The hooks marked (pre-push) run at the push stage, after `pre-commit install --hook-type pre-push`, and the rest at the commit stage, after `pre-commit install`.  Many commit-stage hooks use per-hook `files:` / `types:` filters and fire only when matching files are staged, so a docs-only commit triggers a small subset and a compiler change triggers most.  No hook checks a count: the release PR writes and checks this file's generated status.

**What runs where.** The commit-stage hooks are the FAST gates: lint, types, the doc and consistency gates, and the tests a commit stages, so a commit takes minutes.  The slow gates run in CI only.  On every pull request: the full pytest suite under Python 3.12, in six shards on Linux and six on Windows (it carries the conformance suite), each class-instrument matrix sampled bar the ones whose file or deciding module the pull request changes ([Where an instrument runs](#where-an-instrument-runs)), the examples' `check`, `verify` and runs and every document's Vera blocks among its tests, the `[E600]`/`[E601]`/`[E602]` compile sweep, and the conformance and example runs under `VERA_EAGER_GC=1` (see [CI Pipeline](#ci-pipeline)); a pull request whose every file is one of the VS Code extension's own runs plan, lint, security and matrix-gate, and the rest stand down.  The whole OS × Python matrix, with every class-instrument cell, runs on a pull request that raises `[project].version`, on the push event its merge produces on `main` (a release) unless that pull request's own run tested the same files, and every night (`nightly-matrix.yml`, which calls `ci.yml`), and a failed cell on that push or a scheduled nightly run, bar the advisory aarch64 cell, files an issue; the nightly run also runs the watched images, advisory cells on the floating `-latest` labels and the newest release image, whose failure on a scheduled night files an issue and blocks nothing.  On the push event any other merge produces: the same jobs, with the shards replaced by one run of the suite that measures coverage and runs every matrix cell, since strict branch protection means the pull request's last run already tested that tree.  CI also runs every gate the hooks run, so a commit that reaches it without them (a `git rebase --continue`, which runs no hooks, or a contributor who never installed them) is still gated.  `tests/test_gate_placement.py` holds both halves to the two configuration files.

Full list:

| Hook | What it does |
|------|-------------|
| `trailing-whitespace` | Strip trailing whitespace |
| `end-of-file-fixer` | Ensure files end with a newline |
| `check-yaml` | Validate YAML syntax |
| `check-toml` | Validate TOML syntax |
| `check-merge-conflict` | Detect conflict markers |
| `check-added-large-files` | Reject added files >500 KB |
| `debug-statements` | Detect `pdb`/`ipdb` imports |
| `ruff check .` | Lint Python with ruff (the rule set `pyproject.toml` declares) |
| `ruff check --select S vera/` | The security rules over the compiler, spelled as CI spells them |
| `mypy vera/` | Type-check compiler in strict mode |
| `pytest-staged` | Run the `tests/test_*.py` files the commit stages, in full (four xdist workers, `--matrix=full`, so a staged class-instrument matrix runs every cell): the test that proves a change is in the commit that makes it |
| `pytest-collect` | Collect the whole suite (`pytest --collect-only`), so an import broken in a test file nobody staged fails in seconds |
| `check_corpus_canonical.py` | Every `examples/` + `tests/conformance/` program (recursive) is in canonical form (`vera fmt`) |
| `check_examples_readme.py` | `vera run` commands in `examples/README.md` reference existing files and exported functions |
| `check_doc_examples.py` | Every agent-facing document's Vera blocks parse, check, verify, and print what each `vera:run` marker says, or carry a `vera:skip-<stage>` marker naming the codes they fail with; a block that exports a function names an invocation or a `vera:no-run` property; every `vera run examples/...` a document names is run unless `check_examples_run.py` already runs that exact invocation or skips that example by property; every block states its language, a fragment is compiled inside the template it names, and every tracked document with Vera blocks is gated or listed as exempt |
| `check_diagnostic_examples.py` | Every `vera:diagnostic` fence matches the live diagnostic |
| `check_doc_builtin_shadowing.py` | No doc example defines a function named after an opaque built-in (would fail `vera check` with E151); `spec/09` signature reference exempt |
| `check_grammar_alignment.py` | Spec EBNF and Lark grammar agree on every rule name, every terminal, and the symbols each shared production refers to |
| `check_test_drivers.py` | Every test helper drives the compiler pipeline through `tests/pipeline.py`, or is named in the gate's `ALLOWED` list with its reason |
| `check_record_assertions.py` | Every test that asks whether a compiled module holds a runtime check reads the module's record through `tests/pipeline.py`'s `checks`, or its site is named in the gate's `KEPT` list with its reason |
| `check_diagnostic_fields.py` | Every diagnostic in `vera/` carries rationale + spec_ref, and errors also a `fix` (warnings exempt); every present spec_ref resolves to a real spec section; every literal `error_code` is registered in `ERROR_CODES`, and every `error_code` emitted from more than one distinct `(file, enclosing-function)` site has that exact site set declared in `KNOWN_MULTI_SITE_ERROR_CODES`, an undeclared or drifted reuse failing the gate; `# diag-fields-exempt: <reason>` waives missing or unresolvable fields only, never a wrong-but-resolving spec_ref or an unregistered error_code; and every location and quoted source line is built by `vera.errors.locate` / `locate_at`, every slice of a fix's text by `span_bounds` / `span_text`, outside the sites `PLACEMENT_EXCEPTIONS` names (#1636); and every code `ERROR_CODES` registers has a live site in `vera/` that can raise it |
| `explicit-encoding` | Every text-mode `open()` / `read_text()` / `write_text()`, `subprocess.run/Popen/check_output` text capture, and text-mode `tempfile.NamedTemporaryFile` passes `encoding="utf-8"` |
| `check_locked_installs.py` | Every workflow install comes from `uv.lock`, an exact pin, or a step whose `# lock-exempt:` comment gives its reason |
| `unicode_tables.py --check` | The Unicode tables of the standard library's text functions hold the values of each property's pinned digest, in the form `--write` gives |
| `check_limitations_sync.py` | `limitations.json` loads, and KNOWN_ISSUES.md's and SKILL.md's Bugs headings survive (offline; the weekly run adds `--check-states`) |
| `check_licenses.py` | All package licenses are MIT-compatible |
| `build_site.py` | Regenerate AI-readable site assets (llms.txt, llms-full.txt, robots.txt, sitemap.xml, index.md, SKILL.md) |
| `check_site_assets.py` | The regenerated assets are current, and `docs/index.html` and `docs/index.md` state the same facts |
| `browser parity` | Browser runtime matches the Python runtime across the surface the two share (the tests for the host-binding surface, when that surface changes) |
| `check_changelog_fragments.py` | Every `changelog.d/` fragment has a fragment's name and holds only bullets |
| `check-changelog-updated` (pre-push) | A branch that changes substantive files adds a `changelog.d/` fragment or a CHANGELOG entry |
| `uv-lock-check` (pre-push) | `uv.lock` is in sync with `pyproject.toml` |

Each validation hook fires only when files matching its own `files:` pattern in `.pre-commit-config.yaml` change, so that file is the authority on any hook's trigger set. The common patterns are `.vera` sources, `vera/**/*.py`, `grammar.lark`, and the documents a doc gate reads (the doc example gate fires on the documents it gates, its `DOC_GATES` list, and on the compiler, the examples and its own modules; a new document with Vera blocks is classified by the gate's run over every document, on any commit that fires it and in CI); narrower ones exist too, such as `vera/browser/*` for browser parity. The two pre-push hooks only fire at push time.

## Scheduled limitations sync

`.github/workflows/limitations-sync.yml` runs `check_limitations_sync.py --check-states` every Monday 07:00 UTC (and on demand via `workflow_dispatch`): every issue `limitations.json` names, the source of every limitation table, and every issue in the Issue column of KNOWN_ISSUES.md's and SKILL.md's Bugs tables, is queried against the tracker, and a closed issue still listed as a limitation fails the run, as does an issue whose state cannot be determined (a gh authentication failure, a rate limit, a timeout), which errors rather than passing vacuously.  It is **not** a required merge check: issue state drifts independently of any pull request, so the run is a signal, and a scheduled failure files or updates a `limitations-drift`-labelled tracking issue, as `nightly-stress.yml` does for its own.

## CI Pipeline

GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs the jobs below on every pull request into `main`, on the push event a merged pull request produces on `main`, and nightly, when [`nightly-matrix.yml`](.github/workflows/nightly-matrix.yml) calls it with `nightly: true`, on its schedule (a cron of 19:00 UTC, which GitHub starts hours later) or on demand.  A nightly run is a run of that workflow, Nightly matrix, which lists each job of `ci.yml` under the calling job's name (`CI / test (ubuntu-24.04, 3.11, part 1/4)`), so its completion starts no release (`release.yml` hears CI's runs alone).  Every job runs on an explicit image, never a `-latest` label, bar the watch job's cells.  They run in parallel, except that every job bar lint, security and the coverage jobs waits a few seconds for the `plan` job, **coverage** waits for its shards, and **matrix-gate** and **matrix-issue** wait for the matrix.  On a pull request whose every file is one of the VS Code extension's own, which [`vscode-extension.yml`](.github/workflows/vscode-extension.yml) builds and tests (the `plan` job's `inert` answer, `scripts/ci_changes.py`), the jobs that read none of them stand down: typecheck, eager-gc, browser-parity, wheel-preflight, dependency-audit, package-distribution and sbom are skipped, which reports success under each job's name, and the shard job's cells skip their steps, so all twelve report under their names, where a matrix job skipped whole would report one check under its unexpanded name; plan, lint, security and matrix-gate run.  That is the filter's whole reach: the suite reads the documents and the workflows, so a change anywhere else runs every job.  The conditional jobs: the **shard** job runs on a pull request; the **test** and **test-macos** jobs, the full matrix between them, run on a pull request that raises `[project].version`, on the push event its merge produces (a release) unless that pull request's own run tested the same files (**A release runs the matrix once**, below), and nightly, and stand down everywhere else; the **watch** matrix runs nightly alone; **matrix-issue** runs on a push or scheduled nightly run whose matrix failed, or where matrix-gate read a failed cell or a failed watched cell from the run's job listing; and the **coverage** job runs on the push event of every merge.  Each job's `name:` is its check's name:

| Job | Matrix / Runner | What it checks |
|-----|----------------|---------------|
| **plan** | Ubuntu | On a pull request and on a push, whether the change raises `[project].version` (`check_doc_counts.py --print-release-mode`: a pull request's head against its base, a push against the commit before it), which decides whether the change is held to the test matrix; on a push that raises it, also the run that already ran every cell of the matrix on the same files, if there is one (`matrix_gate.py --find-proof`), and then the test matrix stands down; on a pull request, also the files under `vera/`, the `tests/test_*.py` files and the scripts a matrix decides on (its `git diff` names them) that it changes since its merge base, which the shards hand the suite as `VERA_MATRIX_CHANGED`, and whether every file it changes is inert (`scripts/ci_changes.py`), which decides whether the filtered jobs run; its steps do not run on the nightly run |
| **shard** | Python 3.12 x Ubuntu and x Windows, in six shards each, on a pull request | The full suite, `pytest -v -n 4 --dist worksteal --durations=50 --shard=K/N`, uninstrumented: a test belongs to the shard its node id hashes to (`tests/shard.py`), so the shards are the suite between them, and each runs its share of the class-instrument matrices' sample, with every cell of one whose file or deciding module the pull request changes (`VERA_MATRIX_CHANGED`, [Where an instrument runs](#where-an-instrument-runs)); each log ends with its fifty slowest tests and their times (`--durations=50`), so what makes a cell long is read from CI |
| **test**, **test-macos** | The OS × Python matrix [README § Supported platforms](README.md#supported-platforms) lists, its advisory cell included, on a pull request that raises `[project].version`, a release merge's push that no run proves, and the nightly run | The full suite runs on all combinations, uninstrumented, and must pass on every cell but the advisory ones.  Each image and Python version runs it in parts, each a job of its own, `pytest -v -n auto --shard=K/N --matrix=full` (`tests/shard.py`), since GitHub stops a job at six hours and the suite with every matrix cell takes longer than that on one slow runner: four parts on every image.  The `test` job runs the Linux and Windows images and `test-macos` the macOS ones, whose cells are named `test (…)` too.  The two jobs' matrices in `ci.yml` state the images and the Python versions, and the `test` job's states the parts and the steps, which `test-macos` and `watch` take from it by YAML alias.  Every run of it runs every class-instrument cell (`--matrix=full`), a pull request's too, since a release rests on that run.  An advisory cell's failure fails neither the job nor the run (`continue-on-error`).  Each cell first records the image its runner booted (`ImageOS`, `ImageVersion`), which matrix-issue names.  Eight Linux and Windows cells run at once (`max-parallel`), so that runners are left for the macOS cells: the account runs twenty jobs at once, and GitHub has no job priority.  On a release pull request the twelve shards take those runners first, and a macOS cell waits about 20 minutes for the first shards to end.  Five macOS cells run at once, three on the nightly run, and the others wait inside the workflow: the account runs five macOS jobs at once, on the nightly run the watch job may hold two of them, and a cell that waited too long in GitHub's own queue was dropped without running, which failed matrix-gate |
| **watch** | `ubuntu-latest`, `windows-latest`, `macos-latest` and `ubuntu-26.04` x Python 3.12, in the test job's parts, on the nightly run alone | The test job's steps on the watched images, two cells at a time, which leaves the other runners to the cells that gate: the floating `-latest` labels, which GitHub moves to a new OS release on a date of its own, and the newest release image no cell of the test matrix runs (a preview image joins when GitHub lists it as a release image).  Advisory: a failed cell fails neither the run nor matrix-gate (`continue-on-error`), and on a scheduled night matrix-issue files it.  No job that runs on a push or a pull request takes one of these labels; moving a pinned image is a reviewed change, made once the watched cell of its successor has run green |
| **matrix-gate** | Ubuntu, once `plan` and the matrix are done, whatever their outcome | `scripts/matrix_gate.py`: passes when the plan succeeded and the matrix either ran with every blocking cell passing in the run's job listing, which holds every cell the matrix runs and every part of each image and Python version, or was skipped because the change keeps `[project].version`, and fails otherwise, so a pull request that raises the version merges only with the matrix green.  On the push of a release merge whose matrix stood down it finds the pull request's run that tested the same files, judges that run's cells the same way and prints which run it relied on, and fails when it finds none.  It reads a nightly run's listing through the calling job's name, and names the watched cells that failed in its `watched` output, which its verdict does not read.  A listing it cannot read whole, after the tries of `scripts/run_jobs.py`, fails it |
| **matrix-issue** | Ubuntu, on a push or scheduled nightly run whose matrix failed, or where matrix-gate read a failed cell or a failed watched cell from the run's job listing whatever the matrix's result | Files an issue titled `<workflow>: full test matrix failing on <branch>` (`CI` on a push run, `Nightly matrix` on the nightly run), labelled `ci` (a CI defect, so not `bug`), that names the failed cells and the failed watched cells matrix-gate read, each with the image its runner booted, and the run, or comments on that issue when it is already open (`actions/github-script`, as `nightly-stress.yml` files its own).  A cell GitHub dropped unrun is cancelled, not failed, and leaves the matrix's result `abandoned`, so an attempt whose only failures are dropped cells and matrix-gate files nothing: [`matrix-rerun.yml`](.github/workflows/matrix-rerun.yml) re-runs it (below) |
| **coverage-shard** | Python 3.12 x Ubuntu, in four shards, on the push event a merged pull request produces on `main` | The full suite once, `pytest --cov=vera --matrix=full --shard=K/4` with the `sysmon` core; each shard keeps its coverage data as an artifact |
| **coverage** | Python 3.12 x Ubuntu, after the four coverage shards | Combines the shards' data, holds the total to 94% (`coverage report --fail-under=94`) and uploads it to Codecov; no pull request waits on it |
| **typecheck** | Python 3.12 x Ubuntu | `mypy vera/` clean in strict mode |
| **lint** | Python 3.12 x Ubuntu | The gate scripts over the whole tree, among them the `[E600]`/`[E601]`/`[E602]` compile sweep and the CHANGELOG gate against the pull request's base branch; the examples' `check`, `verify` and runs, the conformance programs and the documents' Vera blocks are the suite's, and lint does not repeat them; ruff, with its security rules over `vera/`; the pre-commit-hooks hygiene hooks over every file (`pre-commit run --all-files`; `check-added-large-files` stays at the commit, since it inspects what a commit adds); and `uv lock --check`.  `check_doc_counts.py` checks the generated status on the change that raises `[project].version`.  The steps are listed in the job itself, in [`ci.yml`](.github/workflows/ci.yml) |
| **security** | Ubuntu | [Gitleaks](https://github.com/gitleaks/gitleaks-action) secret scanning on full history |
| **dependency-audit** | Python 3.12 x Ubuntu | `pip-audit --skip-editable`: checks every installed package against PyPI's vulnerability data, pip-audit's default service (skipping the local editable `vera` package) |
| **wheel-preflight** | Python 3.12 x Ubuntu | `python scripts/check_wheel_availability.py`: every runtime dependency has prebuilt wheels for every (platform, Python version) pair README §Supported platforms lists, so a dependency release cannot break an install on a supported platform |
| **package-distribution** | Python 3.12 x Ubuntu | `python -m build`, `twine check dist/*`, and `python scripts/check_distribution.py dist` on the archives that will ship under the `veralang` name, then a wheel smoke test: install `dist/*.whl` into a fresh venv outside the checkout and run `vera version`, `vera check` and `vera run` over `hello_world.vera`. A pull request's run validates the archives and publishes nothing |
| **sbom** | Python 3.12 x Ubuntu | `cyclonedx-py environment`: generates a [CycloneDX](https://cyclonedx.org) JSON SBOM of the full installed dependency tree and uploads it as an artifact kept 90 days |
| **eager-gc** | Python 3.12 x Ubuntu | The conformance programs' runs and the examples' (`pytest tests/test_conformance.py tests/test_check_examples_run.py::TestRealExamples -k run -n auto`) again under `VERA_EAGER_GC=1`, which collects at every allocation so a GC-rooting bug fails deterministically rather than by timing (see [ENVIRONMENT.md](ENVIRONMENT.md)) |
| **browser-parity** | Python 3.12 + Node.js 22 x Ubuntu | `pytest tests/test_browser.py -v`: the JavaScript runtime matches the Python runtime; collects V8 coverage through `NODE_V8_COVERAGE` and uploads it to Codecov |

**A release runs the matrix once.**  The release pull request's run is the full matrix with every class-instrument cell.  When its merge commit C holds the files that run tested, CI's push run on C does not run the matrix again.  `scripts/matrix_gate.py` holds a run to all of this before it stands for C's matrix: it is a run of `ci.yml` whose head is this repository's and no fork's; it is a `pull_request` run that concluded `success`, and its job listing holds every cell of the matrix, judged as the gate judges its own run's; its head commit H has C's git tree; C's first parent, the `main` the merge went into, is an ancestor of H; the pull request at H goes into `main`; the run was created before C was committed; and each blocking cell finished no more than 24 hours (`PROOF_HOURS`) before the push run's attempt started.  The tree, the ancestry, the base and the creation time make the tested files C's: a cell checks out GitHub's merge of H into the base as it stood when the run was created, a `main` that did not yet hold C and so is inside H, and the merge has H's tree.  The age bounds what the files do not decide: a cell installs the newest release of each runtime dependency.  H is C's second parent, or, for a squash, the head of one of the last hundred successful pull-request runs.  `plan` asks the question to decide whether the matrix runs, and `matrix-gate` asks it again before it passes.  Where nothing proves C, or GitHub's API does not answer `plan`, the matrix runs on the push.  Where the API answers `plan` and then not `matrix-gate`, the gate fails, and re-running it asks again.  `matrix-rerun.yml` leaves such a run alone, since no cell ran in it, and `matrix-issue` files nothing.  `tests/test_release_matrix_once.py` holds the question to every combination of its inputs, and the workflow to a table of what each event runs and what its gate demands.  It also holds a cell to be the same cell on every event: nothing in the `test` and `test-macos` jobs reads the event but their `if:` and the macOS cells' `max-parallel`, and the step that runs the tests is pinned whole.

**Cells GitHub dropped.**  GitHub sometimes drops a job before any runner takes it: the job is cancelled with no step run, and its check run carries the annotation "The job was not acquired by Runner of type hosted even after multiple attempts".  A dropped cell of the full matrix fails matrix-gate, since the cell never ran (#1958: the nightly runs of 7 and 8 December 2026, every test that ran green).  [`matrix-rerun.yml`](.github/workflows/matrix-rerun.yml) runs when a run of CI or of Nightly matrix on `main` completes in failure, and `scripts/matrix_rerun.py` re-runs the run's failed jobs, as a new attempt of the same run, when every job that did not succeed or skip was dropped unrun or is matrix-gate failing, and at least one was dropped.  It re-runs Nightly matrix's scheduled run and CI's run for a push to `main` (the one `release.yml` waits for), never a pull request's or a dispatched night's, and one run at most twice: a third attempt ends as it ends.  A run where any job that ran has failed, a watched cell included, is left alone.  A night a re-run turns green files nothing, and a night still red after the last files as before: a cell that ran and failed files, and a dropped cell, cancelled rather than failed, does not.  A push run a re-run turns green completes again, and starts `release.yml`, which still stops at the `pypi` environment's approval.  The workflow holds `actions: write` to re-run jobs, `checks: read` for the annotations and `contents: read` for its checkout, and reads everything of the run as data, never as a command.  Both it and matrix-gate read the run through `scripts/run_jobs.py`: a listing is read 20 jobs at a time, and a read that fails for a reason that passes (a 5xx answer, no answer, a body that is not the JSON asked for, a listing that is not whole) is made again, up to eight times, 20 seconds apart.  The request for the re-run is made once, and where its answer is lost the script reads the run's latest attempt to see whether it took (#2148).  `tests/test_matrix_rerun.py` holds the decision to the three dropped attempts of #1958, kept as fetched, and to a matrix over each job's conclusion, steps, annotation and role and the attempt.  `tests/test_run_jobs.py` drives every call that script and the gate make over every way it fails and how many times, and reads every other script and workflow for a listing of a run's jobs, by the endpoint's path, by Octokit's names for it or by `gh run view`: there is none.

[`mutation-diff.yml`](.github/workflows/mutation-diff.yml)'s one job, `mutation (diff)`, runs beside these on a pull request that changes a `vera/**/*.py` file, `uv.lock`, either mutation lane's workflow, script or self-tests, `scripts/mutation_report.py` or `tests/mutation_oracle.py` ([Mutation Testing](#mutation-testing)).  It is not a required check, and it is green whatever survivors it lists.  [`nightly-generator.yml`](.github/workflows/nightly-generator.yml)'s one job runs the program generator's four differentials over the night's seeds, scheduled at 14:17 UTC, over a short night on a pull request that changes the generator, its instrument or the workflow, and on demand ([Program Generator](#program-generator)); it has `contents: read` and the `issues: write` its tracking-issue step needs on a failed scheduled night, and it is not a required check.  The pull request's shards run the generator's twelve pinned seeds as ordinary tests.  [`mutation-nightly.yml`](.github/workflows/mutation-nightly.yml) runs nightly at 21:00 UTC and on demand, never on a pull request: a `setup` job, seven `sweep` jobs, a `stitch` job, and an `issue` job, the only one with write access (`issues: write`), when a scheduled night stops short.

The coverage job enforces the threshold of **94%**. Coverage is **97% Python, 87% JavaScript**, as in the overview table above. The two are reported as two figures and never blended into one: they come from different collectors over different line populations (`pytest --cov` over the Python compiler, V8 over `vera/browser/`), so a combined percentage would need a line-weighted total that neither report produces. JavaScript coverage for `vera/browser/runtime.mjs` is collected separately using V8's built-in coverage and uploaded to Codecov with the `javascript` flag, independently of the Python `pytest --cov` report.

Each job uses scoped permissions (`contents: read`; the security job additionally has `security-events: write`, matrix-gate `actions: read` to list the run's jobs, and matrix-issue `issues: write` alone; `matrix-rerun.yml`'s one job `actions: write`, `checks: read` and `contents: read`; `nightly-matrix.yml`'s one job grants the `ci.yml` it calls these between them, and passes it the Codecov token alone) and all checkout steps set `persist-credentials: false` to prevent the `GITHUB_TOKEN` from being baked into `.git/config`. Action refs are pinned to major-version tags (`actions/checkout@v7`), with two exceptions pinned to full commit SHAs: `pypa/gh-action-pypi-publish` (the Trusted Publishing step, which holds the `pypi` environment's credentials) and `codecov/codecov-action` (a third-party uploader that runs with the repository checkout). Each SHA carries the tag it corresponds to in a trailing comment.

### How CI gets its tools

**The rule: the tools come from the lock, and the runtime dependencies come as a user's install resolves them.**  The tools are the `dev` extra and everything only it brings in: pytest and its plugins, ruff, mypy, coverage, pre-commit, pip-licenses, and the language server's `pygls` and `lsprotocol`.  The runtime dependencies are `[project].dependencies` and what they pull in: z3-solver, wasmtime and lark.  The reasons differ.  A tool's new release must not fail a pull request that did not ask for it, as ruff 0.17.7's new F402 report failed every open one on 10 December 2026.  A new solver or runtime release that breaks the suite is a fact about what users run, because every install route the documentation gives a user (`pip install veralang`, `pip install -e .`) resolves the ranges afresh and none reads `uv.lock`, so CI sees it at once.

Every job that runs the suite, the compiler or a gate installs in three lines: `pip install "uv==X.Y.Z"`; `uv sync --locked --extra dev` on the interpreter `actions/setup-python` installed, which builds the project's `.venv` from the lock; and `uv pip install --upgrade -e .`, which re-resolves the project's own dependencies to the newest the ranges allow and touches no package only the dev extra brings in.  A package both closures need would take the runtime resolution's version, the one a user's install has; today the runtime closure is the three packages alone, so none is shared.  The environment's scripts directory (`.venv/bin`, or `.venv\Scripts` on Windows) then goes on `PATH` for every later step, so the `python`, `pytest`, `ruff`, `mypy`, `pre-commit` and `vera` a step runs are that environment's.  `--locked` fails the install when `pyproject.toml` has moved past the lock, rather than resolving afresh.  The jobs that install this way are shard, test, watch, coverage, typecheck, lint, eager-gc and browser-parity in `ci.yml`, and the jobs of `nightly-stress.yml` and `nightly-generator.yml`.  The mutation lanes are left as they were: they install the lock whole (`uv sync --locked --extra mutation`), runtime dependencies included, and their own tests hold their install step to that (`tests/test_mutate_sweep.py`).  So a new release of a tool reaches CI only through a lock update: a pull request of its own, Dependabot's or a contributor's, that runs `uv lock --upgrade-package <tool>` (or edits the range in `pyproject.toml` and runs `uv lock`) and passes CI with the new version before anything else sees it.

uv itself is pinned, one version in every workflow, so the uv that checks the lock in `lint` is the uv that installs from it; raising it is a workflow change in its own pull request.  Tools that no extra names (`build`, `twine`, `pip-audit`, `cyclonedx-bom`, the `c8` that browser-parity's coverage report runs through `npx`) are pinned exactly in the step that installs them.  A step that exists to resolve afresh says so with a `# lock-exempt: <reason>` comment: `dependency-audit` and `sbom` install the runtime dependencies as a user's `pip install veralang` resolves them today, so a CVE in a release the lock has not taken still fails the audit; the wheel smoke tests in `package-distribution` and `release.yml` install the built wheel into a clean environment as a user does; `wheel-preflight` installs nothing and asks the index directly.  An exemption covers the project or a built wheel installed as a user installs it, never a tool named beside it: `pip-audit` and `cyclonedx-bom` stay pinned inside their exempted steps.  `scripts/check_locked_installs.py`, in the commit hook and in `lint`, holds every workflow to this.  It reads each `run:` value as the runner receives it, splits it into commands as a shell does, and accepts an installer's command only in a form it recognises as locked or exactly pinned, so a spelling it has not seen is refused rather than passed; `tests/test_check_locked_installs.py` holds a table of spellings by verdict, where the next spelling found becomes a row.

The build backend (`setuptools`, from `[build-system]`) is not in the lock: `uv sync` builds the editable project with the newest version the `requires` range allows, as `pip install -e` did.

## Open CI/Tooling Issues

Tracked improvements to the testing and CI infrastructure:

| Issue | Description |
|-------|-------------|
| [#1295](https://github.com/aallan/vera/issues/1295) | Decide whether the four abilities (`Eq`/`Hash`/`Ord`/`Show`) highlight distinctly from ordinary types in the editor grammars |
| [#1103](https://github.com/aallan/vera/issues/1103) | Migrate GitHub Pages off legacy branch-deploy to a self-owned Actions workflow |
| [#712](https://github.com/aallan/vera/issues/712) | Watch: Codecov → Harness migration (action / token / endpoint / badge). The JavaScript side is also unasserted: `codecov.yml` marks both JavaScript statuses `informational: true` with `target: auto` (a comparison against the base commit, not an absolute floor), and the `browser-parity` job uploads `lcov.info` without printing or asserting a percentage, so nothing holds `runtime.mjs` above a threshold the way `pytest --cov` holds the Python side |
| [#540](https://github.com/aallan/vera/issues/540) | Add lychee + markdownlint MD051 for cross-doc anchor validation |
| [#402](https://github.com/aallan/vera/issues/402) | Investigate parser fuzzing with Atheris for crash detection |
| [#386](https://github.com/aallan/vera/issues/386) | Add property-based testing for parser/formatter round-trip |

## Opportunities

Testing infrastructure that could be added in the future:

- **Property-based testing** -- the suite's generators are its own parametrised matrices, and it has no `hypothesis` dependency. Random programs would test parser robustness and formatter idempotency at scale.
- **Formatter round-trip invariant** -- verify `parse(format(parse(src))) == parse(src)` for all valid programs, not just the examples.
- **WASM inference.py coverage** -- `wasm/inference.py` at 80% has the most remaining gaps, mostly in deep type-dispatch branches for specific builtin function return types. These branches require very specific expression nesting patterns to reach.
- **Performance benchmarks** -- no benchmark infrastructure exists. Could track compilation time and Z3 verification time across releases.
