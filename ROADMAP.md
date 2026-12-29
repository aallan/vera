# Roadmap

Where the project is going.  See [HISTORY.md](HISTORY.md) for what's been built and [CHANGELOG.md](CHANGELOG.md) for per-release detail.

The goal is **a stable, working, usable language that does not fail silently under the agents using it**, and, on that foundation, the flagship demonstration that an agent can write verified tools in it.

## How this file works

The roadmap is a sequence of **stages**, each a concentrated sprint over a coherent class of issues, continuing the numbering from [HISTORY.md](HISTORY.md).  A stage is a campaign: pick a themed set, drive it to zero, release, move on.  When a stage's table empties, the stage moves to HISTORY.md with its releases and the next one starts.

Ordering derives from the design principles ([DESIGN.md](DESIGN.md)): verification truth first, then structural drift-proofing, then the capabilities the flagship needs, then the experience around them.  Priority lives in this file and nowhere else; issues carry kind and area labels, not priority labels.  Completed items are deleted from these tables and noted in HISTORY.md.  Stages beyond the next one or two are a forecast rather than a commitment. They reorder as circumstances change, and a new bug class outranks everything and becomes its own burndown.

## Where we are

[TESTING.md](TESTING.md#overview) counts the tests, the conformance programs and the examples.  [KNOWN_ISSUES.md](KNOWN_ISSUES.md) tracks the open bugs, plus the *limitations* the stages below retire.

v0.3.0 is the sound base (Stage 29), reached through v0.2.12 and v0.2.13, the rest of Stage 28, whose first four releases, v0.2.8 to v0.2.11, are in [HISTORY.md](HISTORY.md).  v0.3.1 is the contract-strength release ([#2062](https://github.com/aallan/vera/issues/2062)) and follows it in the same stage.  The feature release comes after that in Stage 30: the `Decision` effect ([#1467](https://github.com/aallan/vera/issues/1467)) and its blockers, [#351](https://github.com/aallan/vera/issues/351) and [#370](https://github.com/aallan/vera/issues/370).

## The bug queue

A bug class outranks stage work, so the open [`bug`-labelled issues](https://github.com/aallan/vera/issues?q=is%3Aissue%20state%3Aopen%20label%3Abug) are the queue the fix releases work from, soundness defects first, and [KNOWN_ISSUES.md](KNOWN_ISSUES.md) carries each one's full account.

Bugs in a mechanism cluster close in the stage that removes their mechanism and carry that release's [milestone](https://github.com/aallan/vera/milestones); a bug outside a cluster carries the milestone of the release that fixes it.

## Stage 28: Decomposition and the spec (v0.2.12 and v0.2.13)

*Readable parts, and a spec that states the language.*

The stage's two remaining releases fix the bugs outside a mechanism cluster, each under the milestone of the release that fixes it.  The two changes the stage is named for move out of it: the decomposition follows v0.3.0 ([#1343](https://github.com/aallan/vera/issues/1343)), since it is tidying and no bug waits on it, and the spec hands its implementation status to the documents that track it in Stage 29 ([#1991](https://github.com/aallan/vera/issues/1991)).

Exit criterion: no open bug carries the v0.2.12 or the v0.2.13 milestone.

The stage's two remaining releases:

| Release | What |
|---|---|
| [v0.2.12](https://github.com/aallan/vera/milestone/12) | The host and runtime bugs, and the numeric rules ([#1978](https://github.com/aallan/vera/issues/1978)), which change what some programs compute and so carry an upgrade note: integer `/` and `%` are Euclidean, `round` takes a tie away from zero, `compare` on a `Float64` is a total order with NaN last, `float_to_string` prints the shortest decimal that reads back as the same value, `clamp` requires `lo <= hi`, and `hash` agrees with `==`. |
| [v0.2.13](https://github.com/aallan/vera/milestone/15) | One rule for the checker's joins and expected types, where each site has its own ([#1952](https://github.com/aallan/vera/issues/1952)), and the gate that holds each diagnostic's `Fix` to its reproduction ([#1992](https://github.com/aallan/vera/issues/1992)); and these fixes: a check is asked with the facts that hold at its point ([#2083](https://github.com/aallan/vera/issues/2083)); two calls of a pure function on equal arguments are equal ([#2107](https://github.com/aallan/vera/issues/2107)); a refinement whose predicate calls a function is stated once, where it now recurses ([#2101](https://github.com/aallan/vera/issues/2101)); a store's guard binds the name that a predicate over an alias reads ([#1892](https://github.com/aallan/vera/issues/1892)); `old(State<T>)` is found under every kind of expression ([#2113](https://github.com/aallan/vera/issues/2113)); a compound `State<T>` cell has a rule for its value with no handler ([#2112](https://github.com/aallan/vera/issues/2112)); an operation reached from a handler's clause addresses the outer cell of its family ([#1233](https://github.com/aallan/vera/issues/1233)); `md_parse` reads back what `md_render` writes ([#2103](https://github.com/aallan/vera/issues/2103)), and a Markdown value no text denotes has a rule ([#2102](https://github.com/aallan/vera/issues/2102)); `vera run --fn` reads an argument by its parameter's type ([#2106](https://github.com/aallan/vera/issues/2106)) and a number by the language's grammar ([#2028](https://github.com/aallan/vera/issues/2028)); an import list names what the module declares ([#2050](https://github.com/aallan/vera/issues/2050)); a function that returns `Never` compiles ([#1909](https://github.com/aallan/vera/issues/1909)); a deeply nested expression gets a verdict ([#1912](https://github.com/aallan/vera/issues/1912)); and a large function body compiles in bounded memory ([#2046](https://github.com/aallan/vera/issues/2046)).  Stage 29 follows at v0.3.0. |

| Change | What |
|---|---|
| Fixes that clear | A gate applies each diagnostic's `Fix` to its reproduction, and the diagnostic must no longer fire ([#1992](https://github.com/aallan/vera/issues/1992)). |
| Bugs outside a cluster | Each fixed in one of the stage's releases, under that release's milestone. |

## Stage 29: The sound base (v0.3.0 and v0.3.1)

*Declared sound by measurement.*

The release that derives each fact once, plus the changes to what the language accepts that a minor version is for:

| Issue | What |
|---|---|
| [#1525](https://github.com/aallan/vera/issues/1525) | **Derive each fact once**: a resolved program representation shared by the checker, the verifier and code generation, so no two of them re-derive a fact and disagree; code generation's remaining readers of a written type are its last lines. |
| [#1951](https://github.com/aallan/vera/issues/1951) | A narrowing's position, row, outcome and diagnostic are derived from one table and checked against each other over a whole program, where each position has code of its own. |
| [#1961](https://github.com/aallan/vera/issues/1961) | After an `Int` operation whose overflow is a run-time check, every later reader of its result (the postcondition, a `let`, a call's argument) has it in range, and a printed counterexample is a run of the program. |
| [#294](https://github.com/aallan/vera/issues/294) | A row variable in a parameter's function type may be carried, but applying such a function value under a concrete row is refused at check, with a fix that names the concrete row to write. |
| [#1396](https://github.com/aallan/vera/issues/1396) | Spec question: whether a repeated contract clause (two identical `requires`) is refused, warned about or accepted; decide it and state it in the spec. |
| [#1993](https://github.com/aallan/vera/issues/1993) | No accepted program holds an obligation that is neither proved nor checked: each of the five disclosures (E504, E506, E539, E540, E543) gains its run-time check or becomes an error. |
| [#1991](https://github.com/aallan/vera/issues/1991) | The spec states the language: implementation status moves out of the spec to KNOWN_ISSUES.md and the limitation data file, in one documentation pull request. |
| [#1941](https://github.com/aallan/vera/issues/1941) | The mutation lanes run a hand-kept list of test files, and most of the tests that import the verifier or the solver are outside it; decide how a module's tests are selected, the sweep's declared oracle among the ways, with the cost of each way measured. |
| [#2118](https://github.com/aallan/vera/issues/2118) | Design question: what the verifier says of code it can show never runs, where it proves every obligation inside and reports nothing: the diagnostic, the premises that count, and how the obligations are counted. |
| [#2119](https://github.com/aallan/vera/issues/2119) | Design question: the budget of a query is wall-clock time, so one obligation is a proof on one machine and a run-time check on another; decide whether a count of the solver's own work replaces it, and its default. |

The release pull request re-measures the scorecard below and carries one section stating the supported fragment, the trusted components, the runtime enforcement and the refusals, beside the scorecard, and v0.3.0 ships free of known bugs: when no `bug` issue is open, those found on the way included, and every gating target below is met.  VeraBench re-runs on v0.3.0 with fresh generation, verify@1 beside pass@1 and adversarial inputs, and the landing page quotes that run.

Exit criterion: every gating target is met.

The targets that gate v0.3.0:

| Measure | Target |
|---|---|
| Open `soundness` bugs | 0 |
| Open bugs | 0 |
| Backend `_infer_*` functions | 0 |
| Same-named `Nat`/`Int` helpers in `vera/verifier.py` and `vera/wasm/` | 0 |
| Explicit `guarded=` claims by the verifier | 0 |
| Obligation kinds with one record both sides read | All of them |
| Modules that resolve a name or decide an owner | 1 |
| Pipeline entry points with an optional semantic table | 0 (3 at v0.2.4) |

The measures that carry on past v0.3.0, each still re-measured in every release pull request:

| Measure | Target |
|---|---|
| Hand-rolled `isinstance` dispatchers over `Expr` | None: the fold |
| Functions over 500 lines | 0 |
| Host built-ins hand-mirrored across hosts | 0: generated |
| Gate scripts that exist only to sync copies | 0, with the two alignment gates reclassified |
| Hand-mirrored facts | 0 |
| CI wall time per pull-request push | ≤ 20 minutes |
| Runner-minutes per pull-request push | ≤ 100 |
| Fix pull requests, median: CI runs; hours to merge | ≤ 2; ≤ 2 |
| Suite in the pull-request gate: tests; worker-seconds | ≤ 15,000; ≤ 3,000 |
| Subprocess share of suite time | ≤ 5% |
| Conformance entries with golden output | All of them |
| Program generator with differentials | Nightly |
| `vera test` executes proved functions | Yes, in CI |
| Statement / branch coverage | ≥ 96% / ≥ 92%, measured after merge |
| Spec words; issue links in the spec | Fewer than v0.2.0's; 0 |

[TESTING.md](TESTING.md#scorecard) holds the measured values: `scripts/render_status.py` writes each measure a command can take there, beside the audit's value at v0.2.0, in every release pull request.

### v0.3.1: contract strength

*A pass means the contract says enough.*

A program can verify against a contract that says too little.  The cheapest way to a pass is to weaken the contract.  This release adds a rule against that to SKILL.md and a test that finds a contract that is too weak.  `vera verify` gains a check that enforces the rule.  The rule, the test, and the threat model come from [Rattle](https://github.com/anthropics/rattle), Anthropic's verified language.  Rattle's skill says an agent must never get a pass by weakening a contract.  Its threat model says on one page what a verified build guarantees.  Vera can check the rule as well as state it because its Tier 1 contracts are decidable.

| Issue | What |
|---|---|
| [#2062](https://github.com/aallan/vera/issues/2062) | Ideas from Rattle: SKILL.md gains a rule against weakening a contract to get a pass and a break-the-body test; `THREAT_MODEL.md` says on one page what a pass guarantees and what it trusts; E500's fix text treats the contract as the specification; `vera verify --against REF` checks that a changed contract still accepts every input and keeps every guarantee of the old one. |

## Stage 30: The effect hardening sprint

*Production controls for the headline effects.*

Before the flagship builds on them, `Http` and `Inference` get the controls real agent workloads need: auth headers, status codes, timeouts and verbs on one side; cost gates, deterministic replays, mocking, and provider breadth on the other.  A second model tier joins the same surface: typed decisions carrying a confidence value ([#1467](https://github.com/aallan/vera/issues/1467)), which begin as a user-declared effect and are promoted to a built-in only once their calibration is measured.  The Http and Inference control rows are KNOWN_ISSUES limitations; the provider and example rows are supporting work on the same effect surface.

Exit criterion: the Http and Inference limitation rows are retired; an agent can call an authenticated API and mock the model call in tests.

| Issue | What |
|---|---|
| [#351](https://github.com/aallan/vera/issues/351) | Http: custom request headers (`Authorization` is the blocking case); status-code access, to tell a 404 from a 500; per-request timeout control; PUT / PATCH / DELETE. |
| [#370](https://github.com/aallan/vera/issues/370) | Inference: configurable `max_tokens` / `temperature`, for cost gates and deterministic replays; user-defined `handle[Inference]` handlers for mocking, caching and routing, and, on the same handler lowering, user-declared effects, which an effect row can name once a handler for one is lowered; host-import `Array<Float64>` returns (`alloc_result_ok_float_array`), the infrastructure `Inference.embed` needs; `Inference.embed`, vector embeddings; and an example of handler mocking for Inference. |
| [#1467](https://github.com/aallan/vera/issues/1467) | `Decision` effect: typed probabilistic decisions from System One models: `noul` / `choice` / `score` return a value already in the type system with a `Confidence` refinement, a fast tier beside `Inference` so a function's effect row states what it may spend.  Userland first (a declared effect with a handler over `Http.post`), then a calibration measurement as a hard gate, then promotion to a built-in host effect mirroring `Http` and `DB` with the `async` whitelist entry; a batch `Decision.ask` and handler support follow, the latter decided with #370. |
| [#1289](https://github.com/aallan/vera/issues/1289) | Provider registry: a model name reaches the toolchain as data rather than a compiler-source edit to `_PROVIDERS`; and Google Gemini and Flower Labs' Endeavor as providers. |

## Stage 31: The verified tool server

*The flagship: an MCP tool server whose tool schemas are compile-time guarantees.*

This stage is the thesis demo.  It builds on the `<HttpServer>` effect, the WASI Preview 2 target and its `wasi:http` serve backend, with the effects Stage 30 hardens.  The work is the `<McpServer>` effect itself, the safety rails a server on untrusted input needs, and the small stdlib surface real tools keep reaching for.

Exit criterion: a working MCP tool server written in Vera, serving contract-verified tools to a real agent, with the demo documented end to end.

| Issue | What |
|---|---|
| [#306](https://github.com/aallan/vera/issues/306) | **`<McpServer>` effect**: verified MCP tool server; contracts guarantee tool schemas at compile time.  The flagship use case. |
| [#239](https://github.com/aallan/vera/issues/239) | Resource limits (fuel, memory, timeout), which untrusted input needs. |
| [#235](https://github.com/aallan/vera/issues/235) | SHA-256 / HMAC for webhook signatures and API authentication patterns. |
| [#233](https://github.com/aallan/vera/issues/233) | Date and time handling beyond `IO.time`. |
| [#236](https://github.com/aallan/vera/issues/236) | CSV parsing and generation. |
| [#440](https://github.com/aallan/vera/issues/440) | `vera test` ADT input generation: tool payloads are ADTs, so testing verified tools needs constructor synthesis. |
| [#401](https://github.com/aallan/vera/issues/401) | Static MCP documentation endpoint for Vera itself. |
| [#529](https://github.com/aallan/vera/issues/529) | Use mcp-assert as the test harness for the Vera MCP server. |
| [#329](https://github.com/aallan/vera/issues/329) | Explore Plumbing integration, with Vera WASM modules as verified agent tool calls (the exploration item; this sprint is its trigger). |

## Stage 32: The agent experience sprint

*The loop the model lives in.*

Once the flagship stands, the work turns to the write–verify–fix loop agents use: the language server's remaining seams, the context tools that keep a project inside a token budget, the discoverability surface, and the evidence base. VeraBench's pass@k re-run lands here, measuring whether the rest of the stage moved the number.

Exit criterion: the LSP limitation rows are retired, and a fresh VeraBench run (pass@k, current models) is published.

| Issue | What |
|---|---|
| [#724](https://github.com/aallan/vera/issues/724) | LSP: buffer-aware module resolution (imports resolve from disk, not open buffers). |
| [#181](https://github.com/aallan/vera/issues/181) | Slot go-to-definition and mechanical slot-index rewriting beyond parameters (`let`/`match` bindings). |
| [#558](https://github.com/aallan/vera/issues/558) | `--explain-slots-at <line>:<col>`: query the slot table at any position, not only where a diagnostic already fires. |
| [#1292](https://github.com/aallan/vera/issues/1292) | LSP: `vera/addEffect` bounds handlers by resolved effect instance, so an alias-spelled `handle[State<MyAlias>]` prunes what `State<Int>` prunes. |
| [#1471](https://github.com/aallan/vera/issues/1471) | **E538** names the premise that contributes the contradiction (an unsat core over the author's premises), not the first `assume`. |
| [#1873](https://github.com/aallan/vera/issues/1873) | **E310** for a `match` arm that earlier constructor or literal arms already cover, not only for an arm after a catch-all. |
| [#1916](https://github.com/aallan/vera/issues/1916) | **E014 and E015** offer a rename or an import to write, each verified by running the real resolver over the edited program. |
| [#1876](https://github.com/aallan/vera/issues/1876) | **`vera run`** renders a result by its return type: an `Array`, a `Tuple`, an `Option` or a data type prints as its value, where it prints an address today. |
| [#523](https://github.com/aallan/vera/issues/523) | `vera context`: token-budgeted project export for agents. |
| [#698](https://github.com/aallan/vera/issues/698) | `vera shape`: function-archetype histograms per module. |
| [#224](https://github.com/aallan/vera/issues/224) | REPL; the shortest feedback path is `vera run` on a file. |
| [#440](https://github.com/aallan/vera/issues/440) | `vera test` advanced features: input shrinking, cross-function scenarios, coverage-guided generation. |
| [#143](https://github.com/aallan/vera/issues/143) | Expand to 50+ examples. |
| [#519](https://github.com/aallan/vera/issues/519) | SKILL.md documentation gap inventory. |
| [#424](https://github.com/aallan/vera/issues/424) | Register veralang.dev with llms.txt directories. |
| [#525](https://github.com/aallan/vera/issues/525) | Close the remaining Agent Score gaps on veralang.dev. |
| [VeraBench](https://github.com/aallan/vera-bench) | pass@k evaluation, more models, more tiers, as the sprint's measurement; tracked in the suite's own repository. |
| [#1139](https://github.com/aallan/vera/issues/1139) | Formatter internals: parse-time comment ownership and a single recursive renderer, making comment preservation and one-canonical-form structural properties rather than invariants spread across the emitters; retires the remaining relocation cases and the inline/multi-line dual paths. |

## Stage 33: The browser sprint

*Demos that move.*

The browser work ranks below correctness work and follows the flagship.  One suspend/resume mechanism (JSPI) unblocks the three biggest items: sleep-driven animation, async `fetch`, and (with the ANSI interpreter) terminal-style programs rendering unchanged.

Exit criterion: the browser limitation rows are retired and an animated demo runs on veralang.dev.

| Issue | What |
|---|---|
| [#603](https://github.com/aallan/vera/issues/603) | `IO.sleep` via JSPI (or Asyncify fallback) so animations do not freeze the tab, which unblocks the browser half of `IO.read_char`; a minimal ANSI-subset interpreter so terminal-style programs render unchanged; and exported string-marshalling helpers so JS can pass `String` arguments into Vera functions. |
| [#351](https://github.com/aallan/vera/issues/351) | Replace sync XHR with `fetch`; every fix option is an async-to-sync bridge, so it shares the JSPI machinery. |

## The horizon

Work beyond the staged sprints, grouped by arc; each item is pulled forward by its trigger, not before.

**Verification depth**: [#427](https://github.com/aallan/vera/issues/427) Tier 2 verification (Z3 with `assert`/lemma hints; its differential oracle, per-monomorphization results, exists, so nothing blocks it, but the stages outrank it), [#439](https://github.com/aallan/vera/issues/439) lifting effect-handler bodies out of Tier 3 (research-grade; approach 3 depends on #427), [#686](https://github.com/aallan/vera/issues/686) `data invariant(...)` clauses (refinement types are the working alternative), [#1561](https://github.com/aallan/vera/issues/1561) a generic's `decreases` measure that stays at Tier 3 where the monomorphic form is proved, [#1450](https://github.com/aallan/vera/issues/1450) a refinement over a refined base compiled instead of refused with **E618**, [#1994](https://github.com/aallan/vera/issues/1994) removal of the disclosed-fact tracking of spec §6.4.2, once [#1993](https://github.com/aallan/vera/issues/1993) has shipped.

**Single source**: [#1344](https://github.com/aallan/vera/issues/1344) the single-source registries umbrella, one typed source for built-ins, diagnostics and doc mirrors, [#1342](https://github.com/aallan/vera/issues/1342) a generated construct × phase × target support table, [#653](https://github.com/aallan/vera/issues/653) a spec audit against the §0.2 / §0.3 design principles, [#540](https://github.com/aallan/vera/issues/540) lychee and markdownlint MD051 cross-doc anchor validation.

**Nominal types**: [#1358](https://github.com/aallan/vera/issues/1358) `newtype`: nominal scalar types, checked at use (the issue carries the design, a validation plan and an estimate).

**Testing depth**: [#440](https://github.com/aallan/vera/issues/440) Hypothesis as `vera test` generation backend (trigger: sustained "cannot generate inputs" warnings).

**Concurrency and WASI**: [#406](https://github.com/aallan/vera/issues/406) WASI 0.3 native async (gated on wasmtime-py exposing component async), [#853](https://github.com/aallan/vera/issues/853) extend wasi-p2 beyond IO+Random (Http via `wasi:http` outgoing-handler, streaming filesystem, sockets), [#270](https://github.com/aallan/vera/issues/270) `handle[Async]` scheduling strategies, [#227](https://github.com/aallan/vera/issues/227) timeout/cancellation effects, [#228](https://github.com/aallan/vera/issues/228) WebSocket/SSE, [#770](https://github.com/aallan/vera/issues/770) non-blocking / timed stdin, [#844](https://github.com/aallan/vera/issues/844) advisory diagnostic for shape-unfusable `async` arguments.

**Modules and ecosystem**: [#127](https://github.com/aallan/vera/issues/127) module re-exports, [#130](https://github.com/aallan/vera/issues/130) package system and registry, [#163](https://github.com/aallan/vera/issues/163) standalone WASM runtime package, [#238](https://github.com/aallan/vera/issues/238) Component Model interop, [#56](https://github.com/aallan/vera/issues/56) incremental compilation, [#1750](https://github.com/aallan/vera/issues/1750) full effect-row unification, [#785](https://github.com/aallan/vera/issues/785) GitHits MCP (bookmark; trial at the next dependency-facing milestone).

**Standard library long tail**: [#367](https://github.com/aallan/vera/issues/367) Markdown extractors, [#368](https://github.com/aallan/vera/issues/368) HTML accessors, [#507](https://github.com/aallan/vera/issues/507) ability-dispatched array operations, [#1143](https://github.com/aallan/vera/issues/1143) `<DB>` effect phases 2–3: named columns (via Map), typed rows (via JSON), and further backends.

**Compiler internals**: [#672](https://github.com/aallan/vera/issues/672) canonical WAT formatter, [#1758](https://github.com/aallan/vera/issues/1758) a mark walk that visits each marked object once, [#1233](https://github.com/aallan/vera/issues/1233) outward cell addressing for same-family nested handlers, [#739](https://github.com/aallan/vera/issues/739) typed `Protocol` interfaces for the mixin mypy carve-outs, [#1343](https://github.com/aallan/vera/issues/1343) decompose the oversized functions and classes across the compiler: `vera/verifier.py` and `smt.py` around explicit obligation generators and translators, and code generation's largest functions and classes (`_compile_fn`, `execute`, `WasmContext`, `CodeGenerator`), sequenced after the [#1344](https://github.com/aallan/vera/issues/1344) umbrella, whose typed registries the generators consume.

## Ongoing threads

Not stage-gated; advanced alongside whatever stage is active.

- **VeraBench** ([vera-bench](https://github.com/aallan/vera-bench)): the suite is its own thread; the compiler-side pass@k re-run is staged as Stage 32's measurement.
- **CI, process, and tooling**: [#712](https://github.com/aallan/vera/issues/712) Codecov → Harness migration watch, [#1103](https://github.com/aallan/vera/issues/1103) migrate GitHub Pages off legacy branch-deploy to a self-owned Actions workflow, [#1295](https://github.com/aallan/vera/issues/1295) decide whether the four abilities (`Eq`/`Hash`/`Ord`/`Show`) highlight distinctly from ordinary types in the editor grammars, [#1289](https://github.com/aallan/vera/issues/1289) detect `_PROVIDERS` model IDs that a vendor has stopped documenting; every provider test pins the ID to a literal, which catches a registry edit but not rot at the vendor, so the signal needs a network-allowed probe.

## Not doing now

Deliberate trade-offs, recorded so they are not reopened by accident.

- **No typed IR for WAT emission.**  The cost outweighs the benefit while string-based emission is held safe by the walker-completeness gate and the planned canonical WAT formatter ([#672](https://github.com/aallan/vera/issues/672)).
- **No parser fuzzing** ([#402](https://github.com/aallan/vera/issues/402), bookmark).  Trigger: a parser crash from the wild, or spare CI budget.
- **No full Tier 2 verification** ([#427](https://github.com/aallan/vera/issues/427)).  Nothing blocks it, since per-monomorphization verification provides the differential oracle, but the staged sprints above outrank it; it stays on the horizon by priority, not dependency.

## Speculative

Deferred decisions: features without a driver, recorded so the design analysis is not redone if one appears.  An item moves into a stage when a real trigger appears.

| Item | Issue | Trigger condition |
|------|-------|-------------------|
| Allow `@Byte` arithmetic with verified underflow + overflow guards | [#564](https://github.com/aallan/vera/issues/564) | A real Vera program (or proposed feature) requires byte arithmetic at the user-code level, such as a binary-format parser the standard library does not cover; or VeraBench shows a measurable adoption tax from `byte_to_int` round-trips on byte-heavy benchmarks.  The type checker excludes `Byte` from `NUMERIC_TYPES`, so `@Byte - @Byte` etc. produce E140; the round-trip via `byte_to_int` / `int_to_byte` is the canonical idiom. |
| A verifier capability inside the language, and self-improvement loops written in Vera: a rewrite proved to preserve a fixed set of contracts and measured for improvement, with no `Improve` effect | [#1893](https://github.com/aallan/vera/issues/1893) | The sound base has shipped (Stage 29), with one judge of whether a value may stand at a type; `handle[Inference]` exists ([#370](https://github.com/aallan/vera/issues/370)); and a harness written in Vera needs to verify a generated Vera program without leaving the language.  Loops over the toolchain itself run outside the language and need none of it. |
