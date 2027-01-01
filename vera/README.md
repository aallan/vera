# Vera Reference Compiler

Architecture documentation for the Vera compiler (`vera/` package). It is for people who want to understand, modify or extend the reference implementation.

For other documentation:
- [Root README](../README.md): project overview, getting started, language examples
- [SKILL.md](../SKILL.md): language reference for LLM agents writing Vera code
- [spec/](../spec/): formal language specification, a file per chapter
- [CONTRIBUTING.md](../CONTRIBUTING.md): contributor workflow and conventions

## Pipeline Overview

The compiler is a seven-stage pipeline. Each stage consumes the output of the previous one, has a single public entry point, and is independently testable.

![The compiler pipeline and module map: parse, transform, resolve (every call bound to its declaration) and type check build one typed program, with every generic instance and obligation site derived once. vera verify proves each obligation (Tier 1) or defers it to a runtime check (Tier 3), then compiles the program and matches every Tier 3 claim to a check in the module, with a warm-verification sidecar for the LSP; vera compile emits WAT and WASM, with contract guards, for the wasmtime host, the browser bundle or a WASI 0.2 component.](../assets/diagrams/architecture.svg)

<details>
<summary>Text version</summary>

```text
Source (.vera)
  |
  v
1   Parse        grammar.lark + parser.py     -> Lark parse tree (LALR(1))
2   Transform    transform.py + ast.py        -> typed AST
3   Resolve      resolver.py + binding.py     -> transitive module closure,
  |              every call bound to its declaration (the checker reads it)
4   Type Check   checker/ + naming.py + environment.py -> list[Diagnostic]
  |              (register every signature, then check bodies; every node
  |              typed by its identity, every generic call's instantiation
  |              recorded)
4b  Typed program  typed.py + obligations/table.py -> the program linked
  |              once, every instance derived once and judged at the call
  |              that chooses it, every clone built once, every obligation
  |              site listed once
  |
  +--- vera verify ------------->  5  Verify   verifier.py + smt.py (Z3)
  |                                   each obligation proved (Tier 1) or
  |                                   deferred to a runtime check (Tier 3);
  |                                   then compiles in process and
  |                                   reconcile.py matches every Tier 3
  |                                   claim to an emitted check (E541 a
  |                                   claim with no check, W004 a check
  |                                   with no claim)
  |                                   -> ok / diagnostics / tier counts
  |                                   sidecar: obligations/ + lsp/, warm
  |                                   incremental re-verification (LSP)
  v    vera compile / vera run
6   Compile      codegen/ + wasm/             -> WAT + .wasm
  |              emit the typed program's clones, insert contract guards
  +------------------------------>  Browser bundle   (--target browser)
  +------------------------------>  WASI 0.2 component (--target wasi-p2)
  v
7   Execute      runtime/ + wasmtime          vera run / test / serve

Cross-cutting: cli.py (orchestrates every stage) / errors.py (Diagnostic,
E- and W-series diagnostic codes) / formatter.py (vera fmt) /
tester.py (vera test).
naming.py answers "what is this type expression called?" once: stages 5
and 6, tester.py and lsp/ render slot names and State/Exn cell families
through it, never their own.
Within a stage nothing exits early: the checker and the verifier
accumulate every diagnostic, so an agent gets them all in one pass.
```

</details>

Errors never cause early exit. Parse errors raise exceptions (the tree is incomplete), but the type checker and verifier **accumulate** all diagnostics and return them as a list. A model reading the output gets all its feedback in one pass.

Public entry points (from `parser.py` and `codegen/`):

```python
parse(source, file=None)        # → Lark Tree
parse_file(path)                # → Lark Tree (from disk)
parse_to_ast(source, file=None) # → Program AST
typecheck_file(path)            # → list[Diagnostic]
verify_file(path)               # → VerifyResult
compile(typed, source, file)    # → CompileResult (WAT + WASM bytes); typed = vera.typed.build(...)
execute(compile_result, ...)    # → run WASM via wasmtime
```

## Module Map

| Module | Stage | Purpose | Key API |
|--------|-------|---------|---------|
| `grammar.lark` | Parse | LALR(1) grammar definition | *(consumed by Lark)* |
| `parser.py` | Parse | Lark frontend, error diagnosis; the one reader of a source's bytes (E024) and of its characters (`source_text`: the leading mark dropped, line ends normalised, for a file and the language server's buffer alike) | `parse()`, `parse_file()`, `read_source()`, `decode_source()`, `source_text()` |
| `lexical.py` | Parse | Shared lexical scanning (comment spans, blanking) | `scan_comments()`, `blank_block_comments()` |
| `transform.py` | Transform | Lark tree → AST transformer; a pipe is built as the call it stands for, and a non-call right operand is refused (E040), as is a float literal whose nearest `Float64` is not finite (E041) | `transform()` |
| `ast.py` | Transform | Frozen dataclass AST nodes, each with its span and, where it writes a function's, type's or constructor's name, the name's own (`name_span`); source formatting | `Program`, `Node`, `Expr`, `format_expr` |
| `types.py` | Type check | Semantic type representation | `Type`, `is_subtype()` |
| `prelude.py` | Type check | Standard prelude: reads the library's Vera source, `library/*.vera` (shipped as package data, each file canonical), and injects the files a program takes: those of `EVERY_PROGRAM`, and any other that it or a module it imports uses. `_LibraryFile` holds what is read of a file, one of each file in a process (`clear_parsed_library()` empties them for a test): its heads, which every command reads, and its declarations with their bodies, parsed only for a program that takes the file. A file has the same lines whatever a program takes, those of all the files joined in `LIBRARY_FILES` order; builds the built-in registry's record of each library function from its declaration, and the `IO` operations the library defines (`io_op` in `io.vera` is `IO.op`, spec §9.1.2) with their signatures, which `TypeEnv`'s `IO` effect reads; the library's reserved namespace, `Vera` plus an uppercase letter or digit for a type and `vera_` for a function, asked by `in_library_namespace()` alone (spec §8.4.1: the checker's E154 rails and `library_builtins()`, which leaves a `vera_` function out of the built-ins); which of their functions a module holds is the typed program's (`TypedProgram.library`) | `inject_prelude()`, `library_source()`, `library_builtins()`, `in_library_namespace()`, `library_operations()`, `library_operation_signatures()`, `prelude_adt_names()`, `library_function_names()` |
| `heads.py` | Type check | A library file's declarations without the functions' bodies and `where` blocks, read by the grammar's own parser, which is moved past each body to its closing brace; a head (`FnHead`) has no body to read. For the library's files alone, `prelude.py` being the one caller | `read_heads()` |
| `library/` | Type check | The standard library's Vera source, one file per group (`core`, `option`, `result`, `array`, `string`, `unicode`, `io`, `random`, `math`, `json`, `html`, `markdown`, `decimal`, `regex`, `request`, `response`, `serve`): the one place a prelude declaration is written, an `IO` or `Random` operation the module defines (`IO.read_file`, `Random.random_int`) included.  A library function may declare `where` helpers, which take the one path a program's helper takes: the resolver pass names each by its link name (`<function>$where$<name>`), the checker and the verifier read it with its function, and code generation's Pass 0 (`_hoist_where_helpers`) hoists the library's helpers as it hoists the entry program's and each module's (spec §9.1.2) | *(read by `prelude.py`)* |
| `naming.py` | Type check | The ONE slot / slot-reference-key / State-Exn-family renderer: the checker's rendering, as a total pure function over an `AliasEnv`, consumed by the checker, the monomorphizer, the verifier, the SMT layer, codegen, the tester, the LSP, and `vera check --explain-slots`.  Also the ONE refinement-binder derivation, from the type expression for codegen's runtime guard (`refinement_binder_parts`) and from the predicate's own reference for the verifier and SMT layers (`predicate_binder_key`), both rendering through `slot_name`; and each consumer is handed the env of the module that DECLARED what it is rendering.  Also the ONE name-resolution SPINE (`classify_named`): which branch a type name takes (type parameter, primitive, alias, declared ADT, built-in), asked by `resolve_type_expr` and by every codegen and WASM derivation that turns a name into a representation, so no consumer can hold a different branch order | `classify_named()`, `slot_name()`, `slot_ref_key()`, `family_name()`, `resolve_type_expr()`, `AliasEnv` |
| `slots.py` | Type check | Presentation over `naming.py`: slot resolution tables and their text/JSON rendering, plus the two scope walks the tables need (`forall` narrowing, `where`-helper nesting).  The walks here that are NOT naming say so in their docstrings: the alias-opaque syntactic spelling for WASM representation questions, the last-resort name for a State/Exn cell family that resolves to none, and the bare-call ownership predicate the checker, codegen, and mono discovery all resolve a `get`/`put` call site through | `slot_table()`, `format_slot_table()`, `fn_slot_scope()`, `fn_scopes()`, `type_expr_slot_name()`, `family_fallback_name()`, `bare_call_denotes_user_fn()` |
| `environment.py` | Type check | Type environment, scope stacks, ability registry; the built-in types, effects and abilities, and a `FunctionInfo` for each record of `builtins.py` | `TypeEnv`, `AbilityInfo` |
| `builtins.py` | All | The built-in registry: one record per built-in function (its signature, which `TypeEnv` registers; its `since`; its lowering, by an emitter of `WasmContext` in place or as a prelude body; its domain), every record but the library's written here and the library's built from its declarations on the first read (`prelude.library_builtins()`), and every host import a module can declare, by family, in declaration order, with its WAT signature and the flags its declaration sets.  The checker, `_translate_call`'s dispatch, the import declarations, `vera builtins --json`, `builtin_domains.py`, `monomorphize.py`'s return tables, the scorecard, the Python host's binding table (`codegen/api.py`), the browser runtime's roster, the WASI component's refusals (each row's worlds) and spec §9's signature tables read it; a built-in's trap rows are `trap_registry.TRAP_EMITTERS`' for its emitter | `BUILTINS`, `listed_builtins()`, `LIBRARY_SINCE`, `INTRINSICS`, `HOST_IMPORTS`, `HOST_FAMILIES`, `host_import()`, `wasi_refused()`, `import_line()`, `declaration_lines()`, `trap_rows()` |
| `checker/` | Type check | Three-pass type checker (mixin package): imported modules' declarations, local declarations, then bodies | `typecheck()` |
| `  core.py` | | TypeChecker class, orchestration, contracts, constraint validation | |
| `  resolution.py` | | AST TypeExpr → semantic Type, inference; the E136 / E338 refusal of a type or effect-row name nothing in scope declares, with forward references to later declarations kept legal and an instruction that names the cause; and the E340 refusal, at each entry of every row, of an entry code generation does not lower (`lowering.py` rule 6: a user-declared effect, `State` or `Exn` without a type argument, and in a function's own row a row variable) | |
| `  modules.py` | | Cross-module registration (C7b/C7c): each module registered ONCE per run, in its own namespace with its imports' data types, and its export tables read off that registration once; the per-module body check that makes a module's diagnostics independent of which file `vera check` was given; and the refusal of a bare function, data-type or constructor name two imports both supply (E155/E156/E157) | |
| `  registration.py` | | Pass 1 forward declarations, ability registration | |
| `  expressions.py` | | Expression synthesis (bidirectional), operators, statements | |
| `  sql.py` | | SQL literal-provenance resolution + placeholder counting | `resolve_literal_string()`, `count_placeholders()` |
| `  calls.py` | | Function/constructor/module/ability calls, and the join (`_join`, a substitution over the open type variables) that gives an array literal's elements, an `if`'s branches and a `match`'s arms one type, each position one leaves open filled by the others, bar a variable code generation compiles behaviour for and a built-in's that a parameter mentions and the arguments left unbound; a built-in's variable no parameter mentions is marked free at the call (`_mint_free_builtin_vars`); the E340 refusal of a user-declared effect's operation called under a row that does not name it (`lowering.py` rule 6); the one judgement of a built-in effect's operation, E340 for a `State` or `Exn` operation in a closure's body outside a handler written in it (rule 7) and E125 for one the row in force does not name | |
| `  control.py` | | If/match, patterns, effect handlers (the handler, cell and clause rules of `lowering.py` applied where a handler is written, E340), and the walk that refuses (E339) a handler-clause State operation code generation cannot lower, over pushed cell families, declaration-time scopes and clause inlining, asking `lowering.py`'s shadowing rule (a type-parameter cell may be any family it unifies with), each clause visited once per inlining context | |
| `resolver.py` | Resolve | Module path resolution, parse cache | `ModuleResolver` |
| `binding.py` | Resolve | The resolver pass: every declaration's `DeclId` (its owner, which is the entry file, the prelude, a module path or the built-in registry; its name; its kind, and for a `where` helper its parents), its link name (bare for the entry file and the prelude, whose names are reserved, `mod$<path>$<name>` for a module, `<parent>$where$<name>` for a helper, a constructor under its type's) and its WASM symbol in the declarations' own namespace (`$:` + link name, which no generated symbol or identifier can spell); each namespace's import lists, every listed name resolved once to the public declaration it names or the reason it names none, which every later reader of an import reads; the one binding of every call to the declaration it calls, and of every data type, alias and constructor name each namespace writes, which the checker and the language server's go to definition read; the link step, which names every declaration and occurrence by its link name, giving the program code generation compiles and the verifier verifies; and the spelling back of link names in what a run reports | `DeclId`, `Binding`, `ImportTable`, `import_tables()`, `bind_program()`, `link_program()`, `source_twins()` |
| `module_view.py` | Resolve / Type check / Compile | The ONE derivation of what a namespace sees through its imports: the module paths a namespace's imports reach (the walk the constructor fallback's reach reads too) and the resolved modules a namespace reaches with `direct` re-scoped to it, read by the checker's module registration and body checks and by code generation's per-module registrar and ADT membership, so a module's signatures and bodies are measured in the same namespace whichever file is the entry | `imported_paths()`, `reachable_paths()`, `modules_visible_to()` |
| `disclosure.py` | Verify | Per-module disclosed-function manifests: each module's own verification emits the set `disclosed_fn_names` derives, keyed by owner path and carrying the `DisclosureSite` the importer's E534 cites, so the demotion to E534 crosses an import; computed BOTTOM-UP over the import DAG so each module is verified once and nothing nests, and content-addressed on the module's own source + its closure's + the budget, which is what makes an edit to an imported module invalidate it | `ModuleDisclosureIndex`, `DisclosureSite` |
| `typed.py` | Check / Verify / Compile | The typed program: the check's one link of the program, its modules and its prelude; the instances it needs, derived once from the instantiations the checker recorded at each generic call, transitively through each instance's own calls (`derive_checked`), none when a cycle of generic calls grows a type at every turn, each of whose growing calls is refused (E139, `growing_calls`); the library functions the program reaches, and for a `handle` a host can serve (`Handler`, the one judgment of it, which `validate_handler` reads off `CompileResult.handler`) the two its host calls (`prelude.HOST_CALLED`), computed in the same walk, the one set code generation compiles, the obligation table lists rows for, and the verifier, reconciliation and `vera test` read through it (`TypedProgram.library`, `TypedProgram.prelude`); the judgments that depend on an instantiation, an ability constraint (E613), a `State` cell (E607), an `Exn` payload (E612), a handler's declared state (E533), an ability operation, `==` or `!=` on a value typed by a type parameter (E613) and a `Map` or `Set` keyed by a type no collection is keyed by, or a `Map` value none stores (E135), made at the call that chooses the type arguments with the chain of instances named (`judge`); and each instance's clone, built once, renumbered and typed by its substitution, with every generic call mapped to the instance it calls (`build`, `TypedProgram`).  `verify` and `compile` take it as their one input, and read every type off it by node identity (`semantic_type`, `target_type`), a constructor's fields at a value's type included (`field_types_at`, `field_is_generic`, `constructors_of`) | `TypedProgram`, `Handler`, `build()`, `derive_checked()`, `growing_calls()`, `judge()` |
| `monomorphize.py` | Resolve | The clone builder: AST substitution of a type argument through a generic declaration, the type-name parse and render it spells, the clone mangler, injective over the type-argument names it is handed (a function type's name, `typed.type_arg_name`, spells its parameters and its result and not its effect row, so two instantiations that differ only in the row share one clone, except of a generic that names a `State<T>` or `Exn<T>` of its variable, whose clones are named by `structural_type_key`, as the cell is); each clone's De Bruijn recount renders its binder names under the **origin module's** `AliasEnv`, the one its consumers rebuild the clone's scope with | `Monomorphizer`, `substitute_type_vars()`, `resolve_type_alias()`, `canonicalize_type_aliases()` |
| `regularity.py` | Type check / Verify | The ONE regular-recursion derivation, read PER TYPE ARGUMENT of a recursive occurrence: each must be a bare parameter of the enclosing declaration, passed along unchanged, or closed with respect to those parameters; an argument that wraps one inside another type constructor grows at every level and is refused; an occurrence of the declaration's own name must also keep its parameters in their original positions.  Asked by TWO consumers that must not disagree: the checker refuses the declaration (`E129`), and the SMT layer declines to MODEL it, because `verify()` is a public entry point whose check-clean precondition a library caller can violate and the datatype-group closure has no fixed point when it is.  A second copy would be free to drift into one consumer refusing what the other models.  Groups are the strongly connected components of one field-reference graph, so `RegularityIndex` answers for a whole module from a single pass; `recursive_group()` is the straightforward reachability walk it is differentially tested against | `RegularityIndex`, `is_regular()`, `irregular_occurrence()`, `recursive_group()` |
| `smt.py` | Verify | Z3 translation layer; reads each callee's contract in the naming env of the module that declared it (`_callee_namespace`) and as the reading of one call (`_callee_contract_scope`, which `old` and `new` are keyed by), the callee itself found by its link name; a construction's sort is the sort of the checker's type of it, which the verifier hands it (`_constructed_sort`), and `Nat` and `Int` key one sort; an expression it has no term for is a stand-in of its checked type's sort carrying the type's facts, one term per node and what the node reads (`_reads_digest`), and a refutation resting on one is undecided (`_stand_in`, `_check_refutation`); a callee's contract is read at several points with one stand-in, and the facts are stated at each point that no earlier statement covers; a pure built-in's call on known values is a constant stated equal to what `evaluate.py` returns for them (`_known_call`), and on any others is the built-in's one result for them (`_builtin_result`) | `SmtContext`, `SlotEnv`, `CalleeScope` |
| `waiting.py` | Verify / Test | Says what the solver is working on while it works: `WatchedSolver` is the one class every solver is made from, and its `check` the one place a question is handed to Z3; the verifier and the tester state what each question is about (`Asked`: function, kind, the file, line and column of the obligation's record, budget), and an obligation whose questions have taken longer than `NOTICE_AFTER_S` is told once to the listener `watching` installed. It writes nothing itself: `cli.py` listens and writes the line to stderr, and the language server does not listen, so no thread starts there | `WatchedSolver`, `watching()`, `asking()`, `about()`, `Asked`, `Wait`, `NOTICE_AFTER_S` |
| `crossing.py` | Verify / Test | Carries Z3 terms from one context into another (`Crossing`), for `smt.solver_in_fresh_context`, where every counterexample a user sees is found: each term is built again through Z3's own constructors, so the new context holds the query's sorts, declarations and terms and nothing of the process's history; a term it cannot build exactly is refused (`CannotCarry`), never dropped | `Crossing`, `CarriedModel`, `CannotCarry` |
| `evaluate.py` | Verify / Run | The value of a pure built-in's call on known arguments, by running the compiled built-in: which built-ins qualify (`signature`, read from the registry), one compiled wrapper for each, the limits of one call, and a bounded cache of answers; no value where the call traps or passes a limit; and the value a text writes, by running the type's `parse_` built-in, which `execute(raw_args=...)` reads the command line's arguments with | `value()`, `signature()`, `read()` |
| `literals.py` | Verify / Test | The ONE writing of a value a diagnostic quotes: a solver model value (by its sort) or a `vera test` trial argument becomes the literal node of its Vera type, which the canonical formatter writes (`Float64` the shortest decimal that reads back as the value, NaN and the infinities `nan()`, `infinity()`, `0.0 - infinity()`; an array past eight elements its first eight and how many more); and the ONE builder of a solver string from a Vera or generated string, which reads none of its characters as an escape (`z3.StringVal` is called there alone) | `z3_text()`, `value_text()`, `z3_string()`, `string_term()`, `NO_LITERAL` |
| `verifier.py` | Verify | Contract verification of the linked program (`ContractVerifier.link`), which discharges the obligation table's rows: one traversal in two passes, `_discharge_operation_rows` and `_discharge_binding_rows` (two because they bind an untranslated `let` differently), discharges a node only where the table lists a row there (`_rows_taking`, `_binder_rows`; a refined parameter's entry rows at the parameter step), every row in the context the traversal reaches it in, with no fallback, each record keyed to its rows where it is made (`_FnFrame`), one record per written site naming every row it discharges (`_settle_rows`: a site's copies share it, with the worst status and the deciding copy named), and whether a site has a runtime check read off its row's guard, a row no check can guard disclosed with the row's reason (`E504`, `E506`, `E543`); every callee is the declaration its call is bound to, looked up by its link name in one registry; an imported callee's contract and an imported generic's clone are rendered and quoted in the module that **declared** them; what a run reports quotes the program as written (`vera.binding.source_twins`); every type it reads is the typed program's, a written type's by `_written_type` and a node's by `_resolved_type_of`, a clone's under its instance's substitution, and a parameter's solver constant is named by the slot reference the source binds it to (`_parameter_slots`, #1525, #1767) | `verify()` |
| `narrowing.py` | Verify | The ONE derivation of whether a value narrows into a `@Nat` slot, read by BOTH the verifier's `guarded` claim and codegen's guard emission so the two cannot drift, each over the checker's types: `nat_narrowing()` is the rule both compose, the verifier over its semantic table and code generation over the typed program's type of each node.  `narrows_into_nat()` asks whether a value is statically non-negative (`is_static_nat_typed()`: a `@Nat` slot, a non-negative literal, arithmetic and joins over such values, a call the oracle types `@Nat`) and whether it holds a subtraction no `@Nat`-subtraction check covers (`has_underflow_leaf()`); `is_guarded_nat_subtraction()` is the one test of a `@Nat` subtraction both sides read.  For a destructured or pattern-bound component, `component_sources()` / `subcomponent_sources()` / `component_narrows()` read the constructor argument where the source builds the component and the declaration only where it is opaque, down a nested pattern's path, and `declared_component_is_nat()` reads whether that declaration types the component `Nat`; the verifier's component obligations and code generation's binder and destructure guards read the same walk.  For a composite coercion, `differing_tree()` names every component where a target holds a `Nat` and the value's type an `Int`, `without_paths()` drops the ones a function boundary's guard checks, and `component_coercion()` asks a binder's sources the composite question `component_narrows()` asks the scalar one, over `declared_component_type()` | `nat_narrowing()`, `is_static_nat_typed()`, `has_underflow_leaf()`, `narrows_into_nat()`, `is_guarded_nat_subtraction()`, `component_sources()`, `subcomponent_sources()`, `component_narrows()`, `declared_component_is_nat()`, `differing_tree()`, `without_paths()`, `component_coercion()`, `declared_component_type()` |
| `callgraph.py` | Check / Verify | The ONE answer to "which functions are recursive?": the call graph of a program's declarations, `where` helpers at every depth included, with bare calls resolved lexically as the checker resolves them, a call by the program's own module path (`ma::f(...)` in `module ma;`) as an edge to the top-level function it names, and calls in contracts and refinement predicates marked as specification edges, and its strongly connected components.  It reads what the checker's check phase reads: a refused declaration adds no function and no call, and a body the check phase skips adds no call.  The checker reads it for the termination rule (`E137`) and the contract-cycle rule (`E138`); the verifier reads it for the calls a `decreases` measure is checked across, by site, so the two agree on what is recursive.  `iter_calls()` is the one enumeration of where a call can be written, a generic walk over every field: the graph draws its edges from it, and the verifier holds its measure walk to `computation_calls()`, for a generic's monomorphized clone as for a declaration the graph holds | `CallGraph`, `CallSite`, `iter_calls()`, `computation_calls()`, `declares_diverge()` |
| `binders.py` | Verify / Compile | The ONE enumeration of the positions the grammar binds a slot in: a function's parameters and its return, a closure's, a `let`, a destructuring `let`, a match arm's pattern and its sub-patterns, a handler clause's payload binder and its state writes, a constructor's fields, an effect operation's formals, a quantifier's variable. It is keyed by AST node class, with each position's guard key beside it.  Whether a guard is emitted at a node is its row's in the obligation table; `GUARD_SITES` names the guard keys and what is lowered at each, and decides nothing.  `tests/test_binder_positions.py` holds the registry to `vera/ast.py`: every field carrying a `TypeExpr` or a `Pattern` is a registered position or an entry saying why it binds nothing, so a node class added later fails that test rather than going unvisited | `BINDER_FIELDS`, `GUARD_SITES`, `binder_positions()`, `site_of()` |
| `fold.py` | Type check / Compile | The ONE traversal of the AST and the ONE table dispatch over `Expr`: `children()` reads a node's dataclass fields in declaration order (a `handle` in evaluation order, its state, its body, its clauses, `ORDER`), entering no type, pattern, effect or nested declaration, so a node class added to `ast.py` is traversed by construction, and `walk()` and `fold()` are built on it with explicit stacks; `dispatch()` builds a table keyed by expression class that refuses construction unless it names every `Expr` class, so a new class fails the import of every module that builds a `fold.dispatch` table; `scoped()` yields each node with the slots in scope, the positions read from `binders.BINDER_FIELDS` and where each is visible from `EXTENTS`, held equal to them at import; and `contexts()` yields each node with the context a consumer's step gives it, asking the step for a child's context only after the previous child's subtree and refusing a step that leaves a child out.  Code generation's expression translation and its void and WAT-type predicates, the Vera-type walk, the checker's synthesis and its SQL provenance resolvers, and the SMT layer's translation dispatch through tables, the closure free-variable walk is the scope walk, code generation's compilability pre-scan, the handler walk, is the traversal, and the verifier's `decreases` walk and the two passes that discharge its rows are context walks.  Imports `ast` and `binders` only | `children()`, `walk()`, `fold()`, `dispatch()`, `scoped()`, `contexts()`, `Scope`, `EXTENTS`, `ORDER` |
| `carriers.py` | Verify / Compile | The ONE enumeration of the containers whose ELEMENTS can carry a refinement (an `Array`'s elements, a `Map`'s keys and its values, a `Set`'s elements), each with the built-in that projects the container to an array of them (`map_keys` / `map_values` / `set_to_array`; an `Array` is the identity).  That projection is the only thing the three lowerings differ by, so the element fact (a bounded quantifier over the sequence's indices), the boundary guard (one loop over `ptr`/`len`) and the narrowing question are each written once against it rather than per container.  It is also the one list of the positions one level below any type (`positions_below`: a `Tuple`'s components, a container's elements, a `Future`'s value, a constructor's fields), which the walk of refined positions and the walk of `Nat` positions both read, and of the built-in calls that build such a value in place (`CONSTRUCTING_CALLS`: `map_insert`, `set_add`, `async`) | `ElementCarrier`, `element_carriers()`, `is_carrier()`, `positions_below()`, `constructing_call()` |
| `trap_registry.py` | Compile / Run | The ONE statement of every runtime trap: the kinds a host can report (the code the `vera.trap` signal carries, the description, the Fix paragraph), every code-generation function that emits a check able to trap together with the verifier obligation kinds it is the runtime half of, the `EmittedCheck` record `CompileResult.emitted_checks` lists per module, the roster of every `unreachable` emitted without a signal and the causes the generic `unreachable` Fix paragraph is derived from, the natively trapping instructions (their opcodes, every way each traps, and how each host names it from the engine's trap code or reason and, where it can read one, the trapping instruction), every `throw` code generation emits, the signal's WAT, and the marker comment through which the per-module record is read back from the assembled module | `TRAP_KINDS`, `TRAP_EMITTERS`, `EmittedCheck`, `INTERNAL_TRAPS`, `UNREACHABLE_CAUSES`, `THROW_SITES`, `signal_instructions`, `native_trap_kind`, `native_trap_conditions`, `CHECK_MARKER_RE` |
| `tail_position.py` | Verify / Compile | The ONE tail-position analysis: which `FnCall` nodes of a body are in tail position, and each `ModuleCall` by the module's own path, a tail call wherever the bare call would be.  Codegen lowers to `return_call` the ones the obligation table lets leave by one (`ObligationTable.tail_calls`), and the verifier reads the same answer to obligate a `decreases` measure on a self-recursive tail call's arguments, where the compiled code evaluates it before the call | `compute_tail_call_sites()` |
| `builtin_domains.py` | Verify | What a call of a built-in owes. `contract_owed()` answers it for a call, an effect operation's included (a library-defined one's `requires`, or the domain on a host-implemented one's registry row, as `IO.exit`'s), and `call_contract()` for every built-in: a library function's own `requires`, read from its declaration, or the declared domain of a built-in whose compiled translation traps, a Vera `requires` over the built-in's parameters, written in its record in `builtins.py`, parsed once. The clause is checked at every call by the SMT layer's call-site precondition machinery with the call's actual arguments substituted (so a literal string's byte length is exact), and recorded when discharged, since the check is made at the call (`string_char_code`, `clamp`, `float_clamp`, and the size bounds of `string_repeat`, `string_pad_start`, `string_pad_end` and `array_range`); a failed domain check's run-time message names the built-in, its `requires` and the call | `call_contract()`, `builtin_domains()`, `domain_contract()`, `violation_message()` |
| `reconcile.py` | Verify / Compile | The join of the verifier's obligation records with the checks the compiled module holds (the audit's T2a), by the obligation table's rows: each record names the rows it discharges (`ProofObligation.rows`) and each check the row it is the check of (`EmittedCheck.row`), so a record claiming a runtime check (`tier3`, `timeout`) with a guardable row the module holds no check for is `recorded_unguarded` (E541), a check whose row no record names is `guarded_unrecorded` (W004), and a check naming no row outside a shared helper is `no_mapping`; a row answered by another's check (`Row.answered_by`: a `call_pre` by the callee's `requires`, a call argument by the callee's entry) is answered by that check.  The relation itself, every record with every check standing for it whatever its status (`Reconciliation.answers`), is what `vera test --distrust` reads a trap against.  Run by `vera verify` unless `--no-reconcile` (a program holding typed holes skips it with W005), and over the corpus by `scripts/check_reconciliation.py` | `reconcile()`, `join()`, `reconcile_verified()`, `Mismatch`, `reconcile_file()`, `mismatch_diagnostics()` |
| `wasm/` | Compile | WASM translation layer (package) | `WasmContext`, `WasmSlotEnv`, `StringPool` |
| ` ├ context.py` | | Composed WasmContext, expression dispatcher, block translation; the one emission path of a named check's trap (`_emit_trap`) and its entry in the per-module record | |
| ` ├ helpers.py` | | WasmSlotEnv, StateClauseEntry, StringPool, type mapping; also the ONE `0 .. len` element walk every boundary element guard emits, since the layers that plant them cannot share a predicate-check primitive but must not diverge on the stride or the bound | |
| ` ├ local_reuse.py` | | The finish of every function whose locals are allocated: its locals renumbered by where they are live, and the separate check, always on, that every read still finds its own value (#2046) | |
| ` ├ inference.py` | | The reads of the typed program: a node's checked type (`_type_of`), the width of the WAT value it is held in (`_expr_width`, `_width_of`, a written type's `_declared_width`), and the name its layout, conversion and equality are keyed by (`_type_name_of`, `_type_arg_name_of`, `_return_name_of`, rendered by `vera.types.value_type_name`), so code generation derives no type of its own; slot/type utilities, operator tables; the wasm arm of the resolution spine: `_declares_adt` (arity-aware: a spelling with a different argument count is not the declaration) and `_value_adt_key` (a value's data type by its layout key, whatever the namespace can name), the only two readers of the membership, plus every width and array-element-layout decider, all of them methods so each is asked in the namespace it is deciding for | |
| ` ├ operators.py` | | Binary/unary operators, if, quantifiers, assert/assume, old/new | |
| ` ├ calls.py` | | Core dispatcher for `_translate_call` / `_translate_qualified_call` (a built-in lowers through its registry record's emitter, `builtins.INTRINSICS`), and a generic call's callee, the clone the typed program built for it (`_resolve_generic_call`); the domain mixins below | |
| ` ├ calls_arrays.py` | | `array_length` / `append` / `range` / `concat` / `slice` / `map` / `filter` / `fold` / `mapi` / `reverse` / `find` / `any` / `all` / `flatten` / `sort_by` | |
| ` ├ calls_containers.py` | | Map and Set (calls of the functions `hamt.py` generates, by key, value and element representation), and the wrapper a host handle, a fused `Future`'s, is held in | |
| ` ├ hamt.py` | | `Map<K, V>` and `Set<T>` as persistent hash tries in the module's own heap: the WAT of each operation at each representation, emitted on demand, and the shared trie helpers (32-way bitmap branches, path-copying insert and remove, insertion-ordered enumeration, a `String` key's SipHash-1-3 under the key the module draws from its host once per instantiation through `random_bits`) | `helper_name()`, `helper()`, `closure()` |
| ` ├ calls_encoding.py` | | Base64 (over a `String` and over an `Array<Byte>`), UTF-8 between `String` and `Array<Byte>`, and URL encoding/decoding/parsing | |
| ` ├ calls_handlers.py` | | `compare` (each operand evaluated once into a local, #2004), Show/Hash ability dispatch, `handle[State<T>]` and `handle[Exn<E>]` | |
| ` ├ calls_markup.py` | | async/await (fused concurrent lowering for `async(Http.get/post)`, identity otherwise) | |
| ` ├ async_fusion.py` | | The async fusion predicates, the single source of truth the `WasmContext` async/await lowering reads: which `async` call fuses, and whether a value the checker typed is a fused future (`Future<Result<String, String>>`) | `fused_async_arg_target()`, `is_fused_future_type()` |
| ` ├ calls_math.py` | | `abs`, `min`, `max`, `floor`, `ceil`, `round`, `sqrt`, `pow`, Float64 predicates, numeric conversions, and the library's two bits conversions (`vera_float64_bits`, `vera_float64_from_bits`), over which `library/math.vera` defines the logarithms and the trigonometric functions | |
| ` ├ calls_parsing.py` | | `parse_nat` / `parse_int` (one inline scanner) and `parse_bool` to spec §9.6.15's grammars, stripping ASCII white space through `emit_is_ascii_whitespace`; `parse_float64` as a call of `float_parse.py`'s generated reader | |
| ` ├ float_parse.py` | | The `Float64` a decimal names (§9.6.15, #1869): the generated `$vera_parse_float64`, emitted once per module that parses one, which reads the grammar and returns the nearest `Float64`, rounded once, a tie to even, by an exact quotient and an exact digit-by-digit comparison with the midpoint above it; no instruction that can trap, and no allocation: its working memory is a region of the data segment reserved once per module | `helpers()`, `scratch()`, `ENTRY`, `ACCEPTS_PLUS` |
| ` ├ calls_strings.py` | | The string ops compiled inline (length, concat, slice, repeat, search, replace, split, join, lines, pad_start/end) + to-string conversions; the rest are the library's (`library/string.vera` and `library/unicode.vera`) | |
| ` ├ float_print.py` | | The text of a `Float64` (§9.6.11): the generated `$vera_float_to_string` and its exact bignum helpers, emitted once per module that renders one; the shortest decimal that reads back, by Burger and Dybvig's algorithm, with no instruction that can trap; its working memory and the text are written in a region of the data segment reserved once per module, and the text is copied into a block of its own length, the one allocation a rendering makes (#2016); and its Python twin for the command line's printer | `helpers()`, `scratch()`, `ENTRY`, `float_text()` |
| ` ├ bignum.py` | | Exact non-negative integers of 1280 bits as WAT routines (set, shift, multiply, add, subtract, compare, bit length), in place and trap-free: the arithmetic `float_print.py` prints by and `float_parse.py` reads by | `HELPERS`, `BITLEN` |
| ` ├ closures.py` | | Closures, anonymous functions, free variable analysis; `ClosureSignatures`, the one table that gives a module's closure signatures their WAT type names | |
| ` ├ coercion.py` | | The composite-coercion rule: an expression whose requirement (the type a descent handed it, else the type the checker checked it against) holds a `Nat` where its own type holds an `Int` is guarded at that component, by its differing tree (`narrowing.differing_tree`): a construction hands its children their components and a scalar one is guarded where it is stored, beside the store's in-place decision; a join hands the requirement to its value leaves; an opaque value is walked at run time by a `$coerce_<digest>` helper generated per tree on the `$eq_*` model (a `Map` or `Set` through the `map_keys` / `map_values` / `set_to_array` projections, rooted on the shadow stack); a binder declared narrower than what it binds walks the bound value.  Which positions it guards is the obligation table's: a row the in-place guard, a hand-down from an enclosing construction or a function boundary's tuple-component guard answers (`Row.handed`, `Row.answered_by`) is not walked, and a walked position with no row is a `CodegenInvariantError` | `CoercionMixin`, `_emit_component_coercion` |
| ` └ data.py` | | Constructors, match expressions (incl. nested patterns), arrays, indexing | |
| `obligations/` | Verify | Reified proof obligations + warm incremental session | `ProofObligation`, `VerificationSession` |
| `obligations/table.py` | Verify / Compile | The obligation table (Stage 27): one pass over the typed program, after `typed.build` and before `verify` and `compile`, lists every obligation site once as a row (its node, kind, path inside the value, function, target type, whether a runtime check can be emitted and why not, and the evaluation the check runs in: the body, a callee's entry, a return, the measure at entry or at a self tail call it transfers to, a refinement predicate inside one guard's lowering (`("predicate", row)`), a quantifier index type's refinement layers inside the quantifier's lowering (`("quantifier", node_id)`), a State clause's copy at the operation call it is inlined at, or a State clause no call inlines (`("clause",)`, whose rows are all unguarded)), with neither Z3 nor WASM.  Code generation emits a check for every row whose guard is `CHECK` and for no other node (`WasmContext._record_check` takes the row, `EmittedCheck.row` names it); a row answered by another's check (`call_pre` by the callee's `requires`, a call argument by the callee's entry, a walk's further positions by its first) emits none of its own.  The table also decides which tail calls leave by `return_call` (`ObligationTable.tail_calls`): those after which no check runs, none standing at the call and none after the function's body | `build()`, `ObligationTable`, `Row`, `Guard`, `CHECK`, `TRIVIAL`, `return_leaves()` |
| `  core.py` | | ProofObligation record: identity (content_key) + discharge outcome | |
| `  cache.py` | | Invalidation keys (structural/callee/context hashes), DischargeCache; `FnCacheEntry` also carries `result_disclosed`, the one datum a replay cannot recover from the cached diagnostics and obligations; `called_name` is the one rule for which calls name a program function, a call by the program's own path included | |
| `  session.py` | | Warm-Z3 daemon: per-function replay vs re-verify in declaration order; starts a `DisclosureFixpoint` per program and re-enters `_verify_source_fixpoint` for each pass it asks for | |
| `lsp/` | Serve | Language Server Protocol over stdio | `create_server()`, `vera lsp` |
| `  convert.py` | | Span/SourceLocation/LSP coordinate conversions (both compiler columns 1-based), UTF-16 transcoding, lines cut at the protocol's line ends, a buffer's leading byte-order mark counted on line 0 | |
| `  documents.py` | | URI-keyed document store, full-text sync | |
| `  features.py` | | Diagnostics (an imported module's on the import that brings it in) + tier hints, hover, goto on a function's, type's or constructor's name (read from the checker's `Binding`, so the server resolves no name itself), slot goto (keyed through `naming.slot_ref_key`, so parameterised and alias-spelled references resolve, and a `where` helper resolves in its own accumulated scope), hole completion | |
| `  extensions.py` | | vera/speculativeEdit proof-delta | |
| `  server.py` | | pygls wiring, single-session serialisation, coroutine edit handlers | |
| `  workflows.py` | | Skill-layer workflows: enforced edit sequences, applied only through the client | |
| `codegen/` | Compile | Codegen orchestrator (mixin package) | `compile()`, `execute()` |
| `  api.py` | | Public API, dataclasses, `compile()`/`execute()` orchestration, core IO host bindings, and the binding table that binds a module's imports through the binder of each row's family (`HOST_BINDERS`, `bind_host_imports`) | |
| `  memory.py` | | Compile-time ADT layout helpers (`ConstructorLayout`, alignment) | |
| `  core.py` | | CodeGenerator class, orchestration, ability op rewriting (Pass 1.6: `eq` to `==`, and each `compare` it reaches marked for `calls_handlers.py`, which lowers it with its operands evaluated once), skip propagation to callers, and each function's declaration record, which the module takes only for the functions that survive every drop | |
| `  modules.py` | | Cross-module registration + call detection (C7e), per-module alias + source scopes: `_module_alias_scope` swaps the alias maps *and* the `AliasEnv` every codegen rendering goes through as one pair, over the linked program, where every module declaration is already named by its link name | |
| `  registration.py` | | Pass 1 forward declarations, ADT layout | |
| `  monomorphize.py` | | Emits the typed program's clones in a fixed order and hoists each clone's `where` helpers (Pass 1.5) | |
| `  functions.py` | | Function body compilation, GC prologue/epilogue (Pass 2); the exception boundary an export declaring `Exn<T>` is called through, which names an escaping exception `uncaught_exception` (`_exn_boundary`) | |
| `  closures.py` | | Closure lifting, GC instrumentation | |
| `  contracts.py` | | Runtime pre/postconditions, old state snapshots, decreases termination guard (entry check-and-set, per-function chain state, ADT rank helpers, self-tail site checks); the refinement boundary guard derives its binder from `naming.refinement_binder_parts` and layers the erased-base skip and the nested-base E618 on top.  Also the ONE derivation of what that guard layer lowers: `_tuple_component_guard_sites` decomposes a boundary tuple for the emitter, the return-epilogue gate and the handler walk alike, and `_signature_refinement_predicates` enumerates every predicate a signature will be guarded by | |
| `  assembly.py` | | WAT module assembly: the host imports a module uses, declared from the registry's rows; the memory, declared when the assembled text holds a memory instruction (`holds_memory_instruction`), a data segment or a host row asking for it, at the pages its layout fills (`initial_pages`); `$alloc`, `$gc_collect` | |
| `  validation.py` | | The check of every artifact the compiler builds, where it is built: the core module validated after assembly (`validate_module`), the wasi-p2 component constructed (`build_component`); a failure is E699 and nothing is written | |
| `  compilability.py` | | Compilability checks, a row entry asking `lowering.py` rule 6 as the E699 backstop; the handler walk, which refuses a function whose handler names a `State` cell or `Exn` payload no lowering exists for (E607/E612) and declares nothing, walking each function's body, its contract predicates and every signature the guard layer will check, closures' included, cycle-guarded; and the declaration of a cell or tag, from the records each emitter keeps of the ones it uses, at the per-function and closure merges | |
| `  function_table.py` | | The layout of a module's one function table: the lifted closures first, then a component's host operations; every index, size and table declaration comes from it (#1739) | |
| `  wasi.py` | | WASI Preview 2 component/adapter emitter for `--target wasi-p2` / `--world server`; what each world refuses follows each registry row's WASI worlds | |
| `runtime/` | Execute | wasmtime host layer: traps + per-effect host-binding families; `__init__.py` holds `runtime_export`, `runtime_item` (an export the host reads, a missing one a `RuntimeInvariantError`) and `RuntimeInvariantError` | `register_*()`, `WasmTrapError` |
| `  traps.py` | | `WasmTrapError`, `_classify_trap` / `_classify_host_error`, source-backtrace resolution, the trapping instruction a wasmtime trap stopped at (`trapping_instruction`), and the engine's own statement of a trap: its structured code (`trap_code_name`) and the reason after `Caused by:` (`trap_reason`), never the backtrace's function names; the Fix paragraphs are read from `trap_registry.TRAP_KINDS` | |
| `  heap.py` | | WASM memory marshalling primitives, ADT/Option/Array codecs, `_ShadowGuard`, `call_export` (the one way the native host calls the module with a value it built or holds: it roots each argument that is in the heap until the call returns, as a compiled caller does), and the calls `vera serve` makes through it of the library's `vera_request` and `vera_response` | |
| `  text.py` | | `safe_utf8_decode`, the single lossy-decode site, and `whole_characters`, where the last whole character of a piece of output ends | |
| `  output.py` | | `write_output` and `LiveOutput`, the one place a program's output reaches a stream: its bytes, to the binary layer, and from a live mirror a whole character at a time | |
| `  <effect>.py` ×5 | | one `register_<effect>(linker, …)` per family: random, http, async_http (fused async: worker-thread submit + blocking await + kind-4 cancel/evict decref), inference, db | |
| `  wasi_host.py` | | Built-in `wasi-p2` runner via `add_wasip2` for `vera run --target wasi-p2`; releases its store before it returns or raises and waits for wasmtime to let go of the output callbacks (`_release_store`); reads a trap's kind from the innermost adapter frame's whole name and its message from after the adapter's stderr mark (`message_mark`) | |
| `  server.py` | | `vera serve` HTTP driver for `handle(Request -> Response)`: it reads the request off the wire and writes the response, and `library/serve.vera` states what each may hold | |
| `tester.py` | Test | Z3-guided input generation (parameter types resolved through `naming.py`; a TIER-3 target whose input constraints do not all translate is skipped naming the blocker rather than trialled, while a Tier-1-proved function is reported verified and never trialled, unless `--distrust` runs it, reading each failing trial's trap against the records the reconciliation's relation says its check stands for (`reconcile.py`) as refuted (E703), a Tier-3 guard, or unattributed, and reporting a proof not exercised where no check its run reaches stands for anything it proved, or the generator cannot serve it), WASM execution, tier classification | `test()` |
| `formatter.py` | Format | Canonical code formatter | `format_source()` |
| `errors.py` | All | Diagnostic class, error hierarchy, error code registry | `Diagnostic`, `VeraError`, `ERROR_CODES` |
| `abilities.py` | Type check / Verify | The one statement of which types each built-in ability holds for (`ABILITIES`) and which types a `Map` key and a `Set` element may be (`KEY_TYPES`), and the functions that judge a type by them: read by the checker where an operator, an ability operation or a type is written (E143, E242, E243, E244, E135), by `typed.judge` where a type is inferred or an instance chooses it (E613, E135), and by `scripts/render_lists.py` for the specification's and SKILL.md's lists.  Code generation reads neither: a type that reaches it without the operation is an internal error (E699) | `satisfies()`, `key_refused()`, `keyed_types()` |
| `lowering.py` | Type check / Compile | What code generation lowers, one rule per construct (check implies compile): the effect a handler handles, the `State` cell and `Exn` payload, a `State` clause's resume, a quantifier's predicate and bound, the abilities lowered, an effect row's entries and an operation's effect, a `State` or `Exn` operation in a closure's body, and the E339 shadowing judgement with its re-entry cap; and `compare`'s `Ordering` if-chain, the total order on `Float64` operands (#1978), which code generation (over two locals its operands are evaluated into once, #2004) and the verifier both build from it, so the two lower one function.  The checker refuses a construct a rule refuses where it is written (E340, E179, E128, E339); code generation asks the same function at its own site, where it has one, and a refusal there is an internal error (E699).  Imports `ast`, `fold`, `types` and `narrowing`'s effect roster only | `handler_lowerable()`, `state_cell_lowerable()`, `state_clause_refusal()`, `quantifier_predicate_refusals()`, `ability_lowerable()`, `shadowing_cell()`, `effect_row_entry_refusal()`, `effect_operation_lowerable()`, `closure_operation_lowerable()`, `compare_desugar()` |
| `patterns.py` | Type check / Verify | A `match` pattern read to its full depth, the one reading both phases share: `head()` is what a pattern tests at its own position; `missing_cases()` the values of the scrutinee's type no arm matches, by the usefulness computation over the pattern matrix, which the checker's E311 names; and `tests()` what a pattern requires of a value, position by position, which the verifier conjoins on the constructors' accessors as the arm's condition.  Imports `ast` only | `head()`, `tests()`, `missing_cases()`, `Constructors`, `Booleans`, `Open` |
| `skip.py` | All | Codegen-internal control-flow exceptions behind structured skip diagnostics | `CodegenSkip`, `CodegenInvariantError` |
| `introspect.py` | All | Payloads for `vera builtins` / `effects` / `errors --json` | `builtins_payload()`, `effects_payload()`, `errors_payload()` |
| `envflags.py` | All | One truthiness rule for the `VERA_*` diagnostic flags catalogued in ENVIRONMENT.md; a leaf module (imports nothing from `vera`) so any layer can read a flag without a cycle; `flags_off()` reads every flag as off in a block, for code whose answer must not depend on the environment | `flag_enabled()`, `flags_off()` |
| `_since.py` | All | `since` version attribution for effects, abilities and diagnostic codes (a built-in's is in its record in `builtins.py`); an unattributed effect or ability reports `null` | |
| `browser/` | Execute | Browser runtime for compiled WASM (package) | `emit_browser_bundle()` |
| ` ├ emit.py` | | Browser bundle emission (wasm + runtime + html) | `emit_browser_bundle()` |
| ` ├ runtime.mjs` | | Self-contained JS runtime: IO, State, Http, Inference, contracts; every import held to the registry's rows, a roster `scripts/render_lists.py` renders | |
| ` └ harness.mjs` | | Node.js test harness for parity testing | |
| `cli.py` | All | CLI commands | `main()` |
| `command_errors.py` | All | The diagnostics a command reports about its own run, one function per code: E800, a runtime trap, and E900 to E913, the command line's own refusals | `file_not_found()`, `runtime_trap()`, … |
| `registration.py` | Type check | Shared function registration, the checker's and the verifier's, each resolving a signature's types by the reader it passes (the verifier's reads the typed program), and the alias rule the checker resolves an alias through, whatever its declaration order | `register_fn()`, `NamespaceAliases` |

## Parsing

**Files:** `grammar.lark`, `parser.py`

**Reading:** every command, and the module resolver for each import (the language server's among them), reads a source through `read_source()` or `decode_source()`, which decode its bytes as UTF-8 and raise `SourceEncodingError` (E024) at the first byte that does not decode, located at the file's line and column.

The grammar is a Lark LALR(1) grammar derived from the formal EBNF in spec Chapter 10. It uses:

- **String literals** for keywords (`"fn"`, `"let"`, `"match"`, etc.)
- **`?rule` prefix** to inline single-child nodes (cleaner parse trees)
- **`UPPER_CASE`** for terminal rules (`INT_LIT`, `UPPER_IDENT`, etc.)
- **Precedence climbing** for operators, loosest to tightest: pipe, implies, or, and, eq, cmp, add, mul, unary, postfix

The parser is **lazily constructed and cached**: `_get_parser()` builds the Lark parser on first call and reuses it. Lark's `propagate_positions=True` attaches source locations to every tree node, which the transformer carries through to AST `Span` objects.

**Error diagnosis:** When Lark raises an `UnexpectedToken` or `UnexpectedCharacters`, `diagnose_lark_error()` (in `errors.py`, called from `parser.py`) pattern-matches on the expected token set to produce LLM-oriented diagnostics. For example, if the expected set includes `"requires"` but the parser got `"{"`, the diagnostic is "missing contract block" with a concrete fix showing the `requires()`/`ensures()`/`effects()` structure.

## AST

**Files:** `ast.py`, `transform.py`
### Node hierarchy

The AST is a shallow class hierarchy. Every node is a frozen dataclass carrying an optional source `Span`.

```text
Node
├── Expr                                    Expressions
│   ├── IntLit, FloatLit, StringLit         Literals
│   ├── BoolLit, UnitLit, ArrayLit, InterpolatedString
│   ├── SlotRef(@Type.n)                    Typed De Bruijn reference
│   ├── ResultRef(@Type.result)             Return value reference
│   ├── BinaryExpr, UnaryExpr              Operators
│   ├── FnCall, ConstructorCall            Calls
│   ├── QualifiedCall, ModuleCall          Qualified calls
│   ├── NullaryConstructor                 Enum-like constructors
│   ├── IfExpr, MatchExpr                  Control flow
│   ├── Block                              Block expression (stmts + expr)
│   ├── HandleExpr                         Effect handlers
│   ├── AnonFn                             Anonymous functions
│   ├── ForallExpr, ExistsExpr             Quantifiers (contracts only)
│   ├── OldExpr, NewExpr                   State snapshots (contracts only)
│   ├── AssertExpr, AssumeExpr             Assertions
│   ├── HoleExpr                           Typed hole (?)
│   └── IndexExpr                          Postfix indexing
│
├── TypeExpr                                Type expressions (syntactic)
│   ├── NamedType                          Simple and parameterised types
│   ├── FnType                             Function types
│   └── RefinementType                     { @T | predicate }
│
├── Pattern                                 Match patterns
│   ├── ConstructorPattern                 Some(@Int)
│   ├── NullaryPattern                     None, Red
│   ├── BindingPattern                     @Type (binds a value)
│   ├── IntPattern, StringPattern          0, "x"
│   ├── BoolPattern                        true
│   └── WildcardPattern                    _
│
├── Stmt                                    Statements
│   ├── LetStmt                            let @T = expr;
│   ├── LetDestruct                        let Ctor<@T> = expr;
│   └── ExprStmt                           expr; (side-effect)
│
├── Decl                                    Declarations
│   ├── FnDecl                             Function
│   ├── DataDecl                           ADT
│   ├── TypeAliasDecl                      Type alias
│   ├── EffectDecl                         Effect
│   └── AbilityDecl                        Ability
│
├── Contract                                Contract clauses
│   ├── Requires, Ensures                  Pre/postconditions
│   ├── Decreases                          Termination metric; a function's one clause is `FnDecl.decreases`
│   └── Invariant                          Data type invariant
│
└── EffectRow                               Effect specifications
    ├── PureEffect                         effects(pure)
    └── EffectSet                          effects(<IO, State<Int>>)
```

### Transformation

`transform.py` is a Lark `Transformer`: its methods are named after grammar rules and called bottom-up. Each method receives already-transformed children and returns an AST node. Sentinel types (`_ForallVars`, `_Signature`, `_TypeParams`, `_WhereFns`, `_TupleDestruct`) aggregate intermediate results during transformation but are never exported in the final AST.

**The pipe is a call by the time any phase sees it.** `a |> f(b)` is built here as the call it stands for, `f(a, b)`: a `FnCall`, `ConstructorCall`, `QualifiedCall` or `ModuleCall`, keeping the right operand's own node type, with the pipe's span and `piped=True`, a spelling-only field (`ast._spelling`) that takes no part in equality and that the formatter reads to print the pipe back. Beside it, `stage_span` (`ast._stage`) records where the call on the right of `|>` is written: a diagnostic about the call itself is placed there (`ast.report_span`: read by `TypeChecker._placement`, for what a call's own check reports and what a walk over the checked program reports about a call, and by the typed program's `judge`), so in a chain it names the stage at fault, while one about the call's value stays at the pipe. A right operand that is not a call is refused here (**E040**). There is no pipe operator in `BinOp`, so no walker over `BinaryExpr` can mistake a call for an operator.

**Immutability:** All fields use tuples, not lists. All dataclasses are frozen. Compiler phases never mutate the AST; they produce new data or collect diagnostics.

## Type Checking

**Files:** `checker/`, `naming.py`, `types.py`, `environment.py`

### Three-pass architecture

![The three checker passes: module registration harvests imported signatures, local registration populates the TypeEnv, binding.py binds every call to its declaration, and the checking pass checks every function body against the environment and that binding.](../assets/diagrams/checker-passes.svg)

<details>
<summary>Text version</summary>

```text
 Pass 0: Module Registration    Pass 1: Local Registration    Pass 2: Checking
 For each resolved module:      Walk all declarations and     For each function:
  • create a temp TypeChecker   register into the TypeEnv:     • bind forall vars,
  • register its declarations    • functions                     resolve param types
  • harvest signatures into      • ADTs + constructors         • push scope, bind params
    module-qualified dicts       • type aliases                • check contracts
  (signatures only, no           • effects + operations        • synthesise body type
   bodies checked)                                             • check effects
                                                               • pop scope
        --- TypeEnv, imports injected --->   --- TypeEnv fully populated --->

 Between passes 1 and 2, binding.py binds every call to its declaration;
 pass 2 reads that binding instead of resolving names itself.
 Output: list[Diagnostic], returned, never raised.
```

</details>

**Why signatures first:** forward references and mutual recursion. A function declared on line 50 can call a function declared on line 10, or vice versa. Pass 1 makes all signatures visible before any bodies are checked. Between passes 1 and 2, `binding.py` binds every call to its declaration, and pass 2 reads that binding rather than resolving names itself.

### Syntactic vs semantic types

The compiler maintains two distinct type representations:

- **`ast.TypeExpr`**: what the programmer wrote. `NamedType("PosInt")`, `FnType(...)`, `RefinementType(...)`. These are AST nodes with source spans.
- **`types.Type`**: the resolved canonical form. `PrimitiveType("Int")`, `AdtType("Option", (INT,))`, `FunctionType(...)`. These are semantic objects used for type compatibility.

`_resolve_type()` in the checker bridges them: it looks up type aliases, expands parameterised types, and resolves type variables from `forall` bindings.

Type aliases are **opaque at the head** of a slot name. If `type PosInt = { @Int | @Int.0 > 0 }`, then `@PosInt.0` counts `PosInt` bindings and `@Int.0` counts `Int` bindings; they are separate namespaces. But for type compatibility, `PosInt` resolves to a refined `Int` and subtypes accordingly.

A slot name's type **arguments** are the other half of the rule: they resolve in full, so under `type Cnt = Int` a parameter written `@Option<Cnt>` binds `Option<Int>`, one namespace with `@Option<Int>`, where `@Cnt` and `@Int` remain two ([spec §3.8.1](../spec/03-slot-references.md)). The head is the name the programmer chose for a binding, so leaving it opaque keeps a library's new alias from splitting a caller's namespace; an argument is a *component* of a structural type, so resolving it keeps one type from becoming two namespaces. A *refinement* alias resolves in argument position too, but to the predicate-elided `{@Int | ...}` form, which stays distinct from plain `Int`. `naming.py` implements all of it (Design Pattern 8).

### De Bruijn slot resolution

See [`DE_BRUIJN.md`](../DE_BRUIJN.md) for the conceptual background and worked examples. In brief: Vera uses typed De Bruijn indices instead of variable names. `@Int.0` means "the most recent `Int` binding", `@Int.1` means "the one before that".

![Slot resolution: parameters bind left-to-right into scope 0, a let pushes scope 1, and each Int slot reference counts backwards from the most recent Int binding.](../assets/diagrams/slot-scopes.svg)

<details>
<summary>Text version</summary>

```text
private fn add(@Int, @Int -> @Int) {        Parameters bind left-to-right.
  let @Int = @Int.0 + @Int.1;       @Int.0 = param₂ (rightmost), @Int.1 = param₁
  @Int.0                             @Int.0 = let binding (shadows param₂)
}

Scope stack after the let binding:
┌──────────────────────────────┐
│ scope 0 (fn params)          │
│   Int: [param₁, param₂]     │  ← bound left-to-right
├──────────────────────────────┤
│ scope 1 (fn body)            │
│   Int: [let_binding]         │  ← most recent
└──────────────────────────────┘

resolve("Int", 0) → let_binding    (index 0 = most recent)
resolve("Int", 1) → param₂         (index 1 = one before)
resolve("Int", 2) → param₁         (index 2 = two before)
```

</details>

The resolver walks scopes **innermost to outermost**, counting backwards within each scope. This is implemented in `TypeEnv.resolve_slot()`.

Each binding tracks its **source** (`"param"`, `"let"`, `"match"`, `"handler"`, `"destruct"`) and its **canonical type name**: the name slot references match against, rendered by `naming.py`. Alias opacity applies to that name's **head** only: `@PosInt.0` never counts `Int` bindings, while a parameter written `@Option<Cnt>` under `type Cnt = Int` binds `Option<Int>` and is reached by `@Option<Int>.0` (spec §3.8.1).

### Subtyping

The subtyping rules (`is_subtype()` in `types.py`) are:

- `T <: T`: reflexivity, `TypeVar("T") <: TypeVar("T")` included; a type variable is not compatible with a concrete type
- `Never <: T`: the bottom type subtypes everything
- `Nat <: Int`: naturals are integers; and `Int <: Nat`, which the checker permits and the verifier obligates (the value must be non-negative)
- `{ T | P } <: U` when `T <: U`: a refinement subtypes its base
- `T <: { U | P }` when `T <: U`: the predicate is the verifier's obligation, not the checker's
- `AdtType`: the same name, with covariant subtyping on the type arguments
- `FunctionType`: parameters contravariant, return and effect row covariant
- `UnknownType`, and the placeholder for a name nothing declares, are compatible with everything (error recovery)

### Error accumulation

The type checker **never raises exceptions** for type errors. All errors are collected as `Diagnostic` objects in a list. When a subexpression has an error, `UnknownType` is returned instead, which prevents cascading errors (one wrong type causing ten downstream mismatches, for example).

Context flags (`in_ensures`, `in_contract`, `current_return_type`, `current_effect_row`) control context-sensitive checks: `@T.result` is only valid inside `ensures`, etc.  Where `old()` and `new()` may be written is one method's to say, `_check_state_forms`, which finds every one under a root, types included, in one pass of `walk_nodes_within`.

### Built-ins

`TypeEnv._register_builtins()` registers the built-in types, effects and abilities, and a function for each record of the built-in registry, `builtins.py`. Function names follow the `domain_verb` convention (see spec §9.1.1): `string_` prefix for string ops, `float_` prefix for float predicates, `source_to_target` for conversions, prefix-less for math universals only (`abs`, `min`, `max`, etc.). New built-in functions must follow these patterns.

The **standard prelude** automatically provides `Option<T>`, `Result<T, E>`, `Ordering`, and `UrlParts` in every program without explicit `data` declarations (and `Json`, `HtmlNode`, `MdInline`, `MdBlock`, `Decimal`, `Request` and `Response` when a program mentions them), along with Option/Result combinators and the array built-ins (including `array_length`, `array_append`, `array_range`, `array_concat`, `array_slice`, `array_map`, `array_filter`, `array_fold`, `array_mapi`, `array_reverse`, `array_find`, `array_any`, `array_all`, `array_flatten`, `array_sort_by`). The names of its types are reserved: a declaration that takes one is refused (E158).

| Built-in | Kind | Details |
|----------|------|---------|
| `Option<T>` | ADT | `None`, `Some(T)` constructors |
| `Result<T, E>` | ADT | `Ok(T)`, `Err(E)` constructors |
| `Future<T>` | ADT | `Future(T)` constructor, a WASM-transparent wrapper |
| `MdInline` | ADT | `MdText(String)`, `MdCode(String)`, `MdEmph(Array<MdInline>)`, `MdStrong(Array<MdInline>)`, `MdLink(Array<MdInline>, String)`, `MdImage(String, String)` |
| `MdBlock` | ADT | `MdParagraph(Array<MdInline>)`, `MdHeading(Nat, Array<MdInline>)`, `MdCodeBlock(String, String)`, `MdBlockQuote(Array<MdBlock>)`, `MdList(Bool, Array<Array<MdBlock>>)`, `MdThematicBreak`, `MdTable(Array<Array<Array<MdInline>>>)`, `MdDocument(Array<MdBlock>)` |
| `State<T>` | Effect | `get(Unit) → T`, `put(T) → Unit` operations |
| `IO` | Effect | `print`, `read_line`, `read_char`, `read_stdin_byte`, `read_key_byte`, `read_file`, `write_file`, `read_bytes`, `write_bytes`, `args`, `exit`, `get_env`, `sleep`, `time`, `stderr` |
| `Async` | Effect | No operations; a marker for async computation |
| `Diverge` | Effect | No operations; a marker for non-termination |
| `array_length` | Function | `forall<T> Array<T> → Int`, pure |
| `array_append` | Function | `forall<T> Array<T>, T → Array<T>`, pure |
| `array_range` | Function | `Int, Int → Array<Int>`, pure |
| `array_concat` | Function | `forall<T> Array<T>, Array<T> → Array<T>`, pure |
| `array_slice` | Function | `forall<T> Array<T>, Int, Int → Array<T>`, pure |
| `array_map` | Function | `forall<A, B> Array<A>, fn(A → B) pure → Array<B>`, pure |
| `array_filter` | Function | `forall<T> Array<T>, fn(T → Bool) pure → Array<T>`, pure |
| `array_fold` | Function | `forall<T, U> Array<T>, U, fn(U, T → U) pure → U`, pure |
| `array_mapi` | Function | `forall<A, B> Array<A>, fn(A, Nat → B) pure → Array<B>`, pure |
| `array_reverse` | Function | `forall<T> Array<T> → Array<T>`, pure |
| `array_find` | Function | `forall<T> Array<T>, fn(T → Bool) pure → Option<T>`, pure |
| `array_any` | Function | `forall<T> Array<T>, fn(T → Bool) pure → Bool`, pure |
| `array_all` | Function | `forall<T> Array<T>, fn(T → Bool) pure → Bool`, pure |
| `array_flatten` | Function | `forall<T> Array<Array<T>> → Array<T>`, pure |
| `array_sort_by` | Function | `forall<T> Array<T>, fn(T, T → Ordering) pure → Array<T>`, pure |
| `string_length` | Function | `String → Nat`, pure |
| `string_concat` | Function | `String, String → String`, pure |
| `string_slice` | Function | `String, Nat, Nat → String`, pure; requires both positions on a character boundary |
| `string_char_code` | Function | `String, Int → Nat`, pure |
| `string_from_char_code` | Function | `Nat → String`, pure; requires the code below 128 |
| `string_repeat` | Function | `String, Nat → String`, pure |
| `parse_nat` | Function | `String → Result<Nat, String>`, pure |
| `parse_int` | Function | `String → Result<Int, String>`, pure |
| `parse_float64` | Function | `String → Result<Float64, String>`, pure |
| `parse_bool` | Function | `String → Result<Bool, String>`, pure |
| `base64_encode` | Function | `String → String`, pure (RFC 4648) |
| `base64_decode` | Function | `String → Result<String, String>`, pure (the library's: `base64_decode_bytes` then `bytes_to_string`) |
| `base64_encode_bytes` | Function | `Array<Byte> → String`, pure (RFC 4648) |
| `base64_decode_bytes` | Function | `String → Result<Array<Byte>, String>`, pure |
| `string_to_bytes` | Function | `String → Array<Byte>`, pure (the string's UTF-8 bytes) |
| `bytes_to_string` | Function | `Array<Byte> → Result<String, String>`, pure (UTF-8 decode) |
| `url_encode` | Function | `String → String`, pure (RFC 3986 percent-encoding) |
| `url_decode` | Function | `String → Result<String, String>`, pure (the library's: a percent-decoder then `bytes_to_string`) |
| `url_parse` | Function | `String → Result<UrlParts, String>`, pure (RFC 3986 decomposition) |
| `url_join` | Function | `UrlParts → String`, pure (reassemble URL) |
| `md_parse` | Function | `String → MdBlock`, pure (Markdown → typed AST) |
| `md_render` | Function | `MdBlock → String`, pure (typed AST → canonical Markdown) |
| `md_has_heading` | Function | `MdBlock, Nat → Bool`, pure (query heading level) |
| `md_has_code_block` | Function | `MdBlock, String → Bool`, pure (query code block language) |
| `md_extract_code_blocks` | Function | `MdBlock, String → Array<String>`, pure (extract code by language) |
| `async` | Function | `T → Future<T>`, `effects(<Async>)` (generic, eager evaluation) |
| `await` | Function | `Future<T> → T`, `effects(<Async>)` (generic, identity unwrap) |
| `int_to_string` | Function | `Int → String`, pure |
| `bool_to_string` | Function | `Bool → String`, pure |
| `nat_to_string` | Function | `Nat → String`, pure |
| `byte_to_string` | Function | `Byte → String`, pure; the value in decimal, as `nat_to_string` gives it |
| `float_to_string` | Function | `Float64 → String`, pure |
| `string_strip` | Function | `String → String`, pure |
| `abs` | Function | `Int → Nat`, pure |
| `min` | Function | `Int, Int → Int`, pure |
| `max` | Function | `Int, Int → Int`, pure |
| `floor` | Function | `Float64 → Int`, pure |
| `ceil` | Function | `Float64 → Int`, pure |
| `round` | Function | `Float64 → Int`, pure |
| `sqrt` | Function | `Float64 → Float64`, pure |
| `pow` | Function | `Float64, Int → Float64`, pure |
| `int_to_float` | Function | `Int → Float64`, pure |
| `float_to_int` | Function | `Float64 → Int`, pure |
| `nat_to_int` | Function | `Nat → Int`, pure |
| `int_to_nat` | Function | `Int → Option<Nat>`, pure |
| `byte_to_int` | Function | `Byte → Int`, pure |
| `int_to_byte` | Function | `Int → Option<Byte>`, pure |
| `float_is_nan` | Function | `Float64 → Bool`, pure |
| `float_is_infinite` | Function | `Float64 → Bool`, pure |
| `nan` | Function | `→ Float64`, pure |
| `infinity` | Function | `→ Float64`, pure |
| `string_contains` | Function | `String, String → Bool`, pure |
| `string_starts_with` | Function | `String, String → Bool`, pure |
| `string_ends_with` | Function | `String, String → Bool`, pure |
| `string_index_of` | Function | `String, String → Option<Nat>`, pure |
| `string_upper` | Function | `String → String`, pure |
| `string_lower` | Function | `String → String`, pure |
| `string_replace` | Function | `String, String, String → String`, pure |
| `string_split` | Function | `String, String → Array<String>`, pure |
| `string_join` | Function | `Array<String>, String → String`, pure |

Additionally, `resume` is bound as a temporary function inside handler clause bodies (in `_check_handle()`). Its type is derived from the operation: for `op(params) → ReturnType`, `resume` has type `fn(ReturnType) → Unit effects(pure)`. The binding is added to `env.functions` before checking the clause body and removed afterward.

## Contract Verification

**Files:** `verifier.py`, `smt.py`
### Tiered model

The spec defines three verification tiers. The compiler implements Tiers 1 and 3:

| Tier | What | How | Status |
|------|------|-----|--------|
| **1** | Decidable fragment: QF_LIA + Booleans + comparisons + if/else + let + match + constructors + `array_length` + decreases | Z3 proves automatically | Implemented |
| **2** | Extended: quantifiers, function call reasoning, array access | Z3 with hints/timeouts | Not implemented |
| **3** | Everything else | Runtime assertion fallback | Warning emitted |

When a contract or function body contains constructs that cannot be translated to Z3, the verifier **does not error**: it classifies the contract as Tier 3 and emits a warning, so an untranslatable construct never fails verification on its own.

### Verification condition generation

![Proof by refutation: the requires clauses become assumptions, the negated ensures becomes the goal, and Z3's unsat/sat/unknown answers map to Verified, Violated-with-counterexample, and Tier 3.](../assets/diagrams/z3-refutation.svg)

<details>
<summary>Text version</summary>

```text
 requires(P₁), requires(P₂)           ensures(Q)
         │                                 │
         ▼                                 ▼
  assumptions = [P₁, P₂]          goal = Q[result ↦ body_expr]
         │                                 │
         └────────────┬────────────────────┘
                      ▼
               ┌─────────────┐
               │  Z3 Solver  │
               │             │
               │  assert P₁  │   Refutation: if ¬Q is satisfiable
               │  assert P₂  │   under the assumptions, there's a
               │  assert ¬Q  │   counterexample. If unsatisfiable,
               │             │   the postcondition always holds.
               │  check()    │
               └──────┬──────┘
                      │
            ┌─────────┼──────────┐
            ▼         ▼          ▼
         unsat       sat      unknown
        Verified   Violated    Tier 3
                  + counter-
                   example
At a call site the callee's requires is a goal of its own (E501), and its
ensures joins the assumptions about the call's result.
```

</details>

**Forward symbolic execution:** The function body is translated to a Z3 expression, and `@T.result` in postconditions is substituted with this expression. This is simpler than weakest-precondition calculus and equivalent for the non-recursive straight-line code that Tier 1 handles.

**Trivial contract fast path:** `requires(true)` and `ensures(true)` are detected syntactically (`BoolLit(true)`) and counted as Tier 1 verified without invoking Z3. Most example programs use `requires(true)`, so this saves solver time.

### SMT translation

`SmtContext` in `smt.py` translates AST expressions to Z3 formulas. A construct it has no term for becomes a stand-in of its checked type's sort, carrying the type's facts, and a refutation that rests on one reports the obligation undecided; it returns `None` only for a value with no sort, which triggers Tier 3 gracefully.  Every sort is the sort of a type the checker gave: a slot's of its declaration's resolved type, and a construction's of its own, a type variable left open there taking the type its position fixes, else `Int` (`ContractVerifier._constructed_type_of`); `Nat` and `Int` are one sort, as a refinement and its base are (#1525).

`SlotEnv` mirrors the De Bruijn scope stack with Z3 variables. It is immutable: `push()` returns a new environment. `resolve(T, n)` computes `stack[len - 1 - n]`.

**Known values** (#509, spec §6.4.2).  What a built-in returns for given arguments is said in one place, its compiled code, and `vera/evaluate.py` is the one place that runs it.  `SmtContext._known_call` is asked where a built-in's call has no term: the call gets the stand-in every such call gets (`_stand_in`), and where each argument has a value (`_known_value`), the built-in's own is recorded beside it.  Whether an expression is a known form is one question with one answer, `known_form`.  Whoever binds a slot or `@T.result` asks it of the expression bound and records the answer with the binding (`SlotEnv.push`, `set_result_var`), a binder that says nothing is not known, and no reader takes the answer from a term.  The value is one fact, `stand-in == value`, that `known_facts` alone gives, to a query that reads the stand-in or where a fact of the base context does.  Inside `_values_withheld` it gives none, and a known call there is a stand-in that nothing ties to another call.  The one term that would not exist then, the stand-in of a call the checker's types do not reach, is in `_known_only`, and a withheld query that reads it is undecided (`_withheld_verdict`).  The arguments are read from the terms the call's clause was checked with, so nothing is translated twice.  `_known_verdict` is the one place that says what a value may change.  It asks a goal with the values withheld, then with them, and where only the values prove it, whether the premises hold together: one solver check.  Where they do not, a goal the withheld question refuted, as written and with the values put in, is refused; any other proof stands only where `_never_reached` holds, and elsewhere the withheld answer is the answer.  A built-in's precondition that no value of the call's arguments meets, with the known values put in, is refused before any premise is read (`_no_value_meets`): one check of the precondition with what the parameters' types, and the bases of the other values' types, state of what it reads (`note_type_facts`, which `assume` calls with a fact its *of_type* says a type states).  `SmtResult.refuted` says what refutes a goal: some input, every input, or every input at a goal in code whose premises contradict each other.  `_never_reached` asks whether the branches entered (`branch`), the `requires` (`note_required`) and the known values contradict one another, which hold in every run that is there, and only then does a proof the contradiction gives stand, or a diagnostic say that the code never runs.  The E501 and E505 texts are written from it.  The evaluator compiles and runs with every `VERA_*` flag read as off and with limits on fuel, memory and text (`RunLimits` in `codegen/api.py`), so a verdict depends on neither the clock nor the environment.  `vera test` reads the same constants in its own solver, and skips a function whose input constraint reads a stand-in with no known value (`SmtContext.reads_unknown`).

**Facts per program point** (#1925, #2074, spec §6.4.3).  A fact's stamp is a `Point`: where it was learned, and the last point that may read it.  `SmtContext._enabled` alone decides from the two whether a query reads the fact, for every fact however it is held.  `check_valid` asks a goal first from the facts that hold at its point, and only where that fails offers the withheld ones (`Offered`): those whose last point is past, then the disclosed ones too.  A goal proved then is `ended` or `disclosed`, a Tier-3 outcome each kind of row records through one method (`_record_ended`, `_report_disclosed_demotion`), and never `verified`.  The verifier hands the context the body's evaluation order (`evaluation_order`: each node's enter and exit numbers, one counter over `vera.fold.children`, with a `State` handler's clauses before its body, since an operation may run one before the body learns anything (#2083); the counter steps by three, so the two numbers below a node's exit are its measure point and its run point; and the last point of its facts, which is the exit of the innermost node around it that a run can skip or leave early, a handled body unless `lowering.handled_body_runs_to_its_end` says code generation runs it to its end, a handler's clause or a closure's body, else the end of the body), and every fact the body's translation learns is stamped with a point: the exit of the innermost ordered node under translation, a `match` arm body's entry or a destructure value's exit (`stamped_at`), a call's run point, one below its exit, for a fact its precondition's own translation learns (`at_run_point`), a recursive call's measure point, two below, for a fact its measure learns at a tail call (`at_measure`, whose queries read up to that point), else the walked row's point, else after the body.  So a route that learns a fact and says no point for it loses the fact in the body, where it never hands it to every row.  `assume` asserts a stamped fact behind its point's tracker; a fact that holds everywhere (a modelled function's axiom, a size's `>= 0`) says so, through `assume_everywhere`, and what a driver learns before the body (the parameters' types, the `requires`) is learned between `open_entry` and `set_point_order`.  Each entry of the narrowed, withheld and value-fact lists carries its own stamp.  A stand-in met again past the last point of its facts has what its type states stated again there (`_stand_in`), since the value exists there too.  A query reads only the facts that hold at its point: an operation row's (`at_row(..., inclusive=False)`) or a query made while a node is translated stops before the node's exit, a binding row's (`inclusive=True`) includes it, as does a query made while a callee's contract is expanded at the call outside a precondition check (its `ensures`, assumed after the call), and a query with no point (a contract's rows, the premise screen) is made after the body and reads every fact that still holds there.  The premise screen reads `base_assertions()`, the facts with their trackers stripped.  A fact is also held under the branch that learned it.  `SmtContext._path_conditions` is the one record of the branches the solver's reader is in, `_guard_fact` holds what is learned there under it, and `SmtContext.branch` is the one way into a branch, for the translation and for every walk the verifier makes: a side of an `if`, an arm of a `match` (`arm_condition`: its own pattern matches and no earlier one did), the right operand of `&&`, `||` or `==>`.  A condition the solver has no term for, or that a pattern states only in part, is stood for by a fresh `Bool` beside the part that is known (`stated`), which says that the run enters the branch, so a branch never holds nothing.  Nothing states the `Bool`, so what the branch teaches proves nothing outside it; and a goal that has a counterexample is asked again with every such `Bool` true (`_attempt_refutation`), so no refutation rests on a branch's not having been entered: where the second question has no counterexample the row is Tier 3, whether the facts it was asked from hold at its point or are withheld.  Each of the two sides of an `if` whose condition has no term has a `Bool` of its own (`side_conditions`).  So a row in another branch, or after the `if` or the `match` on a path that did not take the branch, does not read its facts (#2072).

**A call that never returns** (#2083, spec §6.4.3).  `SmtContext._never_returns` is the one reader of whether an expression ever returns, for a join and a call alike.  A call is recorded there where its callee's row lets it leave (`types.may_not_return`) and its facts leave no run past it (`_leaves_no_run`, the question a join asks too).  `_assume_callee_facts` then states them only where a branch around the call lets a run avoid it (`_would_contradict`), so they never contradict the function's premises.  That second question alone reads the known values (`_leaves_the_function_none`, #509).  The first is asked with them withheld, because an enclosing join learns from its answer that an arm was not taken, and a goal asked with the values withheld reads what the join learned.

**Two calls of a pure function** (#2107, #2137, spec §6.4.2).  `SmtContext._one_result` is the one place that says which two calls have one result.  Each pure callee has one uninterpreted symbol, keyed by its `FunctionInfo` (a generic's is its instance's), and each call's result is that symbol applied to the terms of the call's arguments, so the solver's congruence gives the rest.  The result keeps a constant of its own: taint, disclosure and a call's lineage are recorded of it, and `_per_element` finds it in a fact that cannot be stated of every element.  The solver is told of the equation (`CallSolver.note_call`) and does not hold it as an assertion, since it brings the arguments' terms into a question that may read the results alone, and deciding whether two `Float64` quotients are equal can use the whole budget.  `CallSolver.check` is the one place that says which equations a question is asked with.  It leaves them out where the question reads fewer than two results of a symbol.  Otherwise it asks without them, where `unsat` is the answer; then with them at one or two points, each input of the arguments' arithmetic held to a value, where `sat` is the answer; then with them and nothing held.  An input is a leaf by structure, any number that is not an operator applied to others (`_inputs_of`), so no kind of term is listed: holding a term only adds a premise, whatever the term is.  The stages share the budget of one question by `STAGE_SHARES`: what a stage leaves goes to the next, and the last share is kept for the whole question, so no stage before it can leave it unasked.  A `sat` or an `unsat` is the answer a solver that held every equation would give, and no point is a premise of an `unsat`.  An `unknown` says only that the stages did not answer in their shares.  A known built-in's value that the equations read is stated to every question (`_note_known_in_base`), as one an asserted fact reads is.  A call whose callee's facts are not assumed, a built-in's with no model (`_builtin_result`), a generic's or one whose precondition is left to run time, comes there with its stand-in (`_unmodelled_result`).  A goal that reads that stand-in is refuted only where no value of it makes the goal true, given what holds there.  Its arguments decide it, so `_taint` records it as `Weak.TIED`, between a stand-in nothing is known of (`UNREAD`) and a declared call's result whose `ensures` holds a stand-in (`PROMISED`).  `_mentions_stand_in` is the one reader of the kinds, and each caller says from which kind it asks: the E521 test from `UNREAD`, so a `requires` that reads a tied result is read whole; a call's binding from `TIED`, so what an argument owes of one is left to the callee's run-time check (`_statable_part`); every other from `PROMISED`, which is all of them.  A built-in's call is not tied where the verifier has no instance of it, as the checker records none for a generic built-in that is lowered inline, or where its result's type has no sort.

**A call result's type facts** (#1963, spec §6.4.2 and §6.4.3).  `_assume_callee_facts` assumes, beside the callee's `ensures` and the refinements its return type writes, what that type states of a value at every position.  The verifier's `_call_result_facts` hook builds it: `_invariant_facts` over the fresh result, read in the callee's module (`_callee_namespace`, so an alias name resolves as the callee declared it), which reaches `ContractVerifier._type_invariant` (an `Int`'s range, a `Nat` inside the type, a refinement over a data type inside it).  It is asked of `_established_facts` with the nested refinements, the one gate for a value's declared-type facts, so a disclosed callee's result (#1406) and an unestablished one (#1897) offer it only to a second attempt, and a proof that needs it is Tier 3.  `_assume_callee_facts` assumes what the hook keeps under the call's binding and path (`_guard_fact`), stamped by `assume` at the innermost ordered node's exit, the call's own, so the call's arguments, its precondition (checked `at_run_point`, one below the exit) and every earlier row do not read it.  A row after the call does: an overflow, a `@Nat` subtraction or binding over the result, and the `_range_premise` an outer call over it asks (#1928), which the result's range now meets.  A result declared at a sort its return type does not have (the `declare_int` fallback) states nothing, and a stated fact that mentions a stand-in taints the result, as a stand-in's own facts do.

**The ranges a data type states** (#1731, spec §6.4.2).  `ContractVerifier._type_invariant` states one level of a type: a component that is itself a data value is the opaque fact `ranges:K(t)`, which says that `t` holds every range `K` states of it at every depth, `K` being the type without its refinements.  The fact is the same formula in a caller's premise and in a call's guard, so a component passed on meets the guard by itself, and a premise is as long as one level of its type, whatever the type's constructors, fields and mutual recursion multiply to.  The definition (`ranges:K(t)` holds exactly where one level of `K` at `t` does) is never a quantified axiom.  Each half is stated where it can be used: read, `ranges:K(t) => level`, at a `match` binder, a destructure's component and a construction (`_read_ranges`); earned, `level => ranges:K(t)`, at the components of a construction, a join or an array literal inside a call's argument (`_earn_ranges`); widened, `ranges:S(t) => ranges:T(t)`, where `T` has an `Int` for a `Nat` of `S` (`_note_ranges`).  All three are true of every value whoever produced it, so they are stated through `assume_everywhere` and outside `_established_facts`: a range is learned only where the invariant walk assumes a level or a `ranges:K`, which the gate decides.  `SmtContext.alpha_key` numbers a formula up to the names of its bound variables, so `_premise_held` looks a guard's fact up among the standing premises instead of comparing it with each.

**A recursive position's row** (#1930, spec §2.6.4).  `_Builder._refined_paths` (`obligations/table.py`) walks a target type below the head for the positions its source's type does not state, and does not walk a data type it has entered above: at such a recursive position it yields one row held to the data type itself (an `AdtType` target, not a `RefinedType`), standing for every level below, where `_differs_below` finds a position the source's type differs at.  That question visits each pair of types, the target's and the source's, once (the pair, since mutually recursive types that rotate their parameters bring the source's instantiation round more slowly than the target's), and the walk asks it before it enters any type: the paths through types that name each other multiply with each type, so a path is taken only where it ends in a row (#1731).  `narrowing.differing_tree` keeps the same rule for its `Nat` positions (`_narrowing_pairs`).  A source of the same type there has no row.  The row reaches every caller of the walk (`narrowing_rows` for a `let`, an argument, a return, a field, an element, a store and a `put`; `_binder_path_rows` for a `match` binder and a destructure; `_clause_binder_rows` for a handler clause's binder), unguarded, since no check reads below a value's head.  The verifier decides it in `_decide_below_head` against `_recursive_position_goal`, which is the opaque `refines_K` of the component that `_recursive_refinement_fact` states of a value of the type there: proved where the facts hold that symbol of that term or a construction earns it, and refused (`E505`) where a level a construction writes is false for every value, and otherwise Tier 3 with `_RECURSIVE_POSITION_REASON` (a countermodel alone is no refusal, since `refines_K` is defined only at the terms a program names), which `_settle_rows` discloses (`E506`).  The definition (a value meets the type exactly when its level does and each recursive component meets the type) is never a quantified axiom: it is instantiated at named terms in its two directions.  Reading: at a `match` binder or sub-pattern field (`_subpattern_source_facts_term`) and a destructure component (`_destructure_readings`, through `SmtContext._destructure_reading_hook`), `refines_K(c) => level(c)` is stated through `_established_facts`, so a disclosed or narrowed source reads nothing.  Earning: `_recursive_earnings` states `level(c) => refines_K(c)` as a premise of the whole-value query and of a recursive-position row, for each construction a goal's `refines_K` atom names, only where `_recursive_level`'s walk is complete.  `_decide_below_head` decides every component's row, from that component alone, wherever the value stands (a `let`, an argument, a returned leaf).  `_nested_refinement_discharge` asks one query of a whole value only where the walk reaches none of its rows (`_decided_by_component`), so a component that holds stays proved beside one that does not (#2072).  A `Nat` at a recursive position is not this row's: the composite walk (`narrowing.differing_tree`, its `again` node) checks it at run time.

**A value written in place** (#1943, spec §2.6.4).  A component a construction writes (a `Tuple` component, a data constructor's field, an array element, a `Set` element, a `Map` key or value, the value `async` is given, nested to any depth) is put to the solver where it is written, as a value written at the position itself is.  `_obligate_construction_component` decides a component's head (refined first, then `Nat` through `_head_rows`) and otherwise hands it to `_descend_construction_container`, which steps through a block, an `if` and a `match` and then obligates each value the construction puts at a position of the expected type, at the type the position holds it to (the expected type's arguments, or `TypedProgram.field_types_at` for a data constructor's field, read through `_linked_type`): one branch for a constructor's application, one for an array literal, and one that reads what a built-in call stores from `carriers.CONSTRUCTING_CALLS`, which the censuses in `tests/test_construction_descent_1943.py` and `tests/test_type_positions.py` hold to the positions of `carriers.positions_below`.  A chained insert's receiver is listed at the container's own type.  The descent is entered at every place a construction stands: a `let`, a return, a call argument (`_binding_fn_call` for the calls of `CONSTRUCTING_CALLS`), a constructor's field (`_binding_constructor_call`) and an array literal.  The memo keys a component by its position, so the routes that reach it record it once, and a handed-down row (`Row.handed`) is a head row like any other, not a composite-walk row (`_walked`), so its value has one record and `_settle_rows` never meets a proof with a stale Tier 3.  A refined alias head stops the descent; that stop is #1945's.

| AST construct | Z3 translation |
|---------------|----------------|
| `IntLit(v)` | `z3.IntVal(v)` |
| `BoolLit(v)` | `z3.BoolVal(v)` |
| `SlotRef(T, n)` | `env.resolve(T, n)` |
| `ResultRef(T)` | `result_var` |
| `+`, `-`, `*`, `/`, `%` | Z3 integer arithmetic |
| `==`, `!=`, `<`, `>`, `<=`, `>=` | Z3 comparison |
| `&&`, `\|\|`, `==>` | `z3.And`, `z3.Or`, `z3.Implies` |
| `!`, `-` (unary) | `z3.Not`, negation |
| `if c then t else e` | `z3.If(c, t, e)`; the other branch's term where one never returns (`SmtContext._never_returns`), with the fact that it was not taken learned at the `if`'s exit unless no run gets there (`SmtContext._completed`, #2072, #2083) |
| `array_length(arr)` | Uninterpreted function, constrained `>= 0` and below `heap_layout.length_limit` of the element size the array's sort fixes, one byte (`MIN_ELEMENT_BYTES`) where it fixes none (`SmtContext._get_length_fn`, `_element_bytes_of`, #1502) |
| `abs(x)` | `z3.If(x >= 0, x, -x)` |
| `min(a, b)` | `z3.If(a <= b, a, b)` |
| `max(a, b)` | `z3.If(a >= b, a, b)` |
| `nat_to_int(x)` | Identity (both IntSort) |
| `byte_to_int(x)` | Identity (both IntSort) |
| `let @T = v; body` | Push `v` onto `SlotEnv`, translate body |
| `match ... { arms }` | Nested `z3.If` chain with recognizer conditions, an arm that never returns left out as an `if`'s is |
| A constructor (`None`, `Some(v)`, `Cons(a, b)`) | The constructor of the Z3 datatype of its checked type |
| `decreases(e)` | Verified via `e_callee < e_caller` (Nat) or rank function (ADT) |
| `handle` whose every clause resumes once, in tail position | The body's value, each operation's result a stand-in of its type |
| Any other `handle`; lambda, quantifier, `old`/`new` | A stand-in of the checked type where it has a sort, else `None` (Tier 3) |

### Disclosed facts, and how they cross an import

A declared-type fact is sound to assume only while the obligation establishing it was **discharged**.  When the run instead *disclosed* it (reported it as neither proved nor guarded), a caller's proof that needs it rests on something the run admitted it could not establish. `SmtContext.check_valid` therefore withholds such facts from the first attempt and reports a goal that then needs them as `disclosed`, which the verifier records as Tier 3 with **E534**.  `disclosed_fn_names()` is the ONE derivation of which functions are in that state, read by the cold `verify_program` fixpoint and by the warm session alike.

What a later pass verifies under is derived once too (#2017).  `DisclosureFixpoint.next_pass` takes a pass's obligations and returns the `PassContext` the next pass runs under: the disclosed set, grown by union with every set before it and never replaced, and each disclosed function's reason (`unestablished_reasons`, the more decided of two reasons winning), which an E534 description reads ("proved FALSE", "could not decide", "could neither prove nor guard").  `PassContext.apply` is the one setter, called through `DisclosureFixpoint.begin` by the cold loop (`_rerun_until_disclosure_settles`) on its own verifier and by the warm session on each pass's fresh one, whose slice cache keys on `PassContext.cache_key`.  A reason that climbs (undecided, then refuted) is a change of context as a new name is, and runs another pass, so a description citing it is written under the reason the run ends with.  The set only grows and a reason only climbs, so the loop ends: it is bounded by the program's functions and the three ranks of their reasons, and a pass that adds no name and raises no reason stops it.  A function a pass found unestablished stays disclosed when a later pass happens to establish it, since handing its facts back would let a later pass assume more than an earlier one.  What a cold pass still carries that a warm pass's fresh verifier does not is a function of the program (`_answers`, `_disclosure_index`, `_refines_types`), reset per function by `_verify_fn`, reset per pass by `register_program`, or keyed by a record of the pass that made it; the per-pass buffers and the binder counter are reset by the cold loop.

A refuted obligation discloses its function, so the fixpoint verifies it again, and a later pass's answer must not replace a refutation by counterexample (#2013).  A later pass holds no premise on a query's first attempt that an earlier pass did not, so a model of the earlier pass's premises and the negated goal is one of the later pass's; a later `unknown` or timeout on that attempt has failed to find it again, not done better.  The store answers a query's first attempt alone: where the later pass's second attempt, the one `check_valid` makes with the withheld facts added, proves the goal, the answer is the disclosure (E534), as it is in a single pass.  That holds of a model and not of a proof: a refutation reached by an unsat answer (an `assert` proved false, the second check of the `index_bounds` and `int_overflow` two-checks, the re-ask over a placeholder or a stand-in) or by a refusal on `unknown` rests on premises a later pass may withhold, and an `assert` proved false from a disclosed producer's declared-type fact is Tier 3 once that fact is withheld.  So the refutation is kept where it is decided, at the question, and only a refutation its model alone decides: `SmtContext._check_refutation` stores a `violated` answer whose model shows every stand-in it reads free (`vera.smt.RefutationStore`, keyed by the inputs and result term with their sorts, the goal, and the premises beside the negated goal, each term by its s-expression and the signature of every declaration it applies, since Z3 prints an application without its declaration; the entry names the stand-ins `_chosen_for_a_stand_in` showed free, and a lookup misses on any other stand-in the model reads), and a later pass asking the same goal over a subset of those premises is given that answer, status and counterexample, without asking the solver.  `unsat`, `unknown`, a timeout, and any refutation an unsat answer took part in are never stored, so they are asked again.  The verifier records the obligation and emits its diagnostics as for any refutation, so one written obligation is one record with its own diagnostics, whatever the passes answered.  The store lives on `DisclosureFixpoint` and reaches each pass's `SmtContext` through `DisclosureFixpoint.begin`; the warm session's cached slice keeps what its computation stored (`FnCacheEntry.refutations`) and stores it again when it is replayed.  A refutation by proof, like every other verdict, follows the last pass, so a proof a later pass does not reproduce is still demoted.  The second attempt of a later pass does hold more: a withheld fact is offered there without the path and call bindings it was held under, and the only verdict that can give is `disclosed`, which the refutation found under the scoped premises outranks.

It reads the run's obligation stream, and an imported callee's obligations are never in it, since the importer harvests contracts, not proofs.  `disclosure.py` supplies the missing half: a `ModuleDisclosureIndex` built from the resolved-module closure answers "what did module *p* disclose?" by running *p*'s own verification and asking the same `disclosed_fn_names()`, so a library's disclosure reaches its importers without the importer carrying the library's obligation stream.  Three properties keep it correct:

- **Lazy, and bottom-up.** A module is verified only when a call this walk already found has declared-type facts that ask about it, so importing a module costs nothing until it matters. The first ask then computes every manifest the target depends on in dependency order, so each module is verified exactly once and its imports' answers are already cached when its own verification runs. Answering lazily and letting the answer recurse would nest one whole verify pipeline per import hop, which is quadratic in the chain and bounded by the interpreter's stack rather than by the closure; a long import chain would then fail with `E699` on a program that verifies clean. Both DAG walks are iterative for the same reason, and the sub-checks share one `body_check_memo`, so a module's bodies are checked once for the whole closure.
- **Content-addressed.** The cache key is the module's own source, its transitive closure's sources, and the solver budget: the complete set of inputs its disclosed set is a function of.  A diamond pays once, and an edit to any module in the closure is a different key, so the warm `VerificationSession` invalidates automatically.
- **Transitive by recursion.** Computing A's manifest runs A's own verification, which builds its own index over A's closure and asks it about B.  A three-hop chain taints hop by hop with no special case.

`_scrutinee_is_disclosed_call` checks the two places a disclosure can live: this run's set (local callees, and every imported generic whose clone this run verifies, under its link name, which is the name the linked program calls it by) and the defining module's manifest.  A call of an imported function reaches the manifest through the declaration its link name names (`_decl_of_link`, the module and name the resolver pass bound the call to), but only once `_local_fn_names_in_scope` has confirmed the call is not answered lexically first.  That set is the program's `where` helpers on the call's chain and its top-level functions, as NAMES rather than resolved infos: the disclosure fixpoint re-registers the program with fresh info objects while the registry keeps the first pass's, so an identity comparison would answer True on pass one and False on pass two.

Each consulted disclosure records its `DisclosureSite`, and the demotion cites it. Across an import, the library's `E504` is in the library's run, which the importer discards by design, so a message that said only "a fact this run could neither prove nor guard" would name nothing the reader can look at, and would not be true of the importing run.  The sites are per-function state with the same lifetime as the withheld facts they describe.

### Counterexample extraction

When Z3 finds a satisfying assignment to the negated postcondition (a counterexample), the verifier reads the model at the function's inputs and includes them in the diagnostic. `SmtContext._extract_counterexample` returns a `Counterexample` holding two things: the model's value of each input the verifier declared with `declare_input` (each parameter, by its slot reference, or a refinement predicate's binder), which a decision such as a fix's clause reads, and each value written as the program would write it (`vera/literals.py`, through the canonical formatter), which `counterexample_text`, the one writer of the block every emitter calls, prints. A constant the context declares for itself (a call's stand-in, an array literal) is not an input and is never listed; a zero-size input is not listed, one with no literal form is named with a note, and with nothing to list there is no header. For `ensures(@Int.result > @Int.0)` on a function returning `@Int.0 + @Int.1`:

```text
[E500] Error at ce.vera, line 3, column 3:

      ensures(@Int.result > @Int.0)
      ^

  Postcondition does not hold in function 'f'.
    Counterexample:
        @Int.0 = 0
        @Int.1 = 0
        @Int.result = 0

  The SMT solver found concrete input values for which the postcondition is false. ...

  Fix:

    Resolve the mismatch between the function body and its contract: ...

  See: Chapter 6, Section 6.4.1 "Verification Condition (VC) Generation"
```

## Code Generation

**Files:** `codegen/`, `wasm/` (split into domain mixins, which the module map above lists)

### Compilation pipeline

`compile()` in `codegen/api.py` takes the typed program a clean check built (`vera.typed.build(...)`), the source text and the file name, and produces a `CompileResult` containing WAT text, WASM bytes, export names, and diagnostics.

```text
TypedProgram → CodeGenerator._compile_program()
                 Pass 0     hoist where-helpers (the entry's, each module's,
                            the library's the module holds)
                 Pass 0.5   register imported module declarations
                 Pass 1     register local signatures; 1.2 the library the program reaches
                 Pass 1.5   emit the typed program's clones
                 Pass 1.6   rewrite ability operations
                 Pass 2     compile function bodies
             → WAT module text
             → wasmtime.wat2wasm() → WASM bytes
             → validation.validate_module() → a valid module, or E699
```

`wat2wasm` assembles: it resolves names and encodes, and checks nothing else, so a module can assemble and still be one no loader accepts (a load names memory 0 implicitly, and a module that declares no memory assembles, #1900).  `compile_program` therefore validates the bytes once, right after assembly (`codegen/validation.py`), and a module that does not validate is an E699 with the validator's message and no bytes, so no command writes or runs it.  The `--target wasi-p2` component is checked where it is built, by constructing it (`build_component`, from `vera compile` and from `wasi_host.py`).

Registration before compilation mirrors the type checker: Pass 1 registers every function signature so forward references and mutual recursion work, and Pass 2 compiles the bodies.

### WASM translation

`WasmContext` in `wasm/` mirrors `SmtContext` in `smt.py`. It translates AST expressions to WAT instructions with `translate_expr()`, which dispatches on AST node type through a `fold.dispatch` table and scopes each expression's GC shadow roots (`_scope_shadow_roots`). It returns `None` for an unsupported construct, the same pattern as the SMT translation.

`WasmSlotEnv` mirrors `SlotEnv`: it maps typed De Bruijn indices (`@T.n`) to WASM local indices. It is immutable: `push()` returns a new environment.

### String pool

`StringPool` manages string constants in the WASM data section and deduplicates identical strings. Each string gets an `(offset, length)` pair. `StringLit` compiles to two `i32.const` instructions pushing the pointer and length.

### IO host bindings

`IO.print` compiles to a call to an imported host function. The `execute()` function in `codegen/api.py` provides the host implementation via wasmtime's `Linker`: it reads the String's bytes from WASM linear memory and captures them, and writes them unchanged to stdout when asked to mirror (`runtime/output.py`). The IO host functions stay inline in `execute()`, unlike the other effects, which are in `vera/runtime/`. See **Host-binding families** below for the rationale.

### Host-binding families (`vera/runtime/`)

Every host import a module can declare is a row of the built-in registry, `builtins.py`: its name, its WAT signature, its family, and the flags its declaration sets.  Code generation declares the rows a module uses; the families below implement them.  `execute()` lives in `codegen/api.py`; the rest of the wasmtime host layer is in `vera/runtime/`: trap classification (`traps.py`), WASM memory marshalling (`heap.py`), and **one module per optional effect family**, each exposing a single `register_<family>(linker, …)` that defines and registers its host callbacks. `execute()` binds a module's imports through `HOST_BINDERS`, the binder of each import's row's family, so the module's imports are bound exactly, and an import no row declares, or one no binder defines, is a `HostBindingError` naming the row. The compiled `.wasm` import interface does not depend on this layout, which is internal structure, not a contract.

![The wasmtime host layer: execute() binds each host-import family the module declares through one adapter module per family; the fused Async adapter carries an explicit store, IO stays inline as execute()'s observation channel, and no built-in function needs an adapter, each being the module's own code. The module's import interface is the portability contract the browser runtime also implements.](../assets/diagrams/host-families.svg)

**What counts as a "family" module.** Each of the five (`random`, `http`, `async_http`, `inference`, `db`) is a *pluggable adapter* with minimal coupling to `execute()`. Http/Inference wrap network calls; Db opens one connection per run, captured by its op closures; Random is one import, 64 random bits, which a `String` hash also draws its key from. Most are stateless, each bound when the module declares an import of its family. The fused Async adapter keeps a Python-side store that `execute()` creates and reads back (`async_http.py`'s `register_async` takes the `future_store` `execute()` builds up-front, publishes it as `host_store_refs["future"]` so it reaches `host_store_sizes`, and has its entries evicted by `host_decref_handle`, kind 4, which also cancels a future that never started), passed as one explicit parameter, so each family stays a self-contained unit. `heap.py` holds the marshalling primitives they all call. `State<T>` needs no adapter: each cell is a mutable global of the module, exported as `vera.state.<T>` for an embedder or a debugger to read; `execute()` and the browser runtime neither report nor set it, and a handler in the program gives a cell its first value (spec §12.4.2). `Map` and `Set` need none either: they are the module's own code (`wasm/hamt.py`), and nor do JSON, Markdown, HTML, `Decimal`, the regular expressions, the logarithms and the trigonometric functions, which are the standard library's (`library/`).

**Why IO is *not* a family module.** IO stays inline in `execute()` by design. Unlike the adapters, IO is execute()'s **observation channel**: its host callbacks write into state that *becomes the return value* (`output_buf`/`stderr_buf` → `ExecuteResult.stdout`/`stderr`, `last_violation` → the trap diagnostic via `_classify_trap`, `tee_stdout` → the live-streaming decision, the code `IO.exit` records → `ExecuteResult.exit_code`). Each adapter is self-contained in its own module. Moving IO out would split one coupled unit across a file boundary, behind a context object that both the host callbacks and the result-building code would have to thread through. In Vera's *surface* model IO is an effect like any other; in the compiler's structure it is execute()'s I/O substrate, and the module layout follows the compiler's structure: each module a cohesive, independently testable unit.

### Browser runtime

`browser/runtime.mjs` is a self-contained JavaScript runtime that provides JavaScript implementations of all Vera host bindings. It works with any core Vera `.wasm` module the same compiler release built: the default and browser targets share one import and export ABI, so no code generation is needed. A module from another release may not match it (one built before #1719 has no `vera.gc_push` export), so recompile an older module before running it with this runtime. The `--target wasi-p2` component is a different format with its own host.

**Dynamic import introspection:** Instead of generating per-program glue code, the runtime uses `WebAssembly.Module.imports(module)` at initialization to discover which host functions the module actually needs, then builds the import object dynamically. Every import is then held to the runtime's roster of the registry's rows, which `scripts/render_lists.py` renders from `HOST_IMPORTS`: an import no row declares, or one the runtime does not bind, is refused naming the row.

**Browser adaptations:** IO operations have browser-appropriate implementations. `IO.print` captures its bytes in a buffer (read as text by `getStdout()`). `IO.read_stdin_byte`, over which the module defines `IO.read_line`, reads the next byte of the input it is given (lines, or raw bytes) or of a line `prompt()` returns. File IO returns `Result.Err("File I/O not available in browser")`. `IO.exit` records its code, which `getExitCode()` returns, and the module's own `unreachable` ends the program, as under wasmtime (spec §11.8.5). `Inference.complete` returns `Result.Err(...)` with an explanation: embedding API keys in client-side JavaScript exposes them in page source and network requests; the recommended pattern is a server-side proxy called via the `Http` effect.

**GC reachability discipline (JS host side):** JS host functions that allocate multiple WASM heap blocks and hold intermediates in JS locals must root those intermediates on the shadow stack; otherwise EAGER_GC (and, under pressure, normal GC) reclaims them mid-walk. The runtime exports two helpers: `gcShadowPush(ptr)` calls the module's own push, the `vera.gc_push` export (#1719; throws if `vera.gc_sp` / `vera.gc_push` are not exported, since every module this release builds with an allocating host import has them, so the module and the runtime disagree on the ABI: it was built by another compiler release and must be recompiled), and `gcGuard(fn)` saves `$gc_sp` at entry and restores it on exit (success or exception). This is the browser parallel of the CLI-side `_ShadowGuard` context manager. `gcRooted(ptr, fn)` puts the two together, and is what a builder of several blocks calls: it holds `ptr`, a block just allocated, while `fn` allocates the block that will point to it.

**Parity enforcement:** `tests/test_browser.py` runs the examples the browser target can execute through both Python/wasmtime and Node.js with the JavaScript runtime, and compares them. The examples are two explicit lists in that file (`EXAMPLES_WITH_MAIN`, `FUNCTION_CALL_EXAMPLES`), not the whole `examples/` directory, since an example that reads stdin interactively, uses a refused host family (file IO, `DB`), or does not compile standalone cannot be compared. The examples exporting `main` are compared on stdout; the ones reached as exported functions are called with fixed arguments and compared on the returned value. Batteries over `Map` and `Set`, which are the module's own code, compare stdout.  `json_parse` and `json_stringify` are the module's own code too (`library/json.vera`), held to spec §9.7.1 on all three runtimes by `tests/test_json_in_module_1731.py`, and so are the five Markdown functions (`library/markdown.vera`), held to spec §9.7.3 by `tests/test_markdown_in_module_1731.py`: each cell's tree and rendering compared with an oracle written from the specification (`tests/md_spec_oracle.py`), every built tree's rendering parsed back, and the depth past which the call stack ends a run measured on each runtime.  The HTML functions are the module's own code as well (`library/html.vera`), held to spec §9.7.4 on all three runtimes by `tests/test_html_in_module_1731.py` (the readers) and `tests/test_html_parse_in_module_1731.py` (`html_parse`, and the round trip through `html_to_string`) against an oracle written from the specification (`tests/html_spec_oracle.py`), and the `decimal_*` functions (`library/decimal.vera`), held to spec §9.7.2 on all three by `tests/test_decimal_in_module_1731.py` against `tests/decimal_spec_oracle.py`, and the `regex_*` functions (`library/regex.vera`), held to spec §9.6.20 on all three by `tests/test_regex_in_module_1731.py` against `tests/regex_spec_oracle.py`.

The browser stubs are covered in two ways. `IO.read_file` and `IO.write_file` are the module's own, over `IO.read_bytes` and `IO.write_bytes`, which the browser refuses; `tests/test_browser.py` asserts the refusal in Node, and `tests/test_file_bytes_1731.py` asserts, on the native host and under WASI, the string each content makes against Python's strict decoder. `IO.read_char` is exercised in Node alone: the module links and the stub's `Err` arm returns `0`, with no native run to compare against. `Inference` and `DB` return `Err` from every browser operation; that is a deliberate platform boundary, since the credentials they need would be readable from page source. The `browser-parity` pre-commit hook runs these tests on a change to the browser runtime or `codegen/api.py`, and CI runs them on every pull request.

`browser/emit.py` provides `emit_browser_bundle()` for the `vera compile --target browser` CLI command, which produces a ready-to-serve directory (module.wasm + runtime.mjs + index.html).

### Runtime contracts

The code generator does **not** consult the verifier: `vera compile` emits the module, with its contract guards, whether or not `vera verify` ever ran. Tier classification is `vera verify`'s *reporting*, not a codegen input:
- **Trivial (`requires(true)`, `ensures(true)`):** omitted, recognised syntactically, since there is nothing to check
- **Every other clause code generation can lower:** compiled as a runtime assertion using an `unreachable` trap, whether Z3 proved it (Tier 1) or deferred it (Tier 3)
- **A clause it cannot lower** (every non-trivial `ensures` on a function that returns a `String` or an `Array`, including one that reads only the parameters): no check; where the verifier does not prove it either, `vera verify` discloses it (`E543`)

A Tier 1 guard provably never fires, and spec §11.8 keeps it as a backstop: a false Tier 1 surfaces as a runtime trap rather than a wrong answer.  A clause with no guard has no backstop, so a false Tier 1 of an `ensures` on a function that returns a `String` or an `Array` is checked by nothing.

`vera verify` compiles the program in process and joins the verifier's records with the checks the module holds (`reconcile.py`): a record claiming a runtime check that no emitted check answers is an E541 error, and an emitted check no record accounts for is a W004 warning.  `--no-reconcile` skips the join.  `tests/test_reconciliation.py` runs the same join over the corpus in CI, and `scripts/check_reconciliation.py` locally, with the known mismatches allowlisted by their open issues.

Preconditions are checked at function entry. Postconditions store the return value in a temporary local, check the condition, and trap or return.

**Informative violation messages:** Before each `unreachable`, the codegen emits a call to the `vera.contract_fail` host import with a pre-interned message string describing which contract failed (function name, contract kind, expression text). The host callback stores the message; when the trap is caught, `execute()` raises a `WasmTrapError` (a `RuntimeError`) with the stored message instead of a raw WASM trap. `format_expr()` and `format_fn_signature()` in `ast.py` reconstruct source text from AST nodes for the message.  A check's message names its line (`OperatorsMixin._at_line`), except in a library function's body, where it names the library function, or says `(in the library)` in a function in the library's reserved namespace: a line of the library's source is no line of the user's file (spec §11.8.5, §9.1.2).  Every other named check calls `vera.trap(kind, ptr, len)` the same way (its kind as a code from `vera/trap_registry.py`'s `TRAP_KINDS`, and its own message where it has one), through the single emission path `WasmContext._emit_trap`, which also raises the import's flag and records the check in `CompileResult.emitted_checks`.  An export whose effect row declares `Exn<T>` is exported through a boundary (`FunctionCompilationMixin._exn_boundary`) that catches an exception leaving it and signals `uncaught_exception` with its type and the value thrown.  Every `unreachable` emitted without a signal is on that module's `INTERNAL_TRAPS` roster, from which the generic `unreachable` Fix paragraph is derived; `tests/test_named_traps_1479.py` scans the code-generation package to hold the two together.

### Memory management

The allocator and garbage collector are implemented entirely in WASM, with no host-side GC logic.

**Memory layout** (when the program allocates):

```text
[0, data_end)            String constants (data section)
[stack_base, +16K)       GC shadow stack's first chunk (4094 root slots)
[stack_base+16K, +80K)   GC mark worklist (16384 entries)
[stack_base+80K, +144K)  GC wrapper table's first 4096 entries (only with host-backed values)
[stack_base+80K or +144K, ...)  Heap (objects with 4-byte headers; the shadow stack's later chunks)
```

`stack_base` is `data_end` rounded up to a multiple of 16K, and never 0, which ends the shadow stack's chain of chunks (#1719).

The module declares the pages that hold everything below the heap, at least one (`initial_pages` in `assembly.py`, #2008): the data and the GC regions are written before the allocator first grows memory, so none of them may lie past the declared size.

**Allocator** (`$alloc` in `assembly.py`): Bump allocator with free-list overlay. Each allocation prepends a 4-byte header: bit 0 the mark, bit 1 the extendable flag, bits 3-31 the payload size rounded up to a word (`header_size` in `assembly.py` reads it, `vera/heap_layout.py` holds the layout). Allocation tries the free list (next fit: a search starts where the last one took a block or reached the end, `$gc_fl_prev`, which the sweep resets to the head, so between collections the searches pass each free block at most once, #2016), then bump; on OOM it first searches the list from the head up to where that search started, so no free block is passed over, then triggers GC and the growth rule (`$gc_grow_heap`: memory grows until the heap's free space is at least the bytes the sweep kept, `$gc_live`, never past `HEAP_CEILING`; a refused growth is dropped; spec §12.5.4), and falls back to growth by the pages the request lacks. Every bump and every growth keeps room above the heap for the collector's mark bitmap (`$gc_heap_need`, a 64th of the heap), so a collection never grows memory, and `$alloc` raises `heap_exhausted` only after its collection has finished, never from inside one: it collects or grows for a request only when no free block fits it, which costs at most one more pass of the list each time memory runs out. A reused block is split (`$alloc_take`, #2016): the request keeps the front, its header says the size asked for, and the rest of the block's span becomes a free block of its own in the node's place on the free list, so a reused block is never more than the 7 bytes of alignment slack longer than the request. Every block is handed out zero past its header (spec §12.5.2), so a word a builder leaves unwritten never names an earlier block: `$alloc_with`'s one exit clears the span (`_CLEAR_SPAN`), reused or bumped, and no other code clears for it. A free block's header states its whole payload, its span less the header, so the fit test (`header.size >= size`) holds exactly when the request's span fits the block's; a block handed out has the size its request asked for in its header, so no load of the mark scan starts at or past the request's end (the last word loaded can take up to 3 bytes of the alignment slack past it, as for a bump allocation).

**Copy and extend** (`$copy` and `$extend` in `assembly.py`; `copy_bytes` and `extend_value` in `helpers.py`): every run of bytes a built-in or the runtime copies unchanged goes through `$copy`, the module's one `memory.copy` (a built-in that transforms bytes as it writes them, such as a reversal or an encoding, writes them itself). `string_concat`, `array_append`, `array_concat` and `string_pad_end` build their result through `$extend(p, n, k)`, which extends the value at `p` in place when `p` is an extendable block whose used length (its last word) is `n` and whose capacity holds `n + k`, and otherwise copies into a new extendable block, with twice the room when `p` was the newest value of a full one and the grown block, bumped from `$heap_ptr`, ends below the heap's ceiling. The used length is the longest value any holder of `p` has, so the in-place write lands on bytes no value reads; spec §12.5.2 gives the proof. The mark scan reads only the words wholly inside an extendable block's used length (`_scan_extent`, for the drain and the rescan alike).

**Garbage collector** (`$gc_collect` in `assembly.py`): Conservative mark-sweep:
1. **Clear**: walk the heap along the allocation chain from `$gc_heap_start` to `$heap_ptr`, clearing every mark bit and recording each object's base address in a transient bitmap, one bit per 8-byte granule, laid out just above `$heap_ptr`, then walk the free list and clear the bit of each block on it (`$gc_clear_base`), so the mark phase never marks a free block, which keeps its old payload behind the free-list link
2. **Mark**: seed the worklist from the shadow stack, then drain it: pop an object, skip it if it is marked, mark it, and scan every i32-aligned word of its payload, the scan bounded by `$heap_ptr`. A word is pushed when it lies in the heap, is aligned as a payload address and is recorded in the bitmap as an object base, so the scan needs no type descriptors and the mark store writes only through a real object header. The worklist's 16384 entries bound the collector's memory, not the heap it marks: a push that finds the worklist full is dropped and the object being scanned recorded as dirty, the lowest dirty object with the word its push was dropped at and the highest held in the globals `$gc_rs_lo`, `$gc_rs_off` and `$gc_rs_hi`. Once the worklist empties, that range is walked along the allocation chain and each marked object in it scanned again, until a drain drops nothing. A walk that fills the worklist stops there, and the object and word it stopped at become the resume point, held in `$gc_rs_stop` and `$gc_rs_stop_off`: a walk resumes the object it stopped in at that word. A drop recorded below that object lowers the range's bottom but not the resume point, and `$gc_rs_below` holds the highest such drop. Below the resume object only those drops are dirty, so a walk scans from the range's bottom up to `$gc_rs_below` and jumps from there to the resume object; a walk that reaches its range's end clears all three. The shadow stack has no size of its own (#1719), so the seed may meet more roots than the worklist has entries: `$gc_seed` marks a root it has no room for where it is and records it dirty from its first word (`$gc_note_drop`), and the rescan scans it. Before seeding, the mark phase marks the heap block of each chunk on the stack's chain without scanning it, so the sweep keeps every chunk and their slots above `$gc_sp` keep nothing alive; the seed reads every slot of each chunk before the one `$gc_sp` is in, and that chunk's slots below `$gc_sp`
3. **Wrapper table**, only with host-backed values: mark the table's heap block, if it has grown into one, without scanning it; release the host handle of each unmarked wrapper and compact the table. The table starts in the layout's region; `$register_wrapper` collects when it is full and, when the survivors fill more than half of it, moves it to a heap block twice its size (#1719), so it holds as many live wrappers as the heap does. An entry holds the wrapper's header address and its handle with bit 31 set, so no word of it is a payload address the mark phase would follow
4. **Sweep**: walk the heap again, linking unmarked objects into the free list; a run of adjacent unmarked blocks becomes one free block (#2016) whose header states the run's whole payload, a lone block's too, so split-off pieces join their freed neighbours, and the list is in address order, and `$alloc`'s searches start again at its head

**Shadow stack** (`gc_shadow_push` in `helpers.py`): WASM has no stack scanning, so the compiler pushes live heap pointers explicitly. The collector's only other roots are the globals of the `State<T>` cells that hold heap pointers, which `_emit_gc_collect` reads where it seeds the worklist (`StateCell.pointer` in `helpers.py`). The stack is a chain of chunks of `GC_STACK_CHUNK` bytes (16K), each aligned to its size, its 8-byte header holding the next chunk and the heap block that holds it (#1719). A push tests `$gc_sp`'s offset in its chunk before it stores; at a chunk's end it calls `$gc_push_slow` (`_emit_shadow_push` in `assembly.py`), which moves into the next chunk, allocating and linking one when none is linked yet; a push never collects (it allocates the chunk through `$alloc_with` with its `collect` argument 0, where `$alloc` passes 1, so no module state is left set if the allocation traps), so a run of pushes needs no root for the values it has not pushed yet, the arguments a `return_call` passes among them. Chunks are never freed, so a saved `$gc_sp` stays valid, and a pop restores a saved `$gc_sp`, never subtracts. `$gc_push`, which the module exports as `vera.gc_push`, is built from the same emitter: `$register_wrapper` inlines `gc_shadow_push` as compiled code does, and the hosts (`_ShadowGuard`, `gcShadowPush`) and the WASI adapter call the export, and a slot whose address a lowering keeps is read after its push (`gc_shadow_push_slot`). `_compile_fn` in `functions.py` emits a prologue (save `$gc_sp`, push pointer params) and epilogue (save return, restore `$gc_sp`, push return back). Allocation sites in `data.py`, `closures.py`, and `calls.py` push newly allocated pointers after each `call $alloc`. Every expression applies that same save/restore/re-root discipline to its own extent (`_scope_shadow_roots` in `wasm/context.py`, from `translate_expr()`), so an expression's temporary roots, a `match` arm's among them, are reclaimed when it produces its value rather than at frame exit; the shadow stack roots ADDRESSES, so a copy of a pointer the producer already rooted is not pushed again. A recursion holds as many roots as the heap has room for chunks; it stops as `stack_exhausted` when the engine's call stack runs out, or `heap_exhausted` when memory does.

**Zero overhead:** The GC infrastructure (globals, shadow stack, worklist, `$gc_collect`) is only emitted when `needs_alloc` is True. Programs that perform no heap allocation have no GC overhead.

## Error System

**File:** `errors.py`

```text
VeraError (exception hierarchy)
├── ParseError       ← raised, stops pipeline
├── TransformError   ← raised, stops pipeline
├── TypeError        ← accumulated as Diagnostic, never raised
└── VerifyError      ← accumulated as Diagnostic, never raised
```

Every diagnostic includes eight fields designed for a model to read, and a Tier 3 fallback warning also has a ninth, `tier`, set to 3:

![The Diagnostic record: description, location, source line, rationale, fix, spec_ref, severity and a stable error code, plus a tier on the Tier 3 fallback warnings.](../assets/diagrams/diagnostic-card.svg)

<details>
<summary>Text version</summary>

```text
┌──────────────────────────────────────────────────────┐
│  Diagnostic                                          │
│                                                      │
│  description   "what went wrong" (plain English)     │
│  location      file, line, column                    │
│  source_line   the offending line of code            │
│  rationale     which language rule was violated      │
│  fix           concrete corrected code               │
│  spec_ref      "Chapter X, Section Y.Z"              │
│  severity      "error" or "warning"                  │
│  error_code    stable identifier ("E130", "E200")    │
│  tier          3 on a Tier 3 fallback warning        │
└──────────────────────────────────────────────────────┘
scripts/check_diagnostic_fields.py fails an error that lacks a rationale,
a fix or a resolvable spec_ref (a warning needs no fix).
```

</details>

`Diagnostic.format()` produces the multi-section natural language output shown in the root README's "Errors are instructions" section. The CLI writes it to stderr, and an agent passes it back to the model that wrote the code as corrective context.

**Parse error patterns:** `diagnose_lark_error()` in `parser.py` maps common Lark exception patterns to specific diagnostics. It checks expected token sets to distinguish "missing contract block" from "missing effects clause" from "malformed slot reference", producing targeted fix suggestions for each.

**Where a diagnostic is, and what it quotes:** every location and the source line it quotes are built together by `errors.locate` (a line and a column) or `errors.locate_at` (a span, a token, a Lark meta), passed to `Diagnostic` as `**locate(...)` (#1636).  A diagnostic with a position carries the line it names, quoted, built by the same call; one with no position (a refusal about the file as a whole, line 0) names its file, or nothing where it has none, and quotes nothing.  A runtime trap (`E800`) is placed at the declaration of the first function of the program's own its backtrace names, quoting it from that file's text (the program's, or the imported module's: `cli.trap_sources`); a trap that unwound through none of the program's functions has no position.  The transform holds neither the file nor the source: `parser.parse` carries both on the tree (`ORIGIN_ATTR`, beside the annotation labels), and `transform()` places a `TransformError` with them at its boundary.  A position inside a string literal is mapped from its offset in the literal's raw text (`transform._Literal.point`), counting the newlines before it.  A message that quotes an expression, a type or a declaration renders it from the node as `vera fmt` writes it (`formatter.format_expr_canonical`, `format_type_canonical`, `format_decl_canonical`); a fix that splices a replacement into the program's text slices it with `errors.span_bounds` / `span_text`.  `scripts/check_diagnostic_fields.py` refuses a location or a quote built anywhere else.

**A command's own refusals:** a refusal of the command line (a file not found, an option a command does not take, a function `--fn` cannot call, an output path that cannot be written, a source file that cannot be read, E900 to E913) and a program's trap while it runs (E800) are `Diagnostic`s too, each built by its function in `command_errors.py`: a command prints its `format()`, and under `--json` the envelope carries its `to_dict()`.  `scripts/check_diagnostic_fields.py` fails a diagnostic with no code, and one built by hand as a dict.

## Design Patterns

These patterns run through the codebase.

### 1. Frozen dataclasses

All AST nodes, type objects, and environment data structures are frozen dataclasses. Fields use tuples, not lists. Compiler phases never mutate their input; they produce new data or collect diagnostics. This prevents accidental state sharing between phases and keeps the data flow easy to follow.

### 2. Syntactic vs semantic type separation

`ast.TypeExpr` nodes represent what the programmer wrote. `types.Type` objects represent the resolved canonical form. The `_resolve_type()` method in the checker bridges them. This distinction is what makes **head opacity** expressible: `@PosInt.0` matches `PosInt` bindings syntactically, while `PosInt` resolves to `Int` semantically for type compatibility. The bridge is crossed *within* a single slot name too: a name's head stays syntactic while its type arguments are resolved and rendered from the semantic side ([spec §3.8.1](../spec/03-slot-references.md)), which is why one renderer owns both halves (Design Pattern 8).

### 3. Error accumulation

The type checker and verifier never stop at the first error. All diagnostics are collected and returned at once. `UnknownType` propagates silently through expressions to prevent cascading, so one wrong type does not generate ten downstream errors. A model revising its code gets all its feedback in a single pass.

### 4. Tiered verification with graceful degradation

`SmtContext.translate_expr()` gives a stand-in of the checked type for a construct it has no term for, and returns `None` for one with no sort. The verifier reads an undecided refutation, or `None`, as "Tier 3: warn and assume runtime check". An untranslatable CONTRACT therefore never fails verification: a predicate Z3 cannot prove gets a warning and a runtime guard, not an error. That is a statement about the SMT translation, not a guarantee that verification accepts every program that type-checks. As the SMT translation grows (Tier 2, quantifiers), constructs move from Tier 3 to Tier 1.

The same pattern applies to code generation: `WasmContext.translate_expr()` returns `None` for an unsupported expression, and the code generator skips that function with a diagnostic.

### 5. Lark Transformer bottom-up

Methods in `transform.py` are named after grammar rules and receive already-transformed children. Sentinel types (`_ForallVars`, `_Signature`, `_TypeParams`, `_WhereFns`) carry intermediate results between grammar rules during transformation but are never part of the exported AST. The `__default__()` method catches any unhandled grammar rule and raises `TransformError`.

### 6. Effect row infrastructure

The type system includes open effect rows (`row_var` field in `ConcreteEffectRow`) for row polymorphism (`forall<E> fn(...) effects(<E>)`). Effect checking enforces subeffecting (Spec Section 7.8): `effects(pure) <: effects(<IO>) <: effects(<IO, State<Int>>)`. A function can only be called from a context whose effect row contains all of the callee's effects (`is_effect_subtype` in `types.py`, call-site check in `checker/calls.py`, error code E125). Handlers discharge their declared effect by temporarily adding it to the context. An effect operation is held to the row in force as a call is (E125, `_check_op_call`), and a closure's body is checked under the closure's own row. Row variable unification for `forall<E>` polymorphism is permissive; full row-variable unification is not implemented. A row variable stands in a function type's row only: code generation lowers no function whose own row names one, and `vera.lowering` rule 6 refuses that row at check (E340).

### 7. De Bruijn indices and monomorphization

Monomorphization runs once, after a clean check (`typed.py`).  The checker records every generic call's type arguments by the call's identity, each the type its arguments fix (a position an argument's type leaves open is a hole the arguments beside it fill, and the phantom `Bool` where nothing does); the instances a program needs are derived from those records once, transitively through each instance's own generic calls, and judged there (an ability constraint, a cell, a payload, a handler's declared state, a `Map` or `Set` component), at the call that chooses the type arguments; each clone is built once and typed by its substitution, and the verifier and code generation read the same clones.  A generic call keeps its generic's name in the AST: the typed program maps each call node to the instance it calls (`TypedProgram.call_targets`), because the verifier verifies a clone under its generic's name, whose recursion, `decreases` measure, aggregation and messages are the generic's.  The program is linked once, from the binding the check bound and the prelude declarations it typed, so the nodes the checker typed are the nodes both consumers read.  Every node of every clone has an identity of its own (`ast.Node.node_id`, renumbered per clone), so a table keyed by it tells a clone's node from its template's and from another clone's, where a span cannot.

De Bruijn slot references and generic monomorphization interact. When type-variable substitution merges separate slot namespaces (distinct variables collapsing to one concrete type, `A→Int, B→Int`, or a variable's namespace merging with an already-concrete one, a body `let @Int` next to `@A.0` at `A=Int`), De Bruijn indices must be recomputed. The `_compute_scoped_reindex` walker in `monomorphize.py` resolves every `SlotRef` against the full binding scope at its reference site (parameters, `let`/destructuring bindings, match-arm binders, closure parameters, handler clauses, with contracts as a params-only scope, and every binder name rendered by `naming.slot_name` against the clone's **origin module** `AliasEnv`, narrowed by the `forall` variables in scope on each side of the recount) and computes its index in the collapsed namespace, so `@Array<Option<A>>.0` correctly becomes `@Array<Option<Int>>.1` even when the shift depends on bindings the parameter list alone cannot see. Without this, the monomorphized clone silently reads the wrong slot: a program that compiles, verifies and runs but produces wrong results (the clone is built once and both consumers read it, so verify and codegen agree on the wrong answer).

Code generation reads every node's type off the typed program (#1525): every type it lowers by is the checker's, a clone's node at its clone's type: `InferenceMixin._type_of` for a node (a pattern's is the type it matches, a written type's the type it resolves to), `_expr_width` for the WAT value it is held in, `_type_name_of` for the name its layout, conversion and equality are keyed by. A node code generation builds after the check (an interpolation's conversion, a desugared `compare`, a contract's guard) is typed where it is built (`_built`).  A new built-in or expression form needs no inference arm in `vera/wasm/`: the checker types it, and a read the table cannot answer is refused (E602), not guessed.  Whether a value narrows into a `@Nat` slot is the one rule `narrowing.nat_narrowing` states, read over the same types.  The verifier reads every type off it too: a declared type it reads (a parameter's, a return's, a `let`'s, a binder's, a field's, an operation's, a cell's, an alias's) is the type the checker resolved the type expression to (`ContractVerifier._written_type`, over `TypedProgram.semantic_type`), a generic instance's type arguments are its instance's, a construction's sort is its checked type's, and a parameter is named by the slot reference the source binds it to.  Outside `vera/checker/` and `vera/typed.py`, a function that maps a node to a type by dispatching on its class is one the class cell of `tests/test_typed_program_1525.py` names, with its reason: a deliberate exception (naming's slot names, which the check binds before any table exists, the clone substitution, and `vera fmt`'s rendering of a type expression as its source text) or one of code generation's seventeen readers of a written type that #1525 still lists.  The cell fails on any other, however the file imports `vera.ast` and whether it tests the class with `isinstance`, a `match` class pattern or a table keyed by `type(...)`.

### 8. One renderer for slot names

`naming.py` is the single answer to "what is the name of this type expression?", as a total pure function of an `AliasEnv`. A name minted one way and looked up another misses silently, and the miss reads as "not statically known": a dangling `E699`, a false Tier 1, a split `State` cell. Every subsystem that names a type therefore asks the one renderer.

**The rule is the checker's rendering**, because the binding table is keyed by it: a slot name's head is syntactic (`@PosInt` renders `PosInt`, never `Int`), its type arguments are fully resolved (`@Option<MyAlias>` renders `Option<Int>`), a refinement renders its base at top level and the elided `{@Int | ...}` form in argument position, a function type renders `Fn` at top level and its full `fn(...) effects(...)` spelling (effect row sorted) in argument position, and nothing is unnameable: an unresolvable expression renders `?`, matching the checker's `UnknownType`. `family_name` is the one deliberate divergence: a `State`/`Exn` family names a *cell*, not a spelling, so its head resolves too, and the resolution renders through `types.structural_type_key` rather than `pretty_type`, the same discriminating key the checker orders effect rows by, because `pretty_type`'s two elisions (a refinement's predicate, a type variable's built-in marker) would merge cells the checker keeps apart. What is left over is `family_fallback_name`, for a type expression with no cell to name at all (one resolving to a bare function type, or one that does not resolve); both are refused downstream before a cell exists, so naming them by spelling can only split what is already rejected.

**The environment is the other half of the contract, and getting it wrong fails just as silently.** An `AliasEnv` is module-scoped (spec §8.4.1), so every consumer renders against the env of the module that **declared** the enclosing function, narrowed by that function's `forall` variables (`slots.fn_slot_scope`; they shadow same-named module aliases): codegen through `_module_alias_scope`, the monomorphizer against each clone's origin module, the verifier from its own per-module registration, so an imported callee's contract is rendered in *its* namespace rather than the importer's. Rendering against a neighbouring module's namespace is the same failure as rendering with a different renderer.

Two derivations stay behind in `slots.py`, and both are about a type's **representation** rather than its name: `type_expr_slot_name` (the alias-opaque spelling the WASM width/erasure walks and the structural-`Eq` derivability oracle want) and `family_fallback_name` (the last-resort name for a family whose type expression resolves to none). `slots.py` is otherwise presentation (the tables `--explain-slots`, the LSP and the verifier read), plus two shared predicates the subsystems consult rather than restate: `fn_slot_scope`, the `forall`-narrowing scope helper the tester and the monomorphizer import so their slot scopes narrow exactly the way the checker's do, and `bare_call_denotes_user_fn`, which answers whether a bare effect-operation call site denotes a user declaration or the operation, for every such name, the built-in `get`, `put` and `throw` among them. The second exists for the same reason as the first: the checker resolves a user function first, and code generation's two op-registry sites and the monomorphizer's discovery must decide it the same way, or a `fn get` called under a `handle[State<T>]` would compile to the cell operation the checker never typed.

The proof that the two sides agree is a differential, not a unit test: `tests/test_slot_naming_differential.py` instruments the checker's naming entry points, sweeps the whole `.vera` corpus plus a targeted battery, and requires zero divergence between the module's answer and a test-local statement of the rule.

### 9. LLM-oriented diagnostics

Every diagnostic includes a description (what went wrong), rationale (which language rule), fix (corrected code) and spec reference; every diagnostic has a stable code, an `E` code for an error and a `W` code for a warning, and `vera errors` lists them. An agent passes the compiler's output back to the model as corrective context. See spec Chapter 0, Section 0.5 "Diagnostics as Instructions" for the philosophy.

### 10. Stable error code taxonomy

Every diagnostic has a unique code grouped by compiler phase, or, for E8xx and E9xx, by what refuses it:

| Range | Phase | Source |
|-------|-------|--------|
| E001–E008 | Parse | `errors.py` factory functions |
| E009 | Transform: string escapes | `transform.py` |
| E010 | Transform: unhandled rule | `transform.py` |
| E011–E015 | Resolve: module imports | `resolver.py` |
| E020, E021, E023 | Parse: malformed comments (lexical) | `lexical.py` scan + `errors.py` factory |
| E024 | Read: a source file that is not UTF-8 | `parser.py` `decode_source()` + `errors.py` factory |
| E030, E031 | Parse: `old()`/`new()` applied to an expression | `errors.py` factory |
| E032 | Parse: contract clause after the effects clause | `errors.py` factory |
| E040 | Transform: a pipe whose right operand is not a call | `transform.py` |
| E041 | Transform: a float literal whose nearest `Float64` is not finite | `transform.py` |
| E1xx | Type check: core + expressions | `checker/core.py`, `checker/expressions.py` |
| E2xx | Type check: calls | `checker/calls.py` |
| E3xx | Type check: control flow | `checker/control.py` |
| E5xx | Verification | `verifier.py` |
| E6xx | Codegen | `codegen/` |
| E7xx | Testing | `tester.py` |
| E8xx | Run: a program's own failure while it runs | `command_errors.py` |
| E9xx | Command: the command line's own refusals | `command_errors.py` |
| W001–W005 | Warnings: a typed hole and an eager `async` argument (check); an `assume` taken on trust and a check no record accounts for, or a join skipped (verify) | `checker/`, `verifier.py`, `reconcile.py` |

The `ERROR_CODES` dict in `errors.py` maps every code to a short description. Codes are stable across versions, so they can be used for programmatic filtering, suppression and documentation lookups. Formatted output shows the code in brackets: `[E130] Error at file.vera, line 5, column 3:`.

## Test Suite

Testing spans a **pytest suite** of compiler-internals unit tests, a **conformance suite** (programs in `tests/conformance/`, named by spec chapter and feature, validated against the spec) and **example programs** (end-to-end demos); [TESTING.md](../TESTING.md#overview) counts them. The conformance suite is the executable form of the specification; most programs target a single feature, though some (slot references, match, contracts) span several, and each serves as a minimal working example.

See **[TESTING.md](../TESTING.md)** for the testing reference: the test file table, conformance suite details, compiler code coverage, language feature coverage, helper conventions, validation scripts, CI pipeline, and guidelines for adding tests.

## Current Limitations

What the compiler cannot do yet, and the issue that tracks each limitation.

<!-- render_lists:begin limitations -->
| Limitation | Why | Planned |
|-----------|-----|---------|
| **No effect row variable unification** | Subeffecting implemented; a `forall<E>` row variable refused in a function's own row (`E340`) and permissive in a function type's (full row-variable unification not implemented) | [#294](https://github.com/aallan/vera/issues/294) |
| **No incremental compilation** | Full file processed from scratch each time | [#56](https://github.com/aallan/vera/issues/56) |
| **No REPL** | No interactive evaluation; all code must be written to files | [#224](https://github.com/aallan/vera/issues/224) |
| **No date/time, crypto, CSV** | The standard library covers strings, collections, JSON, Markdown, HTML, regular expressions, URLs, Base64 and decimals, and none of these three | [#233](https://github.com/aallan/vera/issues/233), [#235](https://github.com/aallan/vera/issues/235), [#236](https://github.com/aallan/vera/issues/236) |
| **Http: GET/POST only** | No custom headers, no PUT/DELETE/PATCH, no status codes, no timeouts, no streaming, no cookies | [#351](https://github.com/aallan/vera/issues/351) |
| **Inference: no token/temperature controls**; **Inference: complete only**; **No float array host-alloc**; **Inference: no user handlers** | `max_tokens` hardcoded to 1024 for Anthropic; no temperature override; No `embed` (vector embeddings), no streaming, no system prompt; `embed` blocked on the float array host-alloc infrastructure; Host functions cannot return `Array<Float64>`; `_alloc_result_ok_float_array` helper not implemented; `handle[Inference]` blocks not supported; host-backed only | [#370](https://github.com/aallan/vera/issues/370) |
| **Partial WASI support** | The `--target wasi-p2` routes IO/clocks/random through standard component interfaces and `--world server` serves `wasi:http`, but the surface is IO + Random only; Http and every other host family are rejected under wasi-p2, and the default `wasm` target uses ad-hoc `vera.*` host imports | [#853](https://github.com/aallan/vera/issues/853) |
| **No resource limits** | No built-in fuel, memory, or timeout controls for untrusted code | [#239](https://github.com/aallan/vera/issues/239) |
| **Browser target: `IO.sleep` freezes the tab**; **Browser target: ANSI escapes render as literal text** | Busy-waits the main thread instead of yielding to the event loop; the JSPI-based suspend/resume fix needs no language change; No escape-sequence interpretation in `runtime.mjs`; a minimal ANSI-subset interpreter closes it without a language change | [#603](https://github.com/aallan/vera/issues/603) |
<!-- render_lists:end limitations -->

## Extending the Compiler

Practical recipes for common extensions.

### New AST node

1. Add a frozen dataclass to `ast.py` under the appropriate category base (`Expr`, `Stmt`, etc.)
2. Add a grammar rule to `grammar.lark`
3. Add a transformer method to `transform.py` with the same name as the grammar rule
4. The transformer method receives already-transformed children and returns the new node
5. **If you added a new `Expr` subclass**: every `vera.fold.dispatch` table refuses to be built until it has an arm for the class, so the import of every module that builds a `fold.dispatch` table fails, naming the table: give each table its arm.  The fold's traversal, scope walk and context walk reach the class's fields by construction.  See the section "Walker completeness: the fold" below.

### Walker completeness: the fold

A walker that handles N of the N+1 `Expr` subclasses lets the missing case fall through to a default (`None`, `False`, a no-op), and the enclosing function silently produces wrong output.  `vera/fold.py` takes the choice away.  Its traversal reads a node's fields, so no walk built on it can leave a child out, and its scope walk reads the binder positions from `binders.py`, so no walk built on it can leave a binding uncounted.  A pass whose work differs per class builds a `fold.dispatch` table, which refuses construction unless it names every class `vera/ast.py` declares, so a new class fails at import rather than falling through.  `tests/test_expr_fold.py` holds the four to the AST: every node class's children yielded once in order, every binder position resolved inside its extent only, a 30th `Expr` subclass refused by every table, and a context walk's step refused when it leaves a child out, adds one or reorders them.

A walk on the fold meets a node's children in the fold's order, a handler's state, body and clauses in that order, so what a walk does in order follows it: code generation's handler walk names the first `State` cell it refuses in the order it meets the handlers, and, where it refuses none, the first `Exn` payload.  The functions that still test an expression's class by hand are counted by `scripts/scorecard.py`'s `expr_dispatchers`.

### New semantic type

1. Add a `Type` subclass to `types.py`
2. Update `is_subtype()`, `types_equal()`, `substitute()`, and `pretty_type()` in `types.py`
3. Update `_resolve_type()` in `checker/resolution.py` to handle the new `TypeExpr` → `Type` mapping

### New built-in function or effect

A built-in function is one record in `BUILTINS` in `builtins.py`: its signature, its `since`, and its lowering, which is one of two.  No built-in function is computed by a host (#1731).

- **In place** (`Inline`): the emitter, a method of one of the `wasm/calls_*.py` mixins, named in the record with the argument convention it takes (`Binding`).
- **As a Vera body** (`Prelude`): the declaration, in the library's source (`library/*.vera`), and its `since` in `LIBRARY_SINCE`; no record is written.  A function `io_op` in `io.vera`, or `random_op` in `random.vera`, is not a built-in but the definition of the effect operation `IO.op` or `Random.random_op` (`prelude.library_operations()`), whose `requires` a call of the operation owes (`builtin_domains.contract_owed`): `TypeEnv` takes the operation's signature from it, `typed.py` reaches it from a qualified call, and `_translate_qualified_call` calls it, so no host implements the operation.  A top-level function named `vera_...` is not a built-in either: it is the library's own, shared by its built-ins, reached, verified and compiled as any library function is, and E154 refuses it to a program (`prelude.in_library_namespace()`, spec §9.1.2); `builtins.listed_builtins()` leaves a registry row under the prefix out of `vera builtins`, the site count and the rendered tables.  `prelude.library_builtins()` builds the record from the declaration (its name, signature and effect row; the verifier and code generation read its contract from the declaration itself), and refuses to build when `LIBRARY_SINCE`'s keys are not exactly the library's built-ins (`prelude._is_builtin`), so an entry for an operation's definition or for a `vera_` function makes it raise.  A module holds the body only when the program reaches it (`TypedProgram.library`).

An effect operation is implemented by the hosts: it has a row in `HOST_IMPORTS`, which the module declares, and its implementation in each host that binds the row's family, `runtime/<family>.py` and `browser/runtime.mjs`.  A new family also needs its `HostFamily` in `HOST_FAMILIES` and its binder in `codegen/api.py`'s `HOST_BINDERS`; code generation records every import a module's emitted code calls in one set, `_host_imports_used`, each emitter adding the ones it calls, which `_declare_host_imports` groups by each row's family, and each row's `wasi` names the WASI worlds whose component implements it.

```python
_fn("name", (STRING, NAT), STRING, since="0.2.4",
    lowering=Inline("_translate_name")),
```

`tests/test_builtin_registry.py` measures every record against the checker, its emitter and the hosts.

An effect operation the host implements is one operation in its effect's `EffectInfo` in `TypeEnv._register_builtins()`, which `vera effects --json` publishes, one `HostImport` row serving it, and its implementation in each host:

```python
self.effects["Name"] = EffectInfo(
    name="Name", type_params=...,
    operations={"op": OpInfo("op", param_types, return_type, "Name")},
)
```

### Extending SMT translation

Each `Expr` class's translation is its arm in `_SMT_ARMS`, the `fold.dispatch` table `SmtContext.translate_expr()` reads in `smt.py`: extend the class's arm, and give a new class one, without which the table refuses to build and the import of `vera.smt` fails, naming `translate_expr`. Return a Z3 expression for a supported construct. For anything else, return a stand-in of the checked type (`_stand_in`) or **`None`**: either makes the obligation Tier 3 rather than an error.

### Extending WASM compilation

Each `Expr` class's translation is its arm in `_TRANSLATE_ARMS`, the `fold.dispatch` table `WasmContext.translate_expr()` reads in `wasm/context.py` (an arm may delegate to the appropriate submodule): extend the class's arm, and give a new class one, without which the table refuses to build and the import of `vera.wasm.context` fails, naming `_translate_expr_unscoped`. Return a list of WAT instruction strings for a supported construct. **Return `None`** for anything that cannot be compiled: the function is skipped with a diagnostic rather than failing the compilation.

To add a new WASM type mapping, update `wasm_type()` in `wasm/helpers.py` and `_PRIMITIVE_WASM_TYPES` in `codegen/core.py`.

### New CLI command

1. Add a `cmd_*` function to `cli.py` following the existing pattern (try/except VeraError)
2. Wire it into `main()` dispatch
3. Update the `USAGE` string

## Dependencies

### Runtime

| Package | Version | Purpose |
|---------|---------|---------|
| `lark` | ≥1.3.1 | LALR(1) parser generator. Chosen for its Python-native implementation, deterministic parsing, and built-in Transformer pattern. |
| `z3-solver` | ≥4.15.5 | SMT solver for contract verification, supporting QF_LIA and Boolean logic. Does not ship `py.typed`; `pyproject.toml` has a mypy override for it. |
| `wasmtime` | ≥46.0.1 | WebAssembly runtime, used for WAT→WASM compilation and execution by `vera compile` and `vera run`. Does not ship complete type stubs; `pyproject.toml` has a mypy override for it. |

### Development

`pytest`, `pytest-cov`, `pytest-xdist` (testing), `mypy` (strict type checking), `ruff` (linting), `pre-commit` (commit hooks), `pip-licenses` (licence check); the `[dev]` extra also pulls in the `[lsp]` extra (`pygls`, `lsprotocol`).

---

**See also:** [Project README](../README.md) · [Language spec](../spec/) · [SKILL.md](../SKILL.md) · [CONTRIBUTING.md](../CONTRIBUTING.md) · [VeraBench](https://github.com/aallan/vera-bench)
