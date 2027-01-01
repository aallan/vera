# Chapter 0: Introduction and Philosophy

## 0.1 What Is Vera?

Vera is a statically typed, purely functional programming language that compiles to WebAssembly. It has algebraic effects, full contracts, and refinement types.

Vera is designed for large language models (LLMs) to write, not humans. Every design decision prioritises machine-verifiability over human ergonomics.

The name comes from the Latin *veritas* (truth). In Vera, verification is a first-class citizen, not an afterthought.

## 0.2 Design Goals

1. **Checkability over correctness.** The model does not need to produce correct code on the first attempt. It needs to produce code that can be mechanically checked. When the code is wrong, the compiler provides a precise, actionable signal (a type error, a contract violation with counterexample, an undeclared effect).

2. **Explicitness over convenience.** All state changes are declared, all effects are typed, and all function contracts are mandatory. There is no implicit behaviour for the model to infer or hallucinate.

3. **One canonical form.** Every construct has one preferred surface spelling: no style choices, no optional syntax, and no equivalent alternatives, unless an explicitly documented distinction changes typing or semantics. For a given parse, formatting is deterministic and idempotent; comments and blank-line placement influence the output.

4. **Structural references over names.** Bindings are referenced by type and positional index (`@T.n`), not by arbitrary names. This eliminates naming consistency errors, one of the most common failure modes when models generate code across large contexts.

5. **Contracts as the source of truth.** Every function declares what it requires and what it guarantees. The compiler verifies these contracts statically (via SMT solver) where the solver can decide them, and compiles every non-trivial contract it can express into a runtime check, whatever the solver decided. The contract is the specification; the implementation must satisfy it.

6. **Constrained expressiveness.** The space of valid programs is small by design. Refinement types, mandatory contracts, and the effect system combine to reject large classes of incorrect programs at compile time. Fewer valid programs means fewer opportunities for the model to be wrong.

## 0.3 Non-Goals

1. **Human ergonomics.** Vera's syntax will look alien to human programmers, and that is intended. The language is optimised for unambiguous machine emission, not for human readability or writability.

2. **Syntactic sugar.** There is no shorthand syntax, no operator overloading, no implicit conversions, and no default arguments. Every feature that introduces ambiguity or alternative representations is excluded.

3. **Backward compatibility.** Vera is a new language with no existing ecosystem. The specification may change freely between versions.

4. **Maximum performance.** The reference compiler prioritises correctness and spec compliance over optimisation.

5. **General-purpose systems programming.** Vera is not designed for writing operating systems, device drivers, or real-time software. It targets application-level logic where correctness matters more than bare-metal performance.

## 0.4 Prior Art

Vera draws on ideas from several existing languages and systems:

- **Eiffel**: The originator of Design by Contract. Eiffel introduced `require` and `ensure` as first-class language constructs. Vera's mandatory contract syntax is a direct descendant of this tradition.

- **Dafny** (Microsoft Research): Full functional verification with preconditions, postconditions, loop invariants, and termination measures. Vera's contract system is directly inspired by Dafny's approach, adapted for a language without loops.

- **F\*** (Microsoft Research): Refinement types, algebraic effects, and SMT-based verification in a single dependently-typed language. Vera draws on F\*'s combination of refinement types with effect tracking, simplified for an LLM-first context.

- **Koka** (Microsoft Research): Row-polymorphic algebraic effects. Vera's effect system follows Koka's model of declared effects with handlers and row polymorphism.

- **Liquid Haskell**: Refinement types where type predicates are restricted to a decidable logic fragment and checked via SMT solver. Vera's refinement type system uses this approach.

- **Idris**: Totality checking and termination proofs. Vera's `decreases` clauses and the goal of total-function verification draw on Idris's approach to ensuring programs terminate.

- **SPARK/Ada**: Industrial-strength contract-based verification. SPARK's philosophy of "if it compiles, it's correct" is a guiding principle for Vera.

- **bruijn**: A pure lambda calculus language using De Bruijn indices as surface syntax. Vera extends this concept to a typed, effectful language with type-namespaced indices (`@T.n`). See [`DE_BRUIJN.md`](../DE_BRUIJN.md) for the academic background and Vera-specific worked examples.

- **TLA+ / Alloy**: Formal specification languages. Vera's contracts serve a similar role; they are executable specifications that constrain what the implementation can do.

## 0.5 Diagnostics as Instructions

Vera's compiler does not produce diagnostics for humans. It produces **instructions for the model that wrote the code**.

Every diagnostic (parse errors, type errors, contract violations, effect mismatches, verification failures) MUST be a natural language explanation that tells the model what went wrong, why, and how to fix it. The diagnostic is a corrective action rather than a status report.

### 0.5.1 Diagnostic Structure

Every diagnostic MUST include:

1. **Diagnostic code and location.** A stable diagnostic code (an `E` code for an error, a `W` code for a warning; `vera errors` lists them), file path, line number, and column, with the offending source line quoted and the error position indicated. The error code provides a machine-readable identifier, but every code is always accompanied by a full natural language explanation; the code alone is never the message.
2. **Description.** A plain English explanation of the problem, written to tell the model what went wrong and how to fix it.
3. **Rationale.** Why this is an error, naming the language rule that was violated.
4. **Fix.** A concrete code example showing the corrected form, as a template the model can apply directly.
5. **Spec reference.** The specification chapter and section that defines the violated rule.

A code's range names the phase that reports it (Section 0.5.3), and two ranges name none. An `E8xx` code reports a program's own failure while it runs, such as a runtime trap. An `E9xx` code reports a refusal of the command line itself rather than of the program, such as a source file that does not exist. A command's own source file is **E900** when the operating system's error says no file is at its path (no such file, a component that is not a directory, a loop of symbolic links, a name too long), and **E913**, naming the error, when the file cannot be read or the system will not say whether it is there (the process may not read it, or may not enter a directory on its path). Neither is an internal compiler error.

No diagnostic places a problem in the standard library's source (Chapter 9, Section 9.1.2), whose lines are not lines of any file the program's author wrote.  A failure while the program runs inside a library function is placed at the program's own function whose call reached the library, and its message names the check that failed and where in the library it failed: a contract by its function's signature and clause, any other check by the library function's name in place of a line (Chapter 11, Section 11.8.5), except in a function in the library's reserved namespace, whose message Chapter 9, Section 9.1.2 gives.  A diagnostic about a library declaration at compile time names the synthetic file `<prelude>` and quotes the library's own line.

When a diagnostic prints an inferred type it could not fully determine, the unknown component renders as `?` (for example, `Array<?>` or `Map<String, ?>`). This is a rendering marker inside diagnostic text, not the typed-hole expression `?` (§4.17): a typed hole is source syntax the author writes, while the unknown marker appears only where inference lacked the information to name a concrete type.

### 0.5.2 Example

```text
[E001] Error at main.vera, line 2, column 1:

    {
    ^

  Function is missing its contract block. Every function in Vera must declare requires(), ensures(), and effects() clauses between the signature and the body.

  Vera requires all functions to have explicit contracts so that every function's behaviour is mechanically checkable.

  Fix:

    Add a contract block after the signature:

      private fn example(@Int -> @Int)
        requires(true)
        ensures(@Int.result >= 0)
        effects(pure)
      {
        ...
      }

  See: Chapter 5, Section 5.2 "Function Declaration Syntax"
```

### 0.5.3 Diagnostic Categories

Diagnostics occur at every phase of compilation:

| Phase | Examples |
|-------|----------|
| Parsing | Missing contracts, malformed `@T.n` references, unclosed blocks, invalid syntax |
| Type checking | Type mismatches, invalid refinement predicates, subtyping violations |
| Effect checking | Undeclared effects, missing handlers, effect row mismatches |
| Verification (Tier 1) | Contract violations with SMT counterexamples, explained in plain language |
| Verification (Tier 2) | Suggestions for lemmas or hints that would help the solver (not implemented) |
| Verification (Tier 3) | Runtime check insertion points, with explanation of what could not be proven |
| Reachability | Unreachable branches (when preconditions or types make a case impossible) |
| Call-site analysis | Arguments that cannot be proven to satisfy a callee's preconditions |

### 0.5.4 Design Rationale

The LLM-compiler interaction is a feedback loop. The model writes code; the compiler checks it; the model reads the diagnostics and revises. The quality of the diagnostics determines the speed of convergence.

Traditional compilers optimise diagnostics for human developers who understand the language and can infer fixes from terse messages. LLMs do not have this background knowledge reliably. They perform best when given explicit, complete instructions. The same principle that makes MCP tool descriptions effective applies here to compiler output.

A diagnostic that says `expected token '{'` is a puzzle. A diagnostic that says "Function X is missing its contract block. Add requires(), ensures(), and effects() between the signature and the body, like this: [example]" is an instruction, and Vera always produces instructions.

All diagnostic commands support a `--json` flag that produces machine-readable structured output. Each JSON diagnostic includes: the error code, severity, source location (file, line, column), the source line, a rationale explaining the cause, a fix suggestion with example code, and a spec reference. This output serves automated feedback loops where an agent reads the diagnostics, corrects the code, and re-checks, without parsing human-oriented prose.

### 0.5.5 Canonical Formatting

The `vera fmt` command enforces Design Goal 3 (one canonical form) by normalising source code to a single textual representation. Two programs with the same parse (comments and blank-line placement included, since both affect the formatted output) have identical `vera fmt` output, and formatting is idempotent: `fmt(fmt(p)) == fmt(p)`. This eliminates style variation as a source of ambiguity in LLM training and generation.

### 0.5.6 Contract-Driven Testing

The `vera test` command uses contracts as test specifications. For each function, the Z3 solver generates inputs satisfying the `requires` clause. The function is compiled to WASM and executed against these inputs, and the outputs are checked against the `ensures` clause. This validates that contracts and implementations agree without writing any test cases manually.

By default, a function whose contracts the verifier proves (Tier 1, Section 6.8) is reported as proved and is not executed. `vera test --distrust` executes it as well. Code generation emits a non-trivial contract's runtime check whatever its tier. A contract it cannot express has no check, and no trial can contradict its proof. A proved function is reported as not exercised, rather than run, for one of three reasons: the input generator has no input for it (a parameter type it does not encode, a precondition it cannot translate, or one that admits no input within its bounds); there is nothing to run (the program does not compile, or code generation dropped the function); or no check its run reaches can stand for an obligation the verifier proved (not a clause of its own, not an operation in its body, not the contract of a function it calls). Otherwise it is run, and it names the clauses no check stands for. A failing trial's trap tells the tester its kind and the function it fired in, not which of that function's checks fired, so the trial is judged by every check of that kind in that function. The one exception is the trial's own call. There the function's prologue checks (its `requires` clauses and the guards on its refined parameters) are set aside, because the arguments were generated to satisfy them. A trap that then leaves no check of its kind to judge by is reported as unattributed. When each stands for an obligation the verifier proved, the trial contradicts the proof. The function is reported refuted, with an E703 error naming the obligation and the arguments, and any `assume` (Section 6.2.6) the proof rests on; the error says the arguments violate that `assume` only where the tester has evaluated it on them. When each stands for an obligation the verifier did not prove, the failure is a finding about the program, reported as any failing trial is. When they are mixed, one stands for both a proved and an unproved obligation recorded at its site, or one stands for no recorded obligation, the failure is reported as unattributed rather than as either.

### 0.5.7 Formal Grammar

The grammar is defined in EBNF notation in Chapter 10 and implemented as a machine-readable Lark LALR(1) grammar (`grammar.lark`) that is shared between the specification and the reference compiler. This grammar can be used for constrained decoding, syntax highlighting, and third-party tool integration.

### 0.5.8 Machine-Readable Output (`--json`)

The compiler emits structured JSON diagnostics via the `--json` flag, supported on `vera check` (and its alias `vera typecheck`), `vera verify`, `vera test`, `vera compile`, `vera run`, `vera ast`, `vera builtins`, `vera effects` and `vera errors`, and refused by every other command. The JSON shape is a public API for downstream tooling (CI pipelines, IDE plugins, agent feedback loops), and the field set is governed by the following stability rules:

- **Fields MAY be added** in any release. Consumers MUST tolerate unknown fields.
- **Fields MUST NOT be removed or renamed** without a major version bump.
- **Field semantics MUST NOT change** without a major version bump. The numeric value of `summary.failed` means the same thing in every minor release.
- **The `ok` field is the canonical exit signal.** `ok == true` corresponds to exit code 0; `ok == false` corresponds to a non-zero exit. Downstream CI MUST gate on `ok` rather than parsing field-by-field. The exception is a command whose output on success is a listing, not a verdict: `vera builtins`, `vera effects` and `vera errors` read no program, and print `schema` and `items`, and `vera ast` prints the program's tree, so none of the four carries `ok` when it succeeds. For these the exit code is the signal, and a failure (a refused command line, or for `vera ast` a source that does not parse) is the envelope, with `ok` false.

Before version 1.0 a release MAY correct the encoding of a value a field carries, where the old encoding was a defect (a `Bool` reported as the `1` or `0` of the compiled representation), and the release's CHANGELOG lists the correction among its breaking changes; a field's name, its presence and what it means do not change this way.

The field sets are documented per-command in [`TESTING.md`](../TESTING.md#json-output-stability) and verified by the test suite; a regression that drops a documented field will fail at least one test. Reference implementations are responsible for keeping their JSON output aligned with the documented set; downstream tooling SHOULD read the documented fields and ignore unknown ones.

This is the same machine-readable / human-readable duality as the diagnostic format itself: `--json` is for tools, the default text output is for humans, and both are first-class.

## 0.6 Document Conventions

Throughout this specification:

- **MUST**, **MUST NOT**, **SHALL**, **SHALL NOT**: absolute requirements per RFC 2119.
- **SHOULD**, **SHOULD NOT**: recommended but not absolute.
- **MAY**: truly optional.
- Code examples are shown in `monospace`. All examples are normative: they represent the one canonical way to write the construct shown.
- Grammar rules use EBNF notation as defined in Chapter 10.
- The term "the compiler" refers to any conforming implementation of the Vera specification.

## 0.7 Specification Structure

| Chapter | Contents |
|---------|----------|
| 0 | Introduction and Philosophy (this chapter) |
| 1 | Lexical Structure |
| 2 | Types |
| 3 | Slot References |
| 4 | Expressions and Statements |
| 5 | Functions |
| 6 | Contracts |
| 7 | Effects |
| 8 | Modules |
| 9 | Standard Library |
| 10 | Formal Grammar |
| 11 | Compilation Model |
| 12 | Runtime and Execution |
| 13 | WASI Preview 2 Target |

## 0.8 Design Notes (Future Features)

The following features are planned for future versions. The table names the issue that tracks each one and the chapters its design will extend.

For features that have already shipped, see [HISTORY.md](https://github.com/aallan/vera/blob/main/HISTORY.md). For the full forward-looking roadmap, see [ROADMAP.md](https://github.com/aallan/vera/blob/main/ROADMAP.md).

| Feature | Issue | Specification |
|---------|-------|---------------|
| Timeout and cancellation effects | [#227](https://github.com/aallan/vera/issues/227) | Chapter 7, Chapter 9 |
| Date and time handling | [#233](https://github.com/aallan/vera/issues/233) | Chapter 9 |
