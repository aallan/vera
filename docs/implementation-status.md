<!-- GENERATED FILE: do not edit. -->
<!-- Source: scripts/build_site.py (build_impl_status). -->
<!-- Regenerate: python scripts/build_site.py -->

# Implementation Status

Vera's specification describes the language; the reference compiler implements most of it. Where the two stand apart, the chapter says so in a `Status:` callout, usually naming a gap and sometimes recording that a feature is implemented. This page collects every one of those callouts (9 across 5 chapters), so the boundary between what is shipped and what is specified is readable in one place.

Each entry keeps its chapter's wording, including the issue it cites. The specification remains the normative source; this page is an index into it.

## [spec/02-types.md](https://raw.githubusercontent.com/aallan/vera/main/spec/02-types.md)

### 2.4.1 ADT Invariants

**Status: Not implemented.** The `invariant(...)` clause on `data` declarations is specified here and does not work in the reference compiler. Every documented form fails with `[E130] no <DataName> bindings in scope`, because the slot environment for the invariant predicate is not wired up.  Tracked in [#686](https://github.com/aallan/vera/issues/686).  Refinement types (Section 2.6) are the working alternative for expressing constraints on data values.

## [spec/06-contracts.md](https://raw.githubusercontent.com/aallan/vera/main/spec/06-contracts.md)

### 6.2.3 Invariants (`invariant`)

**Status: Not implemented.** The `invariant(...)` clause on `data` declarations is specified here and does not work in the reference compiler. Every documented form fails with `[E130] no <DataName> bindings in scope`, because the slot environment for the invariant predicate is not wired up.  Tracked in [#686](https://github.com/aallan/vera/issues/686).  Refinement types (Chapter 2, Section 2.6) are the working alternative for expressing constraints on data values.

### 6.3.2 Additionally Allowed in Contracts (Tier 2)

**Status: Not implemented.** Tier 2 (Z3-guided) is specified here but not implemented in the reference compiler. Tracked in [#427](https://github.com/aallan/vera/issues/427). Contracts using these constructs fall to Tier 3 (runtime check).

### 6.6 Lemma Functions

**Status: Not implemented.** Lemma functions are part of Tier 2 verification ([#427](https://github.com/aallan/vera/issues/427)) and are not supported by the reference compiler.

## [spec/07-effects.md](https://raw.githubusercontent.com/aallan/vera/main/spec/07-effects.md)

### 7.5 Effect Handlers

**Status: Partially implemented.** Code generation compiles handlers only for `State<T>` and `Exn<E>`, and a handler for any other effect, a user-declared one included, is refused at check where it is written (E340). Handlers for the other effects are tracked in [#370](https://github.com/aallan/vera/issues/370).

## [spec/09-standard-library.md](https://raw.githubusercontent.com/aallan/vera/main/spec/09-standard-library.md)

### 9.5.3 Http

**Status: Implemented.** `Http.get` and `Http.post` are fully compilable and execute via host imports (Python `urllib` / a synchronous `XMLHttpRequest` in the browser). Returns `Result<String, String>`: `Ok` with the response body, `Err` with the error message. The conformance test `ch09_http` and the example `http.vera` exercise it.

### 9.6.19 similarity (Future)

**Status: Not implemented.** Requires `Inference.embed` (returning `Array<Float64>`), which is not implemented. `Inference.complete` is implemented ([#61](https://github.com/aallan/vera/issues/61)); `embed` is tracked separately ([#370](https://github.com/aallan/vera/issues/370)).

### 9.8 Abilities

**Status: Implemented.** Four built-in abilities (`Eq`, `Ord`, `Hash`, `Show`) are fully compilable, each for the types Section 9.8.1 lists. `Eq` derivation is **structural** ([#773](https://github.com/aallan/vera/issues/773)): a simple enum, or an ADT every field of which is itself `Eq` (an `Eq` primitive, `String` included and compared by content, or a nested `Eq` ADT, compared recursively, including recursive types), supports `Eq` automatically. Fields with no `Eq` semantics (`Array`, `Map`, host handles) make the ADT non-derivable. `Show` and `Hash` derive **structurally** for composite types too ([#911](https://github.com/aallan/vera/issues/911)): ADT, `Tuple`, `Option`, `Result`, and `Array`, recursing into each field/element by its own `show`/`hash` (see §9.8.2), including directly-recursive ADTs (`List<T>`, `Tree<T>`), which lower to a generated self-calling helper ([#924](https://github.com/aallan/vera/issues/924)). The built-in `Ordering` ADT (`Less`, `Equal`, `Greater`) is available for `Ord`'s `compare` operation.

## [spec/13-wasi.md](https://raw.githubusercontent.com/aallan/vera/main/spec/13-wasi.md)

### 13.1 Overview

**Status: Partially implemented.**  The target covers the **IO and Random host families** (Section 13.4).  It is not a blanket "WASI 0.2 compliant" mode: a program using any other host family (Http, Inference, DB, Async) is rejected with a diagnostic naming the unsupported family, never silently compiled against the core target instead.  A `State<T>` cell is a global of the module (Section 12.4.2) and needs no host, so a program with `State` runs in both worlds.  `Map` and `Set` are the module's own code (Section 9.4.3) and run in both worlds at every instance, and so are `json_parse` and `json_stringify` (Section 9.7.1), the regular expressions (Section 9.6.20), the `Decimal` functions (Section 9.7.2), the five Markdown functions (Section 9.7.3), the logarithms and trigonometric functions (Section 9.6.10) and the five HTML functions (Section 9.7.4).
