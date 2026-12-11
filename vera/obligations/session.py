"""Warm incremental verification session — the #222 daemon object.

A :class:`VerificationSession` owns one long-lived Z3 solver (inside a
:class:`~vera.smt.SmtContext`) and re-verifies full programs through it,
calling :meth:`SmtContext.reset` between functions instead of paying the
fresh-``z3.Solver()`` construction cost per function that the cold
:func:`vera.verifier.verify` path pays.

Phase A established the API and the warm re-verify-everything path.
Phase B adds the discharge cache behind that same API: each top-level
function's verification output (obligations and diagnostics) is
cached under an invalidation key covering everything its
verification reads (see :mod:`vera.obligations.cache` for the soundness
model), and functions whose key is unchanged replay their cached output
in declaration order instead of re-entering Z3.  The differential
oracle in ``tests/test_obligations.py`` pins replay == re-verify ==
cold on the full corpus.

Scope notes (matching the #222 plan):

- Single-file project model: imports resolve from disk via
  :class:`~vera.resolver.ModuleResolver` when *file* is given.  Buffer-
  aware resolution (unsaved editor buffers for imported modules) is a
  Phase C concern, wired in when the LSP document store exists.
- The session is not thread-safe — Z3 contexts are not thread-safe, so
  the LSP layer (Phase D) serialises all verification through a single
  session-owning worker.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from vera import ast
from vera.callgraph import CallGraph
from vera.errors import Diagnostic
from vera.obligations.cache import (
    DischargeCache,
    FnCacheEntry,
    fn_cache_key,
    TypeEnvironment,
    program_context_hash,
)
from vera.obligations.core import ProofObligation
from vera.parser import parse
from vera.resolver import ModuleResolver, ResolvedModule, own_module_path
from vera.smt import SmtContext, resolve_timeout_ms
from vera.transform import transform
from vera.verifier import (
    ContractVerifier,
    RefutationLedger,
    VerifySummary,
    disclosed_fn_names,
    summarize,
)


def resolve_document_imports(
    program: ast.Program, file: str,
) -> tuple[
    list[ResolvedModule], list[Diagnostic],
    dict[tuple[Path, tuple[str, ...]], Path],
]:
    """Resolve *program*'s imports from the directory *file* lives in.

    The one rule for rooting a document's resolver, shared by
    :meth:`VerificationSession.verify_source` and the language server's
    own check (`vera.lsp.features.analyze`), so the two passes resolve the
    same modules — see the comment at the call in ``verify_source`` for why
    a path-less document resolves none.  Returns the resolved modules, the
    resolver's diagnostics, and the imports whose file it found and could
    not read (:attr:`vera.resolver.ModuleResolver.unread`).
    """
    path = Path(file)
    parent = path.parent
    if (parent != Path(".") or path.is_file()) and parent.is_dir():
        resolver = ModuleResolver(_root=parent)
        resolved = resolver.resolve_imports(program, path)
        return resolved, list(resolver.errors), resolver.unread
    return [], [], {}


@dataclass
class SessionVerifyResult:
    """Outcome of one ``verify_source`` call.

    ``check_diagnostics`` holds parse/type-check output;
    ``verify_diagnostics`` holds the contract-verification output and is
    field-for-field comparable with ``vera.verifier.VerifyResult
    .diagnostics`` for the same source (the differential-oracle
    contract).  ``ok`` is False when any error-severity diagnostic is
    present in either list.
    """

    ok: bool
    check_diagnostics: list[Diagnostic] = field(default_factory=list)
    verify_diagnostics: list[Diagnostic] = field(default_factory=list)
    summary: VerifySummary = field(default_factory=VerifySummary)
    obligations: list[ProofObligation] = field(default_factory=list)

    @property
    def diagnostics(self) -> list[Diagnostic]:
        """All diagnostics in pipeline order (check first, then verify)."""
        return self.check_diagnostics + self.verify_diagnostics


@dataclass
class SessionRunStats:
    """Per-run cache observability (#222 Phase B).

    Additive diagnostics surface: lets tests assert the cache actually
    replayed (the differential oracle alone would pass trivially if
    every lookup missed) and gives the LSP layer a hit-rate signal.
    """

    replayed_fns: int = 0
    verified_fns: int = 0


class VerificationSession:
    """Long-lived warm-Z3 verification daemon (#222 Phase A).

    One ``SmtContext`` (one ``z3.Solver``) is created lazily on first
    use and reused for every subsequent verification; per-function and
    per-program state is cleared via ``reset()`` and explicit registry
    resync rather than reconstruction.
    """

    def __init__(self, timeout_ms: int | None = None) -> None:
        # #1350: same precedence as `verify()` — explicit, else env,
        # else the default — so the LSP's warm session and a cold CLI
        # run classify against the same budget.
        self._timeout_ms = resolve_timeout_ms(timeout_ms)
        self._smt: SmtContext | None = None
        # Phase B: per-function discharge cache (see cache.py for the
        # invalidation-key soundness model).
        self._cache = DischargeCache()
        # #1363 (PR review): functions this session has found disclosed.
        # Carried across runs so the warm path verifies under the same
        # set the cold path computes, and folded into the cache key so a
        # slice proved under a different set is never replayed.
        self._disclosed: frozenset[str] = frozenset()
        # #2013: the refutations of the fixpoint under way, one ledger per
        # `verify_source`, as the cold fixpoint keeps one per program.
        self._refutations = RefutationLedger()
        # Cached AST of the last successfully verified program.
        self.last_program: ast.Program | None = None
        # Cache observability for the most recent verify_source call.
        self.last_run_stats = SessionRunStats()

    def _acquire_smt(self) -> SmtContext:
        """Return the session's warm context, creating it on first use.

        Cross-*program* hygiene happens here: the ADT registry persists
        across functions of one program by design (reset() keeps it),
        but a new program may have removed or changed ADTs, so the
        registry is cleared before each program and repopulated by the
        verifier's per-function registration loop.  The function
        lookups are rebound per function by the verifier itself.

        #1208: the naming environment is in the same category as the lookups
        — this context is built before any program is known, so it starts on
        the empty env and the verifier rebinds ``_alias_env`` per function
        from the module it just registered.
        """
        if self._smt is None:
            self._smt = SmtContext(timeout_ms=self._timeout_ms)
        self._smt._adt_registry.clear()
        self._smt._ctor_to_adt.clear()
        return self._smt

    def verify_source(
        self,
        source: str,
        file: str | None = None,
        resolved_modules: list[ResolvedModule] | None = None,
    ) -> SessionVerifyResult:
        """Parse, type-check, and verify *source* on the warm session.

        The disclosed set belongs to ONE program's fixpoint, so it is cleared
        here rather than left to accumulate (#1363, PR review).  A session
        outlives the document it was created for — an editor verifies file
        after file on one — and a set carried forward demoted the NEXT
        program's contracts on the strength of the previous one's disclosures,
        against unrelated names, where cold (a fresh process each time) proves
        them at Tier 1.  Cleared at the ENTRY point specifically: the fixpoint
        below re-enters `_verify_source_fixpoint`, which must see the set the
        previous pass produced, and clearing there would not terminate.
        """
        self._disclosed = frozenset()
        self._refutations = RefutationLedger()
        return self._verify_source_fixpoint(source, file, resolved_modules)

    def _verify_source_fixpoint(
        self,
        source: str,
        file: str | None = None,
        resolved_modules: list[ResolvedModule] | None = None,
    ) -> SessionVerifyResult:
        """One pass, re-entered until the disclosed set stops growing.

        Mirrors the ``vera verify`` CLI pipeline (cmd_verify): imports
        are resolved from disk relative to *file* when given (and
        *resolved_modules* not supplied); type errors short-circuit
        verification exactly as the CLI does.  Parse and transform
        errors propagate as their usual exceptions (``ParseError`` /
        ``TransformError``) — the LSP layer maps those to diagnostics
        at the transport boundary (Phase D).
        """
        tree = parse(source, file=file)
        program = transform(tree)

        resolver_errors: list[Diagnostic] = []
        if resolved_modules is None and file is not None:
            # The resolver roots at the directory the DOCUMENT lives in, so
            # it may only be built when *file* names one (#1246 review).  A
            # path-less document — an `untitled:` buffer, a non-`file:` URI,
            # a degenerate `file:`/`file://`, the empty string — has no
            # directory component, and `Path("untitled:Untitled-1").parent`
            # is `.`: the process CWD.  The resolver then searched wherever
            # the language server happened to be started, and a document
            # that never had a path on disk pulled in whatever importable
            # module was lying there.  Returning such a document's URI
            # unchanged from `uri_to_path` does not fix this — `Path("file:")`
            # is just as directory-less as `Path("")` — so the rooting
            # decision belongs here, where every caller of this entry point
            # gets the same rule rather than one call site getting a
            # special case.
            #
            # `resolved_modules` stays empty in that case: a relative import
            # in a document with no location CANNOT meaningfully resolve, and
            # the E230 module-not-found errors then say exactly that.  The
            # directory must also EXIST — a `vscode-vfs://host/a.vera` parses
            # to the non-existent `vscode-vfs:/host` — so the "not found"
            # story comes from the import check rather than from a resolver
            # rooted at a phantom.
            # `.` is ambiguous: it is what `Path(file).parent` gives for a
            # path-less document AND for a genuine relative one
            # (`Path("entry.vera").parent`), whose directory really is the
            # CWD.  `is_file()` separates them — a relative document that
            # exists on disk keeps its siblings, which keying on the parent
            # alone had silently taken away (PR #1282 review).
            resolved_modules, resolver_errors, _ = resolve_document_imports(
                program, file)

        from vera.checker import typecheck_with_artifacts
        from vera.typed import build
        check_diags_raw, artifacts = typecheck_with_artifacts(
            program, source, file=file, resolved_modules=resolved_modules,
        )
        check_diags = resolver_errors + check_diags_raw
        if any(d.severity == "error" for d in check_diags):
            # Type errors: skip verification, matching cmd_verify.
            return SessionVerifyResult(
                ok=False, check_diagnostics=check_diags,
            )

        smt = self._acquire_smt()
        # #1679: the typed program the check derives, the verifier's one
        # input, as a cold `verify()` and every CLI path build it.
        verifier = ContractVerifier(
            build(program, resolved_modules or [], artifacts),
            source=source,
            file=file,
            timeout_ms=self._timeout_ms,
            shared_smt=smt,
        )
        # #1694: the program as the verifier verifies it, every declaration
        # under its link name; the slices below are its declarations.
        program = verifier.link(program)
        verifier.register_program(program)

        # Phase B incremental drive: walk declarations in order,
        # replaying cached output for functions whose invalidation key
        # is unchanged and re-verifying the rest.  Declaration order is
        # what the cold path produces, so interleaving replayed and
        # fresh slices in this order keeps the output stream identical.
        # Module keys are (module path, source digest) — deliberately
        # NOT repr(m): ResolvedModule carries an absolute file_path
        # (canonicalisation-sensitive across cwd/symlinks) and the full
        # parsed AST (expensive to repr, derived from source anyway).
        # The source digest covers every contract/signature change a
        # caller's verification could read.
        import hashlib as _hashlib

        context_hash = program_context_hash(
            program,
            self._timeout_ms,
            file,
            tuple(
                ".".join(m.path) + "\x1f"
                + _hashlib.sha256(m.source.encode("utf-8")).hexdigest()
                for m in (resolved_modules or [])
            ),
        )
        fn_map: dict[str, ast.FnDecl] = {
            tld.decl.name: tld.decl
            for tld in program.declarations
            if isinstance(tld.decl, ast.FnDecl)
        }
        # #1458: a type the declaration references is read by whoever
        # references it, and a NAMED one hides its refinement predicate
        # behind a declaration — so the closure needs to resolve type names
        # to see the functions those predicates call.  Both declaration
        # forms carry a predicate: an alias names its target, and a `data`
        # declaration's constructor fields are types read at construction
        # and at destructure.  The declaration TEXT is already covered by
        # the program context hash; what this reaches is a function the text
        # names, whose own contract can move while the text does not.
        type_defs: dict[str, tuple[ast.TypeExpr, ...]] = {}
        ctor_defs: dict[str, tuple[ast.TypeExpr, ...]] = {}
        op_defs: dict[tuple[str, str], tuple[ast.TypeExpr, ...]] = {}
        for tld in program.declarations:
            if isinstance(tld.decl, ast.TypeAliasDecl):
                type_defs[tld.decl.name] = (tld.decl.type_expr,)
            elif isinstance(tld.decl, ast.DataDecl):
                type_defs[tld.decl.name] = tuple(
                    field
                    for ctor in tld.decl.constructors
                    for field in (ctor.fields or ())
                )
                for ctor in tld.decl.constructors:
                    ctor_defs[ctor.name] = tuple(ctor.fields or ())
            elif isinstance(tld.decl, (ast.EffectDecl, ast.AbilityDecl)):
                # A `perform`-style qualified call reads the operation's
                # signature, and an EFFECT op's PARAMETER refinement is
                # discharged at the call site — that is the half a cell can
                # hold to account.  Two pieces here are deliberate
                # conservatism instead, each measured inert and each costing
                # one term rather than a branch that would go stale if the
                # measurement changed: an op's RETURN refinement is not
                # assumed (the result is `tier3` either way), and a call to
                # an ABILITY's op raises no obligation at all, so no cell
                # can red on the `AbilityDecl` arm (#1458 review).
                for op in tld.decl.operations:
                    op_defs[(tld.decl.name, op.name)] = (
                        *op.param_types, op.return_type)
        # #1558: the path that names this file in a qualified call, derived
        # once and read by every part of the key that follows a call — the
        # interface closure below and the cycle key's call graph — so a call
        # by it is followed wherever the bare call is, and by the one answer
        # the verifier reads too.
        own_path = own_module_path(program, None, resolved_modules or [])
        env = TypeEnvironment(
            types=type_defs, constructors=ctor_defs, effect_ops=op_defs,
            own_path=own_path)

        # #1363 (PR review): the warm path must run under the same disclosed
        # set the cold path computes, or it proves at Tier 1 from facts cold
        # withholds — a warm/cold divergence in the generous direction.
        verifier._disclosed_fns = self._disclosed
        # #1480: every refinement predicate the program declares, discharged
        # once, first — exactly where the cold `_verify_all_declarations`
        # runs it, so the two streams agree in order as well as content.  Not
        # cached per function: it belongs to no function's slice, and a
        # predicate's callee can change while the declaration text does not.
        verifier._verify_refinement_declarations(program)
        stats = SessionRunStats()
        out_diags: list[Diagnostic] = list(verifier.errors)
        out_obls: list[ProofObligation] = list(verifier.obligations)

        # #1520: a `decreases` verdict reads the calls that stay on the
        # declaration's call cycle, and which calls those are depends on
        # OTHER declarations' bodies — a body edit elsewhere can close or
        # open a cycle through this one without touching anything
        # `fn_cache_key` digests.  The cycle's membership goes in the key.
        call_graph = CallGraph(
            (tld.decl for tld in program.declarations),
            # #1558: the verifier's graph draws a call by the file's own
            # path as an edge, so the key's cycles must too.
            own_path=own_path,
        )

        def _cycle_key(root: ast.FnDecl) -> str:
            stack, names = [root], []
            while stack:
                fn = stack.pop()
                names.append(
                    f"{fn.name}:" + ",".join(
                        m.name for m in call_graph.cycle(fn)))
                stack.extend(fn.where_fns or ())
            return "|".join(names)

        for tld in program.declarations:
            if not isinstance(tld.decl, ast.FnDecl):
                continue
            decl = tld.decl
            key = fn_cache_key(decl, fn_map, context_hash, env)
            key = f"{key}\x1f{_cycle_key(decl)}"
            if self._disclosed:
                # A slice proved under a DIFFERENT disclosed set is stale:
                # its statuses depend on which facts were withheld, which is
                # not a property of the function's own subtree that
                # `fn_cache_key` digests (#1363, PR review).
                key = f"{key}\x1f{sorted(self._disclosed)!r}"
            if decl.forall_vars:
                # #732: a generic's verification depends on its concrete
                # instantiation set, which is a property of its CALLERS — not of
                # the generic's own subtree, callees, or the non-fn context that
                # fn_cache_key digests.  Fold the instantiation set in so a
                # caller-edit that adds/removes an instantiation invalidates the
                # generic's cache; otherwise the warm session would replay a
                # stale per-monomorphization result (e.g. a now-instantiated
                # generic whose body violates would replay its old Tier-3 pass —
                # a false Tier-1).
                insts = tuple(sorted(verifier._instances.get(decl.name, set())))
                key = f"{key}\x1f{insts!r}"
            cached = self._cache.get(key)
            if cached is not None:
                out_diags.extend(cached.diagnostics)
                out_obls.extend(cached.obligations)
                # F2: the slice's whole contribution, `where` helpers with
                # it.  Seeded back onto the verifier as well as into the
                # session's set, because a LATER fresh slice consults
                # `_result_disclosed_fns` for the citation behind a forwarder
                # and would otherwise see a hole where a replayed slice sat.
                verifier._result_disclosed_fns.update(cached.result_disclosed)
                stats.replayed_fns += 1
                continue

            d0 = len(verifier.errors)
            o0 = len(verifier.obligations)
            before = dict(verifier._result_disclosed_fns)
            verifier._verify_fn(decl)
            # F2: the DELTA this slice produced — the declaration itself and
            # any `where` helper of it that forwards a disclosed value.
            contributed = {
                k: v for k, v in verifier._result_disclosed_fns.items()
                if k not in before or before[k] != v
            }
            entry = FnCacheEntry(
                diagnostics=list(verifier.errors[d0:]),
                obligations=list(verifier.obligations[o0:]),
                result_disclosed=contributed,
            )
            self._cache.put(key, entry)
            out_diags.extend(entry.diagnostics)
            out_obls.extend(entry.obligations)
            stats.verified_fns += 1

        # #774 (CR 3519156263): verify IMPORTED generic clones (shadowed and
        # unshadowed) at the importer's instantiations, exactly as the cold
        # `verify_program` path does — their bodies live in another module, so
        # the per-function loop above never reaches them, yet their clones RUN.
        # Not cached per-function (they aren't in `program.declarations`); their
        # obligations depend on the whole-program instantiation set, which is
        # already reflected in `_instances` (register_program ran above).  Folded
        # into the output stream so the warm session's summary/diagnostics match
        # the cold path's (the #732 warm==cold differential oracle).
        o0, e0 = len(verifier.obligations), len(verifier.errors)
        verifier._verify_shadowed_module_generics()
        out_obls.extend(verifier.obligations[o0:])
        out_diags.extend(verifier.errors[e0:])
        # #2013: a refutation by counterexample an earlier pass found
        # stands, by the ledger the cold fixpoint settles with, before the
        # disclosed set is read.
        out_obls, out_diags = self._refutations.settle(out_obls, out_diags)

        # #967: the summary is derived from the assembled obligation stream,
        # exactly as the cold `verify_program` path derives it from its own —
        # so the warm and cold summaries agree by construction (the tier counts
        # can't drift from the obligations a consumer reads).
        # #1407: the same union `ContractVerifier._disclosed_fn_names` takes —
        # the obligation stream says which functions failed to establish their
        # own declared type, `result_disclosed` says which hand such a value
        # on, and the fixpoint below needs both or it settles one hop early.
        # ONE term, not two.  The verifier's own map is the superset: a fresh
        # slice's contribution is already in it, a replayed slice's is seeded
        # back onto it above, and the imported-generic-clone pass — which runs
        # AFTER this loop and verifies bodies of its own — reaches only it
        # (CodeRabbit, PR #1418).  Unioning the per-slice tally beside it was
        # measured dead: mutating either term away killed nothing, because
        # each covered the other.  Keeping the superset alone leaves one term
        # whose removal the warm cells do catch.
        disclosed = (disclosed_fn_names(out_obls)
                     | frozenset(verifier._result_disclosed_fns))
        if not disclosed <= self._disclosed:
            # Re-run knowing what this pass disclosed, exactly as the cold
            # `verify_program` fixpoint does.  The set only grows, so this
            # terminates; the cache is keyed on it, so slices from the previous
            # set are not replayed.
            self._disclosed = disclosed
            return self._verify_source_fixpoint(
                source, file=file, resolved_modules=resolved_modules,
            )

        # #1694: every link name spelled as the program writes it, as the
        # cold path's `ContractVerifier.result` spells it.
        out_diags, out_obls = verifier.displayed(out_diags, out_obls)
        summary = summarize(out_obls, out_diags)

        self.last_program = program
        self.last_run_stats = stats

        verify_errors = any(
            d.severity == "error" for d in out_diags
        )
        return SessionVerifyResult(
            ok=not verify_errors,
            check_diagnostics=check_diags,
            verify_diagnostics=out_diags,
            summary=summary,
            obligations=out_obls,
        )
