"""Incremental invalidation + discharge cache (#222 Phase B).

The warm session (Phase A) re-verified every function on every call.
Phase B adds a per-function discharge cache behind the same API: a
function whose verification *inputs* are unchanged replays its cached
obligations and diagnostics instead of re-entering Z3 (the summary is
derived from the replayed obligations, #967).

Soundness model — what a function's verification reads, and therefore
what its cache key must cover:

1. **The function itself** (``fn_structural_hash``): the full ``FnDecl``
   subtree *including spans*.  Spans are not incidental: cached
   diagnostics carry ``location`` + ``source_line`` and cached
   obligations carry line/column, so exact replay is only valid when
   the function is byte-identical *at the same position*.  A function
   that merely shifts down a line is a cache miss by design —
   conservative, and required for the differential oracle to hold
   exactly.
2. **The interface CLOSURE** (``callee_component``): verifying ``f``
   checks each callee's preconditions at the call site and assumes its
   postconditions, so a callee *contract or signature* change must
   invalidate ``f``.  A callee *body* change must not — bodies are
   never read across the call boundary.

   The closure is not the direct callees alone.  A callee's CONTRACT
   may name further functions, and interpreting that contract reads
   THEIR interfaces too: with ``f`` declaring
   ``ensures(@Int.result == g(()))``, a caller of ``f`` reads ``g``'s
   contract without calling ``g`` at all.  Hashing direct callees only
   left such a caller replaying a proof after the fact it rested on had
   changed — warm reported `verified` where a fresh session reports
   `violated`/E500 (#1441).  So the component walks contract references
   transitively, and terminates on a visited set because contracts may
   be mutually recursive.

   Every walk reads a call by the program's OWN path (``ma::g(...)``
   inside ``module ma;``) as the bare call to ``g`` it is
   (:func:`called_name`, #1558): its callee is a function of this
   program, not of a module whose source the context hash digests.
3. **Program context** (``program_context_hash``): ADT / type-alias /
   effect / ability declarations (pattern translation, sort creation,
   type resolution), imported-module contracts (C7d), the solver
   timeout, and the file name (baked into diagnostic locations).  Any
   change here invalidates every function — deliberately coarse;
   per the plan, when in doubt invalidate MORE.

Never cached: per the #222 plan hard rail, a function whose slice
contains any ``timeout``-status obligation is re-verified every run —
solver-timeout outcomes are load-dependent and must not be replayed.

Hashing uses ``repr()`` of the frozen-dataclass AST: every node is a
frozen dataclass of tuples / strs / ints / enums with deterministic,
content-only reprs (no ids, no dict iteration order), so equal trees
hash equal across runs and processes.
"""

from __future__ import annotations

import hashlib

from dataclasses import dataclass, field, fields, is_dataclass
from typing import TYPE_CHECKING, Any, Callable, Iterable, Iterator, TypeVar

from vera import ast
from vera.errors import Diagnostic
from vera.obligations.core import ProofObligation

if TYPE_CHECKING:
    from vera.smt import Refutation

C = TypeVar("C")


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def walk_nodes(node: object) -> Iterator[ast.Node]:
    """Yield every AST node in a subtree, including *node* itself.

    Generic dataclass-field walk rather than a per-type isinstance
    chain, so new AST node classes are covered automatically (the
    walker-completeness lesson from #597 applied structurally).
    """
    return (found for found, _ in walk_nodes_within(
        node, None, lambda holder, field_name, context: context))


def walk_nodes_within(
    root: object, context: C, within: Callable[[ast.Node, str, C], C],
) -> Iterator[tuple[ast.Node, C]]:
    """:func:`walk_nodes`, each node with the context it is written in.

    *context* is the root's, and ``within(node, field, context)`` gives the
    one for what *field* of *node* holds, from the node's own.  A consumer
    that asks what is around a node reads the answer here, in the one pass,
    instead of walking the tree again for each node it asks about (#2113).
    """
    stack: list[tuple[object, C]] = [(root, context)]
    while stack:
        value, context = stack.pop()
        if isinstance(value, tuple):
            stack.extend((item, context) for item in reversed(value))
        elif isinstance(value, ast.Node):
            yield value, context
            stack.extend(
                (getattr(value, f.name), within(value, f.name, context))
                for f in reversed(fields(value)))
        elif is_dataclass(value) and not isinstance(value, type):
            stack.extend((getattr(value, f.name), context)
                         for f in reversed(fields(value)))


def called_name(
    node: object, own_path: tuple[str, ...] | None,
) -> str | None:
    """The name of the program's own function *node* calls, if it is a call.

    THE rule for which calls name one of the program's functions, read by
    every walk below and by the language server's call graph
    (`vera.lsp.workflows`), so they cannot disagree about a spelling.  A bare
    call names one; so does a module-qualified call by the program's OWN path
    (`ma::two(3)` inside `module ma;`, spec §8.5.3, #1558), which is the bare
    call to the file's top-level function in every phase.  A proof reads that
    callee's contract as it reads the bare call's, so a reader that skipped
    the spelling left an edit to the callee's contract replaying a proof that
    no longer holds.

    *own_path* is :func:`vera.resolver.own_module_path`'s answer for the
    program, ``None`` for a file that has none.  A call into ANOTHER module
    names no function of this file: that module's source digest is in the
    program context hash.  A built-in's name harmlessly misses the top-level
    function map.
    """
    if isinstance(node, ast.FnCall):
        return node.name
    if (own_path is not None and isinstance(node, ast.ModuleCall)
            and tuple(node.path) == own_path):
        return node.name
    return None


def direct_callee_names(
    decl: ast.FnDecl, *, own_path: tuple[str, ...] | None,
) -> frozenset[str]:
    """Names of functions called anywhere in *decl* (body, contracts,
    where-blocks): its bare calls and its calls by *own_path*
    (:func:`called_name`).  *own_path* is required, so no caller can leave
    the program's own path out by omission.
    """
    return frozenset(
        name for n in walk_nodes(decl)
        if (name := called_name(n, own_path)) is not None
    )


def fn_structural_hash(decl: ast.FnDecl) -> str:
    """Hash the complete function subtree, spans included.

    ``Node.span`` is declared ``repr=False`` (and ``compare=False``),
    so ``repr(decl)`` alone is position-blind — a function shifted down
    a line would hash identically and replay cached output carrying
    stale line numbers (caught by
    ``test_span_shift_invalidates_conservatively``).  The span digest
    below restores position sensitivity: every node's span participates
    in source order.
    """
    spans = ",".join(
        (
            f"{n.span.line}:{n.span.column}:"
            f"{n.span.end_line}:{n.span.end_column}"
            if n.span is not None
            else "-"
        )
        for n in walk_nodes(decl)
    )
    return _sha(repr(decl) + "\x1f" + spans)


@dataclass(frozen=True)
class TypeEnvironment:
    """What a name a declaration mentions can resolve to, for the closure.

    A declaration reads types it never WRITES, by naming a value whose own
    declaration carries them: a constructor call reaches the field types of
    the `data` declaration that owns the constructor, and a qualified call
    reaches the signature of the `op` it names.  Seeding only from the types
    a declaration writes left both out — each a warm-clean replay where a
    fresh session refutes with E505 (#1458 review) — so the seed is what the
    declaration REACHES.

    Keeping the three maps in one record rather than three parameters means
    a further route is a field here and a case in the seed loop, not another
    argument threaded through `fn_cache_key`.

    The program's own path is one such route (#1558): a call by it names a
    top-level function of this program, which every walk of the closure
    resolves through :func:`called_name`.
    """

    #: TYPE name -> the types its declaration carries: an alias's target, or
    #: a `data` declaration's constructor fields.
    types: dict[str, tuple[ast.TypeExpr, ...]]
    #: CONSTRUCTOR name -> the field types that constructor takes.
    constructors: dict[str, tuple[ast.TypeExpr, ...]]
    #: (qualifier, operation) -> the operation's signature types.
    effect_ops: dict[tuple[str, str], tuple[ast.TypeExpr, ...]]
    #: The path that names the program's own file in a qualified call
    #: (:func:`vera.resolver.own_module_path`), or ``None`` if it has none.
    #: No default: a construction site that forgot it would read every call
    #: by the path as a call into another module.
    own_path: tuple[str, ...] | None


def _type_reference_calls(
    type_exprs: Iterable[object],
    type_defs: dict[str, tuple[ast.TypeExpr, ...]],
    out: set[str],
    *,
    own_path: tuple[str, ...] | None,
) -> None:
    """Collect functions read while INTERPRETING *type_exprs*.

    A refinement predicate may call a function — ``{ @Int | @Int.0 < cap(()) }``
    — so reading a type reads that function's contract, whether the predicate
    calls it bare or by the program's own path, *own_path*
    (:func:`called_name`).  A NAMED type hides
    the predicate behind a declaration, so the walk resolves names through
    *type_defs* until it reaches the refinements themselves.  Both kinds of
    declaration carry one: a `type` alias names its target (and #1453 made
    alias CHAINS real), and a `data` declaration's constructor FIELDS are
    types the program reads whenever it builds or destructures a value
    (#1458 review) — a refinement is equally live behind either.

    ``seen`` terminates it, and a name enters it BEFORE its definition is
    pushed, so a recursive ``data List<T> { Nil, Cons(T, List<T>) }`` is
    walked once rather than forever.  An alias cycle is refused elsewhere
    (E-coded at check time), but this runs over whatever map it is handed
    and must be total regardless.
    """
    seen: set[str] = set()
    stack: list[object] = list(type_exprs)
    while stack:
        current = stack.pop()
        for node in walk_nodes(current):
            name = called_name(node, own_path)
            if name is not None:
                out.add(name)
            elif isinstance(node, ast.NamedType) and node.name not in seen:
                seen.add(node.name)
                stack.extend(type_defs.get(node.name, ()))


def interface_closure_names(
    decl: ast.FnDecl,
    fn_map: dict[str, ast.FnDecl],
    env: TypeEnvironment,
) -> frozenset[str]:
    """Every function whose INTERFACE is read while verifying *decl*.

    The direct callees, plus everything reachable from there through what a
    caller READS of each: its CONTRACTS, and the refinement predicates of its
    SIGNATURE types.  A caller assumes a callee's postcondition, checks its
    precondition, and takes the refinements on its parameter and return types
    — so a function named in any of those is one whose contract the caller
    reads without calling it.

    Bodies are never followed: a body is read only by its own function's
    verification, which is the distinction that keeps a body-only edit from
    invalidating callers.

    Terminates on *seen* rather than on the call graph's shape: contracts may
    refer to each other in a cycle, and a caller of a cyclic pair reads both.

    Every walk here names a function by :func:`called_name`, under
    ``env.own_path``: a call by the program's own path is read exactly where
    the bare call is — in the declaration, in a callee's contract, and in a
    refinement predicate reached through a type (#1558).
    """
    own_path = env.own_path
    seen: set[str] = set()
    work: set[str] = set(direct_callee_names(decl, own_path=own_path))
    # Everything this declaration REACHES, from ONE walk of its subtree.
    # A refinement is read wherever its type is reached from: a parameter, a
    # return, a `where` helper's signature, a `let` annotation, an ADT field
    # at construction or at destructure — and also where no type is written
    # at all, through a constructor call or a qualified operation call,
    # whose own declarations carry the types.  Enumerating the places a type
    # is WRITTEN left six of those out, each a warm-clean replay where a
    # fresh session refutes (#1458 review).
    #
    # The other two routes cannot reach any of them: a `NamedType` is not a
    # call, so `direct_callee_names` sees nothing through it, and neither a
    # `where` helper nor a type, data or effect declaration is in `fn_map`,
    # so the walk below never resolves the name at all.
    seeds: list[object] = []
    for node in walk_nodes(decl):
        if isinstance(node, ast.TypeExpr):
            seeds.append(node)
        elif isinstance(node, ast.ConstructorCall):
            # `B(3)` reads `B`'s field types, and names no type at all.
            seeds.extend(env.constructors.get(node.name, ()))
        elif isinstance(node, ast.QualifiedCall):
            # `Counter.bump(3)` reads the op's signature, which lives in the
            # effect declaration.  A call into another MODULE misses this map
            # and is covered instead by the per-module source digests in the
            # program context hash; a call by the program's own path is a
            # call to its own function, which `called_name` reads.
            seeds.extend(env.effect_ops.get((node.qualifier, node.name), ()))
    _type_reference_calls(seeds, env.types, work, own_path=own_path)
    todo = list(work)
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        callee = fn_map.get(name)
        if callee is None:            # a built-in, or an imported function
            continue
        found: set[str] = set()
        for contract in callee.contracts:
            found.update(
                called for n in walk_nodes(contract)
                if (called := called_name(n, own_path)) is not None
            )
        _type_reference_calls(
            (*callee.params, callee.return_type), env.types, found,
            own_path=own_path)
        todo.extend(n for n in found if n not in seen)
    return frozenset(seen)


def callee_component(
    decl: ast.FnDecl,
    fn_map: dict[str, ast.FnDecl],
    env: TypeEnvironment,
) -> str:
    """Hash the *interfaces* of everything *decl*'s verification reads.

    Interface = signature + contracts + type parameters + effect row (which
    decides whether two calls have one result, #2107) — everything the
    caller's verification reads.  Callee bodies are excluded so a
    body-only edit in a callee does not invalidate its callers.
    Unresolvable names (built-ins, functions another module supplies)
    contribute nothing here; the program context hash covers module
    contracts.  A call by the program's own path is not one of them: it
    names this program's function (:func:`called_name`).

    Over the CLOSURE rather than the direct callees: see this module's
    header, and #1441 for the stale replay that distinguishes them.
    """
    parts: list[str] = []
    for name in sorted(
            interface_closure_names(decl, fn_map, env)):
        callee = fn_map.get(name)
        if callee is not None and callee is not decl:
            parts.append(
                f"{name}\x1f{callee.params!r}\x1f{callee.return_type!r}"
                f"\x1f{callee.contracts!r}\x1f{callee.forall_vars!r}"
                f"\x1f{callee.effect!r}"
            )
    return _sha("\x1e".join(parts))


def program_context_hash(
    program: ast.Program,
    timeout_ms: int,
    file: str | None,
    resolved_module_keys: tuple[str, ...],
) -> str:
    """Hash everything outside the function bodies that verification
    reads: non-function declarations, imported-module surfaces, the
    solver timeout, and the file name (which is baked into every
    cached diagnostic's location).

    *resolved_module_keys* are stable per-module digests supplied by
    the session — (module path, source hash) pairs rather than
    ``repr(ResolvedModule)``, which would bake in absolute filesystem
    paths (canonicalisation-sensitive) and the full parsed AST
    (expensive, and derived from the source anyway).
    """
    non_fn = [
        repr(tld)
        for tld in program.declarations
        if not isinstance(tld.decl, ast.FnDecl)
    ]
    return _sha(
        "\x1e".join(non_fn)
        + f"\x1ftimeout={timeout_ms}\x1ffile={file!r}\x1f"
        + "\x1e".join(resolved_module_keys)
    )


def fn_cache_key(
    decl: ast.FnDecl,
    fn_map: dict[str, ast.FnDecl],
    context_hash: str,
    env: TypeEnvironment,
) -> str:
    """The complete invalidation key for one top-level function."""
    return _sha(
        fn_structural_hash(decl)
        + callee_component(decl, fn_map, env)
        + context_hash
    )


@dataclass
class FnCacheEntry:
    """One function's cached verification output.

    Replay appends these lists verbatim (the entries are treated as
    immutable after creation — nothing in the session or verifier
    mutates a recorded Diagnostic or ProofObligation).  The run's
    :class:`~vera.verifier.VerifySummary` is *derived* from the assembled
    obligation stream at report-assembly time (#967), so no per-function
    summary deltas are cached — the cached ``obligations`` are the count.

    ``result_disclosed`` is the one datum that is NOT recoverable from the
    two lists (#1407): a function that merely hands on a disclosed value
    contributes no obligation saying so, and the cold path collects it while
    translating the body — which a replay does not do.  Left uncached, a
    replayed wrapper would drop out of the disclosed set and the warm run
    would prove at Tier 1 what the cold run demotes.

    It is the slice's WHOLE contribution — every key `_verify_fn` added to
    `ContractVerifier._result_disclosed_fns` while verifying this
    declaration, mapped to the import sites a caller's demotion should cite
    (#1418 review F2).  A bool about the top-level name was not enough:
    verifying a declaration also verifies its `where` helpers, and a helper
    that forwards a disclosed value is never itself a `decl.name` in the
    session's loop, so the warm disclosed set omitted it and the fixpoint
    settled one hop early — warm proving at Tier 1 exactly what cold demoted,
    on one of the ten spellings.  Caching the contribution rather than a fact
    about the name means a future kind of contributor is carried by existing
    code instead of needing a new field.  An empty dict is a slice that
    contributed nothing.

    ``refutations`` is the other (#2013): the questions the slice's solver
    answered with a counterexample (`vera.smt.RefutationStore`), which a
    later pass of the same fixpoint is answered from without asking.  A
    replay stores them again, so a later pass reads the same store whether
    the slice was replayed or verified.
    """

    diagnostics: list[Diagnostic]
    obligations: list[ProofObligation]
    result_disclosed: dict[str, list[Any]] = field(default_factory=dict)
    refutations: tuple[Refutation, ...] = ()


class DischargeCache:
    """Bounded FIFO map from fn_cache_key → FnCacheEntry.

    The bound is a backstop against pathological session lifetimes
    (an editor session re-verifying thousands of distinct program
    states); real projects hold one live entry per top-level function
    plus recently superseded ones.
    """

    def __init__(self, max_entries: int = 4096) -> None:
        self._max = max_entries
        self._entries: dict[str, FnCacheEntry] = {}

    def get(self, key: str) -> FnCacheEntry | None:
        return self._entries.get(key)

    def put(self, key: str, entry: FnCacheEntry) -> None:
        if any(o.status == "timeout" for o in entry.obligations):
            # Hard rail: solver-timeout outcomes are load-dependent;
            # never replay them.
            return
        if key not in self._entries and len(self._entries) >= self._max:
            oldest = next(iter(self._entries))
            del self._entries[oldest]
        self._entries[key] = entry

    def __len__(self) -> int:
        return len(self._entries)
