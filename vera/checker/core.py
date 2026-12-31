"""Vera type checker — Tier 1 decidable type checking.

Validates expression types, slot reference resolution, effect annotations,
and contract well-formedness.  Consumes Program AST nodes from parse_to_ast()
and produces a list of Diagnostic errors (empty = success).

Refinement predicate verification and contract satisfiability are handled
by the contract verifier (vera/verifier.py) via Z3.

The ``TypeChecker`` class is composed from several mixin modules that
each handle a specific concern:

* :mod:`~vera.checker.resolution` — AST TypeExpr → semantic Type
* :mod:`~vera.checker.modules` — cross-module registration (C7b/C7c)
* :mod:`~vera.checker.registration` — Pass 1 forward declarations
* :mod:`~vera.checker.expressions` — expression type synthesis
* :mod:`~vera.checker.calls` — function / constructor / module calls
* :mod:`~vera.checker.control` — if/match, patterns, effect handlers
"""

from __future__ import annotations

from collections.abc import Collection, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING:
    from vera.resolver import ResolvedModule

from vera import ast, fold, naming
from vera.formatter import format_expr_canonical
from vera.binding import Binding, DeclId, display_type_names
from vera.callgraph import CallGraph
from vera.errors import (
    Diagnostic,
    attach_partial_diagnostics,
    locate_at,
    span_text,
)
from vera.lowering import ability_lowerable
from vera.naming import AliasEnv
from vera.registration import NamespaceAliases, where_helper_parents
from vera.environment import (
    AdtInfo,
    ConstructorInfo,
    FunctionInfo,
    TypeEnv,
)
from vera.regularity import occurrence_grows, suggested_occurrence
from vera.typed import Derivation, HandlerCell, Instantiation
from vera.types import (
    EffectInstance,
    EffectRowType,
    BOOL,
    FLOAT64,
    INT,
    NAT,
    AdtType,
    FunctionType,
    ModuleArtifacts,
    UnfitFunctionValue,
    PureEffectRow,
    RefinedType,
    Type,
    TypeVar,
    UnknownType,
    base_type,
    PrimitiveType,
    canonical_type_name,
    contains_typevar,
    erases_to_unit,
    fits_narrowing_aside,
    holds_function,
    is_formal_subtype,
    is_subtype,
    never_result,
    unfit_function_value,
    pretty_type,
    pretty_inferred_type,
    strip_builtin_typevar_marker,
    substitute,
    type_expr_of,
    written_effect,
    written_type,
)

from vera.checker.resolution import ResolutionMixin
from vera.checker.modules import ModuleRegistration, ModulesMixin
from vera.checker.registration import RegistrationMixin, builtin_reject_names
from vera.checker.expressions import ExpressionsMixin
from vera.checker.calls import CallsMixin
from vera.checker.control import ControlFlowMixin


def _is_unit(ty: Type) -> bool:
    """Whether *ty* is `Unit`, a refinement of it taken to its base: a
    value whose one form is `()`."""
    base = base_type(ty)
    return isinstance(base, PrimitiveType) and base.name == "Unit"


# =====================================================================
# Public API
# =====================================================================

def typecheck(
    program: ast.Program,
    source: str = "",
    file: str | None = None,
    resolved_modules: list[ResolvedModule] | None = None,
) -> list[Diagnostic]:
    """Type-check a Vera Program AST.

    Returns a list of Diagnostics (empty = no errors).

    *resolved_modules* — modules resolved from ``import`` declarations
    (see :class:`~vera.resolver.ModuleResolver`).  Cross-module type
    merging (C7b): imported function signatures are registered and
    used for arity, argument-type, and effect checking.
    """
    checker = TypeChecker(
        source=source, file=file, resolved_modules=resolved_modules,
    )
    try:
        _check(checker, program)
    except BaseException as exc:
        # #1429: hand the diagnostics recorded SO FAR to the command
        # boundary, which prints them ahead of its E699.  A pass that dies
        # part-way has usually already said what is wrong with the program —
        # discarding that leaves the user with "internal compiler error" and
        # nothing to act on.
        attach_partial_diagnostics(exc, checker.errors)
        raise
    return checker.errors


@dataclass
class CheckTables:
    """The tables a check types nodes into by their identity (#1679): each
    expression's type and target, and each generic call's instantiation.

    A batch of checks that shares a body-check memo
    (``typecheck_with_artifacts(body_check_memo=...)``) shares these too: a
    module whose bodies one check of the batch typed is not checked again
    by the next, so its nodes' entries have to be where that one wrote
    them.  Identities are unique, so the batch's checks never collide."""

    semantic: dict[int, Type] = field(default_factory=dict)
    target: dict[int, Type] = field(default_factory=dict)
    instantiations: dict[int, Instantiation] = field(default_factory=dict)
    #: Each `State` or `Exn` handler's cell, as the check resolved it.
    cells: dict[int, HandlerCell] = field(default_factory=dict)


def _check(checker: TypeChecker, program: ast.Program,
           tables: CheckTables | None = None) -> None:
    """Check *program* with *checker*, the one sequence both entry points
    run, so their diagnostics are the same (#1679): the program and the
    modules it reaches, then the bodies of the prelude declarations its
    binding bound, every node typed into one table by its identity; then,
    on a program that checks clean, the instances it needs, derived once
    (:func:`vera.typed.derive_checked`), and the judgments that depend on
    what a generic is instantiated at, made at each call that chooses it
    (:func:`vera.typed.judge`)."""
    from vera.typed import derive_checked, judge

    tables = tables if tables is not None else CheckTables()
    checker.node_semantic_types = tables.semantic
    checker.node_target_types = tables.target
    checker.instantiations = tables.instantiations
    checker.handler_cells = tables.cells
    # An import the resolver refused binds nothing, though another
    # importer bound its path (#1904): checked without it.
    from vera.resolver import accepted_imports
    program = accepted_imports(
        program, checker.file, checker._resolved_modules)
    checker.check_program(program)
    # The prelude is checked clean, so an error here is a defect of the
    # compiler's own source, reported on every program it reaches; a
    # warning about the prelude is not the program's to read.
    checker.errors.extend(
        d for d in check_prelude_bodies(checker) if d.severity == "error")
    if any(d.severity == "error" for d in checker.errors):
        return
    prelude, prelude_source = checker._bound_prelude
    checker.derivation = derive_checked(
        program, checker._resolved_modules, checker._binding, prelude,
        prelude_source, tables.instantiations)
    checker.errors.extend(judge(
        checker.derivation, tables.semantic, tables.cells, checker.env,
        checker.file, checker.source, tables.instantiations))


def check_prelude_bodies(checker: TypeChecker) -> list[Diagnostic]:
    """Type the bodies of the prelude declarations *checker*'s binding bound
    (#1679), into *checker*'s tables, and return what that check reports.

    These are the declarations code generation compiles and the verifier
    verifies, so their nodes are typed by the one derivation like every
    other node.  The prelude is checked in its own namespace, as a program
    of its own whose names are its own: the reservations that keep a user
    declaration off a prelude name (E151, E154, E158) are the prelude's
    names, not refused in it.
    """
    from vera.prelude import PRELUDE_FILE

    prelude, source = checker._bound_prelude
    if not prelude:
        return []
    sub = TypeChecker(source=source, file=PRELUDE_FILE)
    sub._prelude_namespace = True
    sub.node_semantic_types = checker.node_semantic_types
    sub.node_target_types = checker.node_target_types
    sub.instantiations = checker.instantiations
    sub.handler_cells = checker.handler_cells
    sub.check_program(ast.Program(
        module=None, imports=(), declarations=tuple(prelude), span=None))
    return list(sub.errors)


class _Predicate(NamedTuple):
    """A contract predicate being checked, held to purity (#1708): its kind
    as its E187 and fix name it (``requires``, ``ensures``, ``decreases``,
    ``assert``, ``assume`` or ``refinement``), the function it is written
    in, where there is one, and the depth of the checker's handled effect
    instances where it begins, so the handlers written inside it are the
    ones above."""

    kind: str
    owner: str | None
    mark: int


class _Impure(NamedTuple):
    """What a place in a contract predicate performs (#1708): the innermost
    predicate, and the effects no handler written inside it handles."""

    predicate: _Predicate
    effects: tuple[str, ...]


@dataclass
class HoleSite:
    """One typed hole's location and context (#222 Phase D).

    Mirrors what the W001 diagnostic narrates, as structured data the
    LSP completion feature can serve directly: the expected type and
    every in-scope binding (slot-reference string, pretty type),
    innermost first.
    """

    line: int
    column: int
    end_line: int
    end_column: int
    expected: str
    bindings: list[tuple[str, str]]


@dataclass
class CheckArtifacts:
    """Side-tables collected during one opt-in type-check pass.

    ``expr_types`` maps each typed expression's span — keyed
    ``(line, column, end_line, end_column)``, all 1-based per
    ``ast.Span`` — to its pretty-printed type.  Populated by the
    ``_synth_expr`` recording wrapper, so every expression the checker
    synthesises a type for is present (the LSP hover substrate).
    """

    expr_types: dict[tuple[int, int, int, int], str]
    holes: list[HoleSite]
    # #747: semantic-type side-tables for the verifier (see TypeChecker).
    expr_semantic_types: dict[tuple[int, int, int, int], Type]
    expr_target_types: dict[tuple[int, int, int, int], Type]
    # #987: per-resolved-module span-keyed side-tables, keyed by module path.
    # Each entry is that module's OWN ``(expr_semantic_types,
    # expr_target_types)`` — the top-level tables above are keyed by bare span
    # with no file identity, so an imported body compiled into the flat WASM
    # module (Pass 2.5 / 2.6) cannot recover its component targets from them.
    # Codegen threads the matching entry when compiling each module's body, so
    # the narrowing guards fire at the array-element / tuple-construction
    # sites through the import door, not just same-file.
    module_artifacts: ModuleArtifacts
    # #1208: the ENTRY module's naming environment — the alias bodies, alias
    # parameters, and declared-ADT names :mod:`vera.naming` renders slot names,
    # slot-reference keys, and State/Exn cell families against.  Captured from
    # the checker's own ``TypeEnv`` once the program has been checked, so a
    # consumer downstream of the check renders against exactly the table the
    # checker keyed its bindings by rather than rebuilding an approximation.
    alias_env: AliasEnv
    # #1679: every node's type and target by its identity
    # (`ast.Node.node_id`), over the entry file, every module it reaches and
    # the prelude; each generic call's instantiation by the call's identity;
    # and the binding and the prelude declarations the check bound, which
    # the typed program links once (`vera.typed`).
    node_semantic_types: dict[int, Type] = field(default_factory=dict)
    node_target_types: dict[int, Type] = field(default_factory=dict)
    instantiations: dict[int, Instantiation] = field(default_factory=dict)
    binding: Binding | None = None
    prelude: tuple[ast.TopLevelDecl, ...] = ()
    prelude_source: str = ""
    #: Each `State` or `Exn` handler's cell by the handler's identity, and
    #: the instances the program needs, derived once by a check that
    #: passes (`vera.typed.Derivation`; `None` for a refused program).
    handler_cells: dict[int, HandlerCell] = field(default_factory=dict)
    derivation: Derivation | None = None


def typecheck_with_artifacts(
    program: ast.Program,
    source: str = "",
    file: str | None = None,
    resolved_modules: list[ResolvedModule] | None = None,
    collect_module_artifacts: bool = False,
    body_check_memo: set[tuple[str, ...]] | None = None,
    tables: CheckTables | None = None,
) -> tuple[list[Diagnostic], CheckArtifacts]:
    """Type-check and additionally collect LSP artifacts (#222 Phase D).

    Identical diagnostics to :func:`typecheck` — collection is purely
    observational (a dict write per synthesised expression; decision R4
    of the #222 plan chose this eager side-table over re-synthesis at
    query time).  Existing callers keep using :func:`typecheck`; only
    the LSP layer pays the collection cost.

    ``body_check_memo`` (#1399) is the set of module paths whose bodies have
    already been checked, shared across a BATCH of calls over one closure.
    ``_check_module_bodies`` is memoised per call by default, so a caller that
    type-checks every module of an N-module closure re-checks the same bodies
    N times over and recurses the import chain each time.  Threading one memo
    collapses that to one check per module.  The trade it makes is that a
    module's body diagnostics reach only the call that first checked them —
    sound for the manifest, whose caller has already gated on the entry's own
    check (which body-checks every resolved module, #1244), and whose gate is
    about the module it is verifying rather than about that module's imports.

    ``collect_module_artifacts`` (#987, opt-in per PR #997 review) gates the
    per-resolved-module side-table pass: one extra ``check_program`` per
    resolved module.  Two consumers read ``CheckArtifacts.module_artifacts``.
    Code generation reads them for imported bodies (``vera compile`` /
    ``run`` / ``serve`` / ``test``).  Instantiation discovery reads them for
    each module's own bodies (#1509), so ``vera verify``, ``verify()`` when it
    is handed none, and the warm ``VerificationSession`` pass ``True`` too.
    The session pays the pass again on each round of its disclosed-set
    fixpoint.  A caller that leaves it ``False`` gets an empty dict, which
    ``_compile_fn`` already tolerates (the #986 imported-body suppression
    fallback).
    ``alias_env`` (#1208), by contrast, is the entry module's own and always
    present — it costs one walk of an already-built table.  There is no
    per-module counterpart in the artifacts: the two consumers that need one
    build it themselves from a namespace they already hold — codegen from its
    own flat alias maps (``_sync_alias_env``), the verifier from its own
    per-module registration (``ContractVerifier._module_alias_envs``) — and a
    third, unread copy here would only be one more table to drift.
    """
    if body_check_memo is not None and tables is None:
        # #1679: a module whose bodies an earlier check of the batch typed
        # is skipped, and its nodes' entries are in that check's tables, so
        # a shared memo needs the shared tables (PR #1791 review).
        raise ValueError(
            "a shared body-check memo needs the identity tables of the "
            "batch it was filled by: pass tables= with body_check_memo=")
    checker = TypeChecker(
        source=source, file=file, resolved_modules=resolved_modules,
    )
    # #1399: a caller running MANY of these over one module closure — the
    # disclosure manifest is the only one — passes a shared memo so each
    # module's bodies are checked once across the whole batch instead of once
    # per call.  Without it, `_check_module_bodies` recurses the full import
    # chain inside every call: quadratic in the closure, and a Python frame
    # per hop per call, which is what put a deep chain's `E699` on the stack
    # rather than on the closure.  Left `None` (the default) every existing
    # caller keeps its own fresh memo and its exact present behaviour.
    if body_check_memo is not None:
        checker._module_body_check_memo = body_check_memo
    checker.expr_types = {}
    checker.expr_semantic_types = {}
    checker.expr_target_types = {}
    checker.hole_sites = []
    try:
        _check(checker, program, tables)
    except BaseException as exc:
        # #1429, as in `typecheck` above — and this is the entry every `vera`
        # command actually calls, so wiring only the other one would have left
        # the CLI discarding diagnostics exactly as before.
        attach_partial_diagnostics(exc, checker.errors)
        raise

    module_arts: ModuleArtifacts = {}
    diagnostics = list(checker.errors)
    if collect_module_artifacts:
        # #1244: the imported-body DIAGNOSTICS are already in `diagnostics` —
        # `_register_modules` checks every module's bodies under its own import
        # filter on EVERY path, not just this one, so this pass collects
        # artifacts only.  The memo goes over so the sub-checks here do not
        # re-run a body check the top-level pass has already done.
        module_arts = _collect_module_artifacts(
            resolved_modules, checker._module_body_check_memo,
            checker._module_registration_cache,
        )

    return diagnostics, CheckArtifacts(
        expr_types=checker.expr_types,
        holes=checker.hole_sites,
        expr_semantic_types=checker.expr_semantic_types,
        expr_target_types=checker.expr_target_types,
        module_artifacts=module_arts,
        alias_env=naming.alias_env_from_environment(checker.env),
        node_semantic_types=checker.node_semantic_types or {},
        node_target_types=checker.node_target_types or {},
        instantiations=checker.instantiations or {},
        binding=checker._binding,
        handler_cells=checker.handler_cells or {},
        derivation=checker.derivation,
        prelude=checker._bound_prelude[0],
        prelude_source=checker._bound_prelude[1],
    )


def _collect_module_artifacts(
    resolved_modules: list[ResolvedModule] | None,
    body_check_memo: set[tuple[str, ...]] | None = None,
    registration_cache: (
        dict[tuple[str, ...], ModuleRegistration] | None
    ) = None,
) -> ModuleArtifacts:
    """Collect each resolved module's OWN span-keyed side-tables (#987).

    The top-level program's ``expr_target_types`` / ``expr_semantic_types`` are
    keyed by bare span ``(line, col, end_line, end_col)`` with no file identity,
    so an imported body compiled into the flat WASM module (Pass 2.5 / 2.6) has
    no entries there — codegen dropped the component guards at the
    array-element / tuple-construction sites through the import door, while
    the library's own ``vera verify`` reported them Tier-3-guarded (the broken
    promise).  Run the full check over each module in isolation to collect ITS
    table, keyed by module path, so codegen can thread the right one when it
    compiles that module's body.

    Each module's ``direct`` flags are re-derived from its OWN ``import``
    declarations — the closure ``resolved_modules`` was tagged relative to the
    top-level program (a module the program reaches only transitively is
    ``direct=False`` there, but is a DIRECT import of whichever module imports
    it) — so name injection (gated on ``mod.direct``) and qualified-call
    resolution match a standalone check of that module.  Over-inclusion of
    modules the checked one never imports is inert: they are registered but,
    tagged ``direct=False`` and absent from its ``program.imports``, never
    injected or qualified-callable.

    Honesty note (PR #997 review): no BEHAVIOURAL fixture has been found where
    the re-derivation vs reusing the top-level flags changes an emitted guard —
    the necessity at the guard level is therefore unproven.  What IS proven is
    that the re-derivation changes the collected ARTIFACT: in a transitive
    fixture (main -> alib -> blib) ``alib``'s own target table gains its second
    entry only because ``blib`` is re-tagged a DIRECT import of ``alib`` for its
    sub-check.  That artifact-level difference is pinned by
    ``tests/test_xmod_artifact_collection.py::TestTransitiveArtifactContent``.

    Diagnostics are NOT collected here (#1244).  The imported-body errors this
    pass used to surface (Cortex #1147 Finding 2 — a library whose SQL is
    non-literal must fail the importer's compile too, E207) now reach every
    caller from ``ModulesMixin._register_modules``, which checks each module's
    bodies under that module's own import filter on every path rather than only
    on the codegen ones.  Two passes deriving the same diagnostics is the #1213
    disease; this one keeps the artifact it alone produces.

    Cost note (PR #997 review): each of the N resolved modules gets a full
    ``check_program`` of its own program, and the pass runs only when a
    caller asks for artifacts.  Code generation reads them for imported
    bodies (``vera compile``/``run``/``serve``/``test``), and instantiation
    discovery for each module's own bodies (#1509), so ``vera verify``,
    ``verify()`` when it is handed none, and the warm ``VerificationSession``
    ask too; the session pays the pass again on each round of its
    disclosed-set fixpoint.  :func:`typecheck_with_artifacts` lists the same
    callers.

    A module's body is checked on every path, not only on those.
    ``ModulesMixin._register_modules`` checks each module's bodies under its
    own import filter (#1244), and that runs from ``check_program`` — so
    ``vera check``, ``vera verify`` and the warm ``VerificationSession`` all
    pay one full sub-check per resolved module, and the session pays it
    again on every re-check (it calls ``typecheck_with_artifacts`` per
    verify).  ``body_check_memo`` is that pass's memo, threaded into each
    sub-checker here so a body check the top-level pass has already run is
    not repeated per sub-check — without it, this pass would multiply the
    #1244 pass by N.

    Each module's REGISTRATION, and the export tables read off it, are
    memoised per path for the whole run (#1275,
    ``ModulesMixin._module_registrations``) and handed to every sub-check
    here as *registration_cache*, so a sub-check re-registers none of the
    other modules and re-reads none of their exports: what each sub-check
    still does per other module is a handful of table lookups, and the rest
    of its work is its own program.
    """
    mods = resolved_modules or []
    result: ModuleArtifacts = {}
    for mod in mods:
        mod_direct = {imp.path for imp in mod.program.imports}
        sub_resolved = [
            replace(other, direct=(other.path in mod_direct))
            for other in mods
            if other.path != mod.path
        ]
        sub_semantic: dict[tuple[int, int, int, int], Type] = {}
        sub_target: dict[tuple[int, int, int, int], Type] = {}
        sub = TypeChecker(
            source=mod.source,
            file=str(mod.file_path),
            resolved_modules=sub_resolved,
        )
        sub._module_body_check_memo = body_check_memo
        sub._module_registration_cache = registration_cache
        # The path the program reaches the module by, as its body check has
        # it (`ModulesMixin._check_module_bodies`): its own data types are
        # typed by their link names here too, as code generation names them.
        sub._resolved_as = mod.path
        sub.expr_types = {}
        sub.expr_semantic_types = sub_semantic
        sub.expr_target_types = sub_target
        sub.hole_sites = []
        sub.check_program(mod.program)
        result[mod.path] = (sub_semantic, sub_target)
    return result


_PLAIN_ARGUMENTS = frozenset(
    {"Int", "Nat", "Bool", "String", "Float64", "Byte", "Unit"})


def _param_refs(fn: ast.FnDecl) -> list[str]:
    """The slot names of *fn*'s parameters that a fix can write without
    resolving a type (#1763): a type name, with type arguments only of the
    primitive types, whose slot name is how the program writes it.  In
    signature order, each once."""
    names: list[str] = []
    for te in fn.params:
        if not isinstance(te, ast.NamedType):
            continue
        if not all(isinstance(a, ast.NamedType) and not a.type_args
                   and a.name in _PLAIN_ARGUMENTS
                   for a in te.type_args or ()):
            continue
        name = ast.format_type(te)
        if name not in names:
            names.append(name)
    return names


def _mentions_outside_functions(ty: Type, var: str) -> bool:
    """Whether type variable *var* stands in *ty* outside every function
    type, where an argument of type *ty* gives it its type (spec §5.9)."""
    ty = base_type(ty)
    if isinstance(ty, TypeVar):
        return ty.name == var
    if isinstance(ty, AdtType):
        return any(_mentions_outside_functions(a, var) for a in ty.type_args)
    return False


# =====================================================================
# Type checker
# =====================================================================

class TypeChecker(
    ResolutionMixin,
    ModulesMixin,
    RegistrationMixin,
    ExpressionsMixin,
    CallsMixin,
    ControlFlowMixin,
):
    """Top-down type checker with error accumulation.

    Composed from six mixin classes, each in its own module.
    This class provides __init__, diagnostics, and the top-level
    checking orchestration (check_program, _check_decl, _check_fn,
    _check_contract).
    """

    def __init__(
        self,
        source: str = "",
        file: str | None = None,
        resolved_modules: list[ResolvedModule] | None = None,
    ) -> None:
        self.env = TypeEnv()
        self.errors: list[Diagnostic] = []
        # A single root cause can reach `_error` more than once — most
        # visibly, a function's signature types are `_resolve_type`'d in
        # BOTH the registration and the check pass, so a resolution
        # diagnostic on a param/return (e.g. `E135` on an `Array<Unit>`
        # param) would otherwise be emitted twice at one location.  Collapse
        # exact-duplicate diagnostics — identical code, location, severity,
        # and message are indistinguishable to the reader — to a single
        # entry, preserving first-occurrence order (PR #938 review).
        self._seen_diag_keys: set[tuple[str, ...]] = set()
        # Each key above in the order it was first seen, so a synthesis
        # the context replaces withdraws its own (`_synth_held`, #1812).
        self._diag_keys_added: list[tuple[str, ...]] = []
        # The calls a diagnostic reported now is about, innermost last, by
        # `id` (`_about_the_call`): one at a piped call is placed at its
        # stage.
        self._calls_reported_on: list[int] = []
        self.source = source
        self.file = file
        self._effect_ops_used: set[str] = set()
        # #1702: the declaration whose row an operation outside the row in
        # force is added to, by the fix of its E125 — the function or the
        # closure whose body is being checked, worded as the fix names it,
        # with the row it declares (a handler's body extends the row in
        # force, never this one).  Set and restored with the row.
        self._row_owner: tuple[str, EffectRowType] | None = None
        # #1702, `vera.lowering` rule 7: for each closure whose body is
        # being checked, innermost last, the depth of `_handled_effects`
        # where its body begins, so the handlers written inside it are the
        # entries above the mark.  Empty outside every closure.
        self._closure_handler_marks: list[int] = []
        # #1708: the contract predicates being checked, innermost last.  A
        # closure's body written in one is judged by the closure's own row,
        # so it pushes None: no predicate is innermost there.  Empty outside
        # every predicate.
        self._pure_predicates: list[_Predicate | None] = []
        # #1708: the closure literals refused where they are written in a
        # predicate, by `id`, so their application draws no second code.
        self._impure_literals: set[int] = set()
        # The `id`s of the closure literals being checked as a quantifier's
        # predicate, which code generation inlines into the function around
        # the quantifier rather than lifting (spec §11.13.2): no closure
        # rule 7 reads.
        self._inlined_closures: set[int] = set()
        # #973: canonical type names of the handler state(s) whose HANDLED
        # BODY is currently being checked.  State is in scope as a slot only in
        # handler clauses, never the handled body — the body reaches state
        # through the typed get(())/put(...) operations (spec §7.5; DESIGN
        # principles 2/3/6).  This stack lets a failed slot resolution of a
        # state type inside the body carry a get(()) hint instead of a bare
        # unbound-slot error.  Push/pop straddles the body check in
        # _check_handle; empty everywhere else.
        self._handler_body_state_tnames: list[str] = []
        # #1148: base names of effects handled by enclosing `handle` blocks
        # currently in scope.  Push/pop straddles the body check in
        # _check_handle.  A BARE op call to a non-State/Exn effect is codegen-
        # routable only when its effect is in this stack (rewritten to the
        # handler clause); otherwise it is E217.
        self._handled_effects: list[str] = []
        # #1203 determinism: the handled-effect INSTANCES, innermost last —
        # `_effect_type_mapping` consults this stack innermost-first so an
        # op inside nested same-name handlers (State<Int> under State<Nat>)
        # resolves against the governing handler's type args instead of a
        # frozenset iteration whose order is PYTHONHASHSEED roulette.
        self._handled_effect_insts: list[EffectInstance] = []
        # #969: canonical slot-type names bound by the PARENT function whose
        # where-block is currently being checked.  A where-helper is a closed,
        # param-rooted scope (spec §5): its body cannot read the outer
        # function's parameter slots — the parent's value scope is popped
        # before helper bodies are checked, so an outer slot becomes an
        # ordinary E130.  This stack lets that failed resolution carry a
        # "pass it as an explicit argument" hint when the failing type is one
        # the parent bound.  Push/pop straddles the where-fn loop in
        # _check_fn; empty everywhere else (so no non-helper diagnostic sees
        # the hint).  Parent TYPE params stay in scope through the loop.
        self._where_helper_outer_tnames: list[frozenset[str]] = []
        # ids of declarations registration refused: a FnDecl redefining a
        # built-in (E151, #815), an effect or ability redeclaring a built-in
        # one (E152, E185), the surplus declaration of a name its namespace
        # already holds (E184, #1433), and a refused MEMBER of a declaration
        # (a surplus operation or constructor, an operation named after a
        # built-in ability's, a constructor named after a special-cased
        # type).  None is registered — the built-in, or the first
        # declaration, stays the one every use resolves to — so none holds a
        # name, and the check phase skips them too: re-checking would
        # resolve their own bodies against that entry and emit bogus
        # secondary diagnostics.  The check phase adds a handler's surplus
        # clause (E184) when it meets one, for the call graph (#1492).
        self._refused_decl_ids: set[int] = set()
        # ids of functions that ARE registered, under names of their own,
        # but whose bodies the check phase skips: each has a `where` helper
        # refused for redefining a built-in (#815), so a call to that helper
        # would resolve against the built-in and cascade bogus diagnostics.
        # Kept apart from `_refused_decl_ids` because such a function still
        # holds its name (#1433): a bare call reaches it, and a second
        # declaration of the name is a duplicate.
        self._unchecked_body_ids: set[int] = set()
        # #1497: the constructors of a `data` declaration refused as E158 for
        # taking a primitive's name.  It is not registered, so a use of one
        # would otherwise report an unknown constructor the program never
        # meant: the declaration's own E158 is the one error it owes.  A
        # constructor name two imports supply is refused the same way, at
        # the import (E157, #1513).
        self._refused_ctor_names: set[str] = set()
        # #2050: every name this namespace's import lists were refused for
        # (E150, E192), with the constructors or operations the declaration
        # would have brought.  A use of one that resolves to nothing else
        # adds no error to the import's.
        self._refused_import_names: frozenset[str] = frozenset()
        # #1563: the built-in type names a refused `data` declaration took
        # (E158).  A use of the name at an arity the built-in does not take
        # was written against the declaration, so it reports nothing beyond
        # the declaration's own error; at the built-in's arity it is the
        # built-in.
        self._refused_type_names: set[str] = set()
        # #1697: the patterns the check refused (E314, an unknown
        # constructor), by `id`, which a coverage judgement reads as
        # catch-alls below the scrutinee (`_coverage_pattern`).  Each is
        # held, so its `id` is not reused while it is recorded.
        self._refused_patterns: dict[int, ast.Pattern] = {}
        # #991 checker leg (PR #1013 review): lexically-scoped where-helper
        # resolution, mirroring the verifier and codegen.  ``env.functions``
        # is flat and last-wins, so a bare call to a same-named helper in a
        # DIFFERENT parent tree resolved against whichever helper registered
        # last — a diamond whose two `leaf`s differ in signature was falsely
        # REJECTED (E121 against the wrong leaf's return type) on a valid
        # program.  `_fn_scope_stack` holds the chain of functions whose
        # `where` blocks are lexically in scope (outermost first; maintained
        # by `_check_fn`); `_top_level_fn_infos` pins each top-level
        # function's own info (a nested same-named helper would otherwise
        # clobber it in the flat registry); `_scoped_fn_info_cache` memoizes
        # per-decl infos for the scoped lookup.
        self._fn_scope_stack: list[ast.FnDecl] = []
        self._top_level_fn_infos: dict[str, FunctionInfo] = {}
        # #1307: helper name -> the declarations that own one, for the E178
        # instruction.  Registration no longer publishes helpers into the
        # flat registry, so a bare call from outside the parent resolves to
        # nothing; this is what lets the diagnostic say WHERE the name it
        # cannot reach is declared, instead of E200's "define it in this
        # file" for a name the file already declares.
        self._where_helper_parents: dict[str, set[str]] = {}
        self._scoped_fn_info_cache: dict[
            tuple[int, str | None], FunctionInfo
        ] = {}
        # #222 Phase D: opt-in artifact collection for LSP features.
        # None = off (the default for every existing caller; zero
        # cost).  When dicts are installed by typecheck_with_artifacts,
        # the _synth_expr wrapper records every typed expression span
        # and _check_hole records each hole's expected type + in-scope
        # bindings.
        self.expr_types: dict[tuple[int, int, int, int], str] | None = None
        # #747: parallel side-tables of *semantic* types (not pretty
        # strings) for the verifier — the result type and the ``expected``
        # (instantiated target) type each expression was checked against,
        # so the narrowing walker can resolve the @Nat target at
        # projection / generic-instantiation binding sites.  Co-enabled
        # with ``expr_types`` (both installed by typecheck_with_artifacts).
        self.expr_semantic_types: (
            dict[tuple[int, int, int, int], Type] | None
        ) = None
        self.expr_target_types: (
            dict[tuple[int, int, int, int], Type] | None
        ) = None
        # #1679: the same two types keyed by node identity
        # (`ast.Node.node_id`), which tells a clone's node from its
        # template's where a span cannot, and each generic call's
        # instantiation.  A module's body check and the prelude's share the
        # entry check's tables, so one table answers for every node a
        # program compiles.
        self.node_semantic_types: dict[int, Type] | None = None
        self.node_target_types: dict[int, Type] | None = None
        self.instantiations: dict[int, Instantiation] | None = None
        #: Each `State` / `Exn` handler's cell, by the handler's identity,
        #: and the derivation a clean check makes (`_check`).
        self.handler_cells: dict[int, HandlerCell] | None = None
        self.derivation: Derivation | None = None
        # #1679: the prelude declarations the binding of this check's calls
        # bound, and the buffer their spans index into (`_bind`): the
        # declarations whose bodies the prelude's check types.
        self._bound_prelude: tuple[tuple[ast.TopLevelDecl, ...], str] = ((), "")
        # #1679: set for the check of the prelude's own declarations, whose
        # names are the prelude's and so are not refused as reserved.
        self._prelude_namespace = False
        # #1503: the COMPOSITE type a pattern binds a constructor argument of
        # its source at — that construction's context
        # (`CheckerMixin._register_pattern_reads`).
        self._pattern_arg_targets: dict[
            tuple[int, int, int, int], Type] = {}
        # PR #1818 review: the array literal elements whose target the
        # element record wrote (`ExpressionsMixin._record_element_target`),
        # by node identity and by span, so a literal checked again clears
        # its own earlier record and no other check's.
        self._element_target_ids: set[int] = set()
        # #1812: the refusals of an index that a first synthesis could not
        # type, held, one frame a synthesis, until the type its position's
        # context names is known (`ExpressionsMixin._synth_held`).
        self._held_refusals: list[list[ast.IndexExpr]] = []
        # Every error-severity diagnostic `_error` was asked for, the
        # duplicates it collapses among them (`_synth_held`).
        self._errors_raised = 0
        self._element_target_spans: set[tuple[int, int, int, int]] = set()
        self.hole_sites: list[HoleSite] | None = None
        # Resolved modules (C7a: paths for diagnostics, C7b: full list
        # for cross-module type merging).
        self._resolved_modules: list[ResolvedModule] = (
            resolved_modules or []
        )
        # #890: only DIRECT imports are qualified-callable (`mid::via_mid`)
        # from this program.  A transitively-reached module (`base`, imported
        # only by `mid`) is in ``_resolved_modules`` so codegen can compile
        # the bodies that call into it, but per spec §8.6.4 its declarations
        # are not visible here — a `base::wrap40` from the top-level importer
        # must fail resolution (E230), so it stays out of this set.
        self._resolved_module_paths: set[tuple[str, ...]] = {
            m.path for m in self._resolved_modules if m.direct
        }
        # #1304: bare names two of THIS program's imports both supply, one
        # set per declaration namespace.  Set by
        # ``_reject_ambiguous_imports``, which also reports each one (E155
        # functions / E156 data types / E157 constructors); the injection
        # loops skip them, so an ambiguous name denotes nothing here rather
        # than whichever supplier registered first.  Initialised empty for
        # the paths that register declarations without running
        # ``check_program`` (the per-module harvest builds a checker and
        # calls ``_register_all`` on it directly).
        self._ambiguous_import_fn_names: frozenset[str] = frozenset()
        self._ambiguous_import_type_names: frozenset[str] = frozenset()
        self._ambiguous_import_ctor_names: frozenset[str] = frozenset()
        # C7b: per-module declaration registries (for ModuleCall path).
        self._module_functions: dict[
            tuple[str, ...], dict[str, object]
        ] = {}
        self._module_data_types: dict[
            tuple[str, ...], dict[str, AdtInfo]
        ] = {}
        self._module_constructors: dict[
            tuple[str, ...], dict[str, object]
        ] = {}
        # #1244: paths whose BODIES this run has already checked under their
        # own import filter, shared down the nested checkers so a module
        # reached from several importers is checked once and an import cycle
        # terminates.  ``None`` until the first module is reached.
        self._module_body_check_memo: set[tuple[str, ...]] | None = None
        # #1558: the path this program is resolved by when it is checked AS
        # an imported module (`_check_module_bodies` sets it; `None` for the
        # entry), the path its `module` declaration gives, and — derived from
        # the two in `check_program` — the path that names the file ITSELF in
        # a module-qualified call, or `None` where it has none.
        self._resolved_as: tuple[str, ...] | None = None
        self._declared_module_path: tuple[str, ...] | None = None
        self._own_module_path: tuple[str, ...] | None = None
        # #1563: the names a top-level function refused for redefining a
        # built-in (E151) took.  The name is the declaration's to the
        # program, which the refusal leaves with no function of its own, so
        # a bare call to it is `Unknown`, as the qualified call is, and is
        # never held to the built-in's signature.
        self._refused_builtin_fn_names: frozenset[str] = frozenset()
        # #1559: the built-in data types this checker's environment starts
        # with, by identity, so a type the file declares or imports can be
        # told from the prelude's own type of the same name.
        self._builtin_data_types: dict[str, AdtInfo] = dict(
            self.env.data_types)
        # C7c: unfiltered module declarations (for "is private" errors).
        self._module_all_functions: dict[
            tuple[str, ...], dict[str, object]
        ] = {}
        self._module_all_data_types: dict[
            tuple[str, ...], dict[str, AdtInfo]
        ] = {}
        # #1731: every name THIS namespace declares, set by `_register_all`,
        # which an E154's suggested replacement does not take.
        self._namespace_names: frozenset[str] = frozenset()
        # #1552: the aliases THIS namespace declares, which a type expression
        # resolved during registration reads through, so one naming an alias
        # further down resolves it rather than meeting an unregistered name.
        # `_register_all` replaces it with the namespace's own.
        self._ns_aliases = NamespaceAliases(self)
        # #1694: the resolver pass's binding of the program being checked,
        # made once registration has settled what it refuses: every call is
        # resolved by reading it (`_bound_function`).
        self._binding: Binding | None = None
        # #1694: the same pass's binding of the data type, alias and
        # constructor names this namespace writes, made before registration
        # resolves a type expression, since no declaration a check refuses
        # takes a type name (E158 is refused by name).  What each name
        # denotes here is read from it (`_take_type_names`,
        # `_take_imported_constructors`, `_stranger_constructor`).
        self._names: Binding | None = None
        # #1489 / #1275: each resolved module's declarations, registered in
        # the module's OWN namespace — its imports' data types first — and
        # what they export, once per path for the whole run.  Shared down the
        # nested checkers with the body-check memo; ``None`` until first
        # asked.  See `ModulesMixin._module_registrations`.
        self._module_registration_cache: (
            dict[tuple[str, ...], ModuleRegistration] | None
        ) = None
        # De-dup removed-alias errors (emitted once per alias name).
        self._reported_alias_errors: set[str] = set()
        # De-dup reserved-namespace type REFERENCES (E154, #1221) — one
        # error per name, at its first mention.
        self._reported_reserved_type_refs: set[str] = set()
        # One range verdict per integer LITERAL (E149, #1252 / PR #1282
        # review).  Keyed by `id(node)` — per OCCURRENCE, not per value or
        # per message, so two distinct out-of-range literals still get two
        # errors.  Ids are stable for the run: the program holds every node
        # alive from parse until the check finishes.  The bool records
        # whether the verdict was contextual (it knew the target type); see
        # `ExpressionsMixin`'s IntLit branch for why an unconstrained
        # verdict is provisional.
        self._literal_range_verdict: dict[int, tuple[Diagnostic, bool]] = {}
        # The integer literal being synthesized as a negation's operand, if
        # one is: its magnitude may reach 2^63, `Int`'s minimum, which the
        # negation bounds (`ExpressionsMixin._check_unary`, #812).
        self._negated_literal: ast.IntLit | None = None
        # Monotonic counter for fresh TypeVar names (prevents
        # self-referential mappings when different ADTs share a type
        # parameter name — see #243).
        self._fresh_id: int = 0
        # #1541: per generic call or constructor (span key), the parts of
        # its result type its own LITERALS decided, as holes — so an
        # enclosing call treats `id(0)` as the literal it passes through.
        # Rewritten on every synthesis of the call; see
        # `ResolutionMixin._literal_soft_type`.
        self._literal_soft_results: dict[
            tuple[int, int, int, int], Type] = {}
        # #1866: the names of the type variables a constructor minted
        # (`_ctor_result_type`), the one mark that tells them from a generic
        # call's.  Read by `ControlFlowMixin._complete_arms` alone: an arm a
        # join completes takes the joined type for these, never for a
        # variable a call's instantiation holds.
        self._constructor_minted: set[str] = set()

    @staticmethod
    def _is_public(visibility: str | None) -> bool:
        """True if the declaration is explicitly ``public``."""
        return visibility == "public"

    # -----------------------------------------------------------------
    # Diagnostics
    # -----------------------------------------------------------------

    def _writes_as(self, ty: Type) -> str | None:
        """*ty* as the reader writes it here, for a fix to paste: a
        refinement with its predicate, a type parameter in scope by its
        name (:func:`vera.types.written_type`); ``None`` where a part of it
        is in no program as written, and the fix then names no type."""
        return written_type(ty, self.env.type_params)

    def _holds_at(self, value_ty: Type, written: Type) -> bool:
        """Whether a value of *value_ty* may be bound or passed where
        *written* is the type: `is_subtype` in the direction the value
        flows, each type variable a call left open read as unknown and the
        enclosing function's own kept rigid (#1896): the `let`'s judgement,
        which a handler clause's parameter, a `match` binder and a fit the
        join gives are held to as well."""
        return is_subtype(self._read_open(value_ty), self._read_open(written), self.env.parts_at)

    def _refuse_unfit_function_value(
        self,
        node: ast.Expr | ast.Pattern | ast.TypeExpr,
        value_ty: Type,
        position_ty: Type,
        gave: str,
        declare: str,
        call: tuple[FunctionInfo, int, Sequence[Type | None]] | None = None,
        *,
        value_node: bool = True,
        own_error: bool = True,
    ) -> bool:
        """E193 at *node*, a function value of type *value_ty* whose result
        is `Never` where *position_ty*'s has a value
        (`_refuse_never_result`); or E190, one that fits
        *position_ty* only by a narrowing (`unfit_function_value`): a
        parameter narrower than the position's (#1885) or a result wider
        (#1819).  Reported in place of the flow's own mismatch; True where
        it reported.  *gave* names what gives the position its type,
        *declare* the declaration the second rewrite changes.  *call* is the
        called function, the argument's index and the arguments' types, for
        a generic instance chosen from another argument, whose fix names
        that argument.  *value_node* is False where a rewrite of *node*
        would not fix the flow pasted where it stands: a destructured value
        holding the function, and a join's arm, whose rewrite moves the
        join's type with it.  Where the pair does not fit even with every
        narrowing set aside (`fits_narrowing_aside`), nothing is reported
        and False is returned, so the caller reports the flow's own
        mismatch; *own_error* False is for a caller that reports none (a
        join's arm), where E190 stands whatever the rest of the pair is.

        The fix prints code in one shape alone, the wrapper around a value
        held in a slot, at the pair's root (`_eta_wrapper`): nothing of the
        reader's is pasted into it, and the read-back generator pastes,
        checks and runs it.  Everywhere else its rewrites are prose: a
        header rewritten around a closure's kept body renumbers the body's
        slot references, and a wrapper applying a container would not
        check pasted."""
        if self._refuse_never_result(node, value_ty, position_ty, gave,
                                     declare, value_node=value_node,
                                     own_error=own_error):
            return True
        found = unfit_function_value(value_ty, position_ty, self.env.parts_at)
        if found is None:
            return False
        # A type variable the rest of the pair holds (a built-in's lost
        # one, #1688) is judged by the fit that reached here, not by the
        # erased relation, which takes it for no type but itself.
        if (own_error and not contains_typevar(value_ty)
                and not contains_typevar(position_ty)
                and not fits_narrowing_aside(value_ty, position_ty, self.env.parts_at)):
            return False
        if self._refuse_call_instance(node, value_ty, position_ty, found,
                                      gave):
            return True
        i = found.index
        if i is None:
            value_part, position_part = (found.value.return_type,
                                         found.position.return_type)
            where = "result"
        else:
            value_part, position_part = (found.value.params[i],
                                         found.position.params[i])
            where = f"parameter {i}"
        nested = base_type(value_ty) is not found.value
        root = value_node and not nested
        function_part = (holds_function(value_part)
                         or holds_function(position_part))
        # Code is printed only around a value held in a slot, the wrapper
        # (`_eta_wrapper`, None for any other node): it applies the value,
        # and nothing of the reader's is pasted into it.  A closure written
        # in place is given its rewrites in prose, since a header rewritten
        # around a kept body renumbers the body's slots.
        written_at: ast.TypeExpr | None = None
        if root and isinstance(node, ast.AnonFn):
            if i is None:
                written_at = node.return_type
            elif len(node.params) == len(found.value.params):
                written_at = node.params[i]
        vp = (ast.format_type(written_at) if written_at is not None
              else self._shown(value_part))
        pp = self._shown(position_part)
        other = (f"{declare} a type holding, where this one sits, a "
                 f"function type whose {where} is `{vp}`" if nested
                 else f"{declare} a function type whose {where} is `{vp}`")
        if call is not None and i is not None and root:
            # The instance a call's other argument fixed names the
            # variable at the root pair's parameter i; below the root, i
            # indexes a function type inside the argument's, and no
            # argument fixes that part.
            gave, other = self._unfit_call_source(
                call, found, i, vp, pp, gave, other)
        both_refined = (isinstance(value_part, RefinedType)
                        and isinstance(position_part, RefinedType))
        # A clause parameter's type (#1896) holds no value: no wrapper.
        wrapper = (self._eta_wrapper(node, found.position)
                   if root and not isinstance(node, ast.TypeExpr) else None)
        wrap = (f"  Or wrap the value in a closure of the position's type, "
                f"where the narrowing is a value's: `{wrapper}`."
                if wrapper is not None else "")
        held = (self._holder_rewrite(value_ty, position_ty)
                + self._holder_argument(value_ty, position_ty))
        if i is None:
            told = (f"its result is `{vp}`, and that type promises "
                    f"`{pp}`, which a result of `{vp}` does not "
                    f"guarantee.")
            if function_part:
                fix = (f"Declare the closure's result at `{pp}`, the type "
                       f"the position states.  A function value is narrowed "
                       f"nowhere: return a closure of that type, which "
                       f"applies the one the closure has and narrows what "
                       f"it returns, where there is a value to check.{held}"
                       f"  Or {other}.")
            else:
                fix = (f"Declare the closure's result as `@{pp}`, the type "
                       f"the position states; the closure's own return is "
                       f"then proved or checked, where the value is.{wrap}"
                       f"{held}"
                       f"  Or {other}.")
        else:
            told = (f"its parameter {i} is `{vp}`, and that type "
                    f"hands it any `{pp}`, not only a `{vp}`.")
            # Every parameter of the pair the position narrows, and its
            # result where that is wider, each at the position's type.
            declared = [
                f"parameter {j} as `@{self._shown(pt)}`"
                for j, (pt, vt) in enumerate(zip(found.position.params,
                                                 found.value.params))
                if not is_formal_subtype(pt, vt, self.env.parts_at)]
            if not is_formal_subtype(found.value.return_type,
                                     found.position.return_type, self.env.parts_at):
                declared.append(
                    f"its result as `@{self._shown(found.position.return_type)}`")
            listed = (declared[0] if len(declared) == 1
                      else ", ".join(declared[:-1]) + " and " + declared[-1])
            if function_part:
                fix = (f"Declare the closure's parameter {i} at `{pp}`, the "
                       f"type the position hands it.  A function value is "
                       f"narrowed nowhere: where the closure needs more of "
                       f"it than that type states, apply it inside and "
                       f"narrow what it returns, where there is a value to "
                       f"check.{held}  Or {other}.")
            else:
                gives = ("the type the position hands it"
                         if len(declared) == 1
                         else "the types the position gives them")
                fix = (f"Declare the closure's {listed}, {gives}, and narrow "
                       f"inside with a `let`, where there is a value to "
                       f"check.  Changing a parameter's type and binding the "
                       f"narrowed value both renumber the body's slot "
                       f"references of those two types: rewrite each to the "
                       f"binding it read before.{wrap}{held}  Or {other}.")
        if isinstance(node, ast.TypeExpr):
            # A clause parameter's type (#1896): the value is the one the
            # operation is performed with, at the handled effect's type,
            # which no rewrite of a closure changes, so the parameter is
            # what the program rewrites, and the one type that admits the
            # value whichever of its parts are unfit is that type itself.
            # The part reported is the reason.
            part = (f"inside it, a function type's {where} is `{vp}`"
                    if nested else f"its {where} is `{vp}`")
            fix = (f"{declare[:1].upper()}{declare[1:]}, "
                   f"`{self._shown(value_ty)}`, named by a type alias where "
                   f"it holds a function type: {part}, where the "
                   f"parameter's type states `{pp}`.")
        self._error(
            node,
            (f"A function value of type {self._shown(found.value)}"
             + (f", inside a value of type {self._shown(value_ty)},"
                if nested else "")
             + f" is used where {gave} gives it the type "
             f"{self._shown(found.position)}: {told}"
             + (" Inside a function type two refinements of one base fit "
                "only where they state the same predicate: whether one "
                "implies the other is the verifier's to decide, of a value "
                "at a flow, and a function type's positions hold none."
                if both_refined else "")),
            rationale=(
                "A function type is contravariant in its parameters and "
                "covariant in its result (spec §2.8 rule 5): a function "
                "value fits it only if it accepts every value the type's "
                "parameter admits and guarantees the result the type "
                "promises.  The narrowing the checker permits for a value "
                "(an `Int` where a `Nat` or a refinement is expected) is "
                "obligated and checked where the value is; inside a "
                "function type there is none: an argument is the caller's "
                "to check, at the call, and a result the function's own, on "
                "its return."),
            fix=fix,
            spec_ref='Chapter 2, Section 2.8 "Subtyping Rules"',
            error_code="E190",
        )
        return True

    def _holder_rewrite(self, value_ty: Type, position_ty: Type) -> str:
        """What else a program changes where a data type *value_ty* holds
        the function a fix rewrites: every place that writes that
        type, which the rewritten function no longer fits, or the type of an
        arm or an element whose join it is.  Nothing where no
        data type holds it, or where *position_ty* leaves a variable open,
        which no program writes."""
        if (not isinstance(base_type(value_ty), AdtType)
                or self._leaves_open(position_ty)):
            return ""
        return (f"  Where the program writes a type for the value that "
                f"holds it, `{self._shown(value_ty)}` here, or for an arm or "
                f"an element that value comes from, write "
                f"`{self._shown(position_ty)}`.")

    def _holder_argument(self, value_ty: Type, position_ty: Type) -> str:
        """What else a program changes where the data type of
        :meth:`_holder_rewrite` holds a value of the argument the rewrite
        changes beside the function: a constructor call takes its type from
        that value, so the value is bound at the new type first
        (:meth:`_refuse_call_instance`).  Nothing where the holder's own
        type, turned round, fits: it then holds functions alone."""
        value, position = base_type(value_ty), base_type(position_ty)
        if (not isinstance(value, AdtType) or self._leaves_open(position_ty)
                or is_formal_subtype(position, value, self.env.parts_at)):
            return ""
        return (f"  Where a constructor call builds that value from an "
                f"argument that makes it `{self._shown(value_ty)}`, bind the "
                f"argument with a `let` first, at the type "
                f"`{self._shown(position_ty)}` holds there.")

    def _refuse_call_instance(
        self, node: ast.Expr | ast.Pattern | ast.TypeExpr, value_ty: Type,
        position_ty: Type, found: UnfitFunctionValue, gave: str,
    ) -> bool:
        """E190 where the function's own type fits *position_ty* and the
        type of the constructor call that holds it does not: the call has
        the type another of its arguments gives it (spec §5.9), as
        `Pair(@Nat.0, fn(@Int -> @Int) ...)` is a `Pair<Nat>`.  Said of the
        call, whose argument is what the fix changes; True where it
        reported."""
        if isinstance(node, ast.TypeExpr):
            return False
        within: ast.Expr | None
        if isinstance(node, ast.Pattern):
            within = (self._match_scrutinee[0]
                      if self._match_scrutinee is not None else None)
        else:
            within = node
        types = self.node_semantic_types or {}
        for call in fold.walk(within) if within is not None else ():
            if not isinstance(call, ast.ConstructorCall):
                continue
            info = self.env.lookup_constructor(call.name)
            made = types.get(call.node_id or -1)
            if (info is None or not info.field_types
                    or not isinstance(made, AdtType)):
                continue
            has = dict(zip(info.parent_type_params or (), made.type_args))
            for wants in self._instances_met(
                    info, made, value_ty, position_ty, found):
                fields = [(arg, types.get(arg.node_id or -1),
                           substitute(ty, has), substitute(ty, wants))
                          for arg, ty in zip(call.args, info.field_types)]
                own = next((ty for _, ty, held, wanted in fields
                            if ty is not None and holds_function(held)
                            and unfit_function_value(
                                held, wanted, self.env.parts_at) is not None
                            and is_subtype(ty, wanted, self.env.parts_at)),
                           None)
                other = next(((arg, held, wanted)
                              for arg, _, held, wanted in fields
                              if not holds_function(held) and held != wanted
                              and is_subtype(held, wanted, self.env.parts_at)
                              and self._writes_as(wanted) is not None), None)
                if own is None or other is None:
                    continue
                arg, held, wanted = other
                text = span_text(self.source, arg.span)
                if text is None:
                    text = format_expr_canonical(arg)
                self._error(
                    node,
                    f"The constructor call that holds a function value of "
                    f"type {self._shown(own)} has type "
                    f"{self._shown(made)}: its argument `{text}` has "
                    f"type {self._shown(held)}, which gives the call that "
                    f"type, so the function is held as a "
                    f"{self._shown(found.value)}.  Where it is used, {gave} "
                    f"gives it the type {self._shown(found.position)}, and "
                    f"the one does not fit the other.",
                    rationale=(
                        "A constructor call takes its type from its "
                        "arguments, not from where its value goes.  A "
                        "function type is contravariant in its parameters "
                        "and covariant in its result (spec §2.8 rule 5), "
                        "so a function held at one type is not taken at "
                        "one that hands it more values or promises a "
                        "narrower result."),
                    fix=(f"Bind the argument at `{self._shown(wanted)}` "
                         f"before the call, `let @{self._shown(wanted)} = "
                         f"{text};`, and pass the slot it binds in place of "
                         f"`{text}`.  The binding renumbers the slots of its "
                         f"type that the rest of the block reads."),
                    spec_ref='Chapter 2, Section 2.8 "Subtyping Rules"',
                    error_code="E190",
                )
                return True
        return False

    def _instances_met(
        self, info: ConstructorInfo, made: AdtType, value_ty: Type,
        position_ty: Type, found: UnfitFunctionValue,
    ) -> Iterator[dict[str, Type]]:
        """The type arguments the constructor *info*'s data type is wanted
        at, where a call of it of type *made* stands in a pair of types: at
        each place *value_ty* holds *made*, what *position_ty* has there,
        and, where the pair is the function's own, what gives the field
        that holds it the position's type."""
        params = info.parent_type_params or ()
        pairs = [(value_ty, position_ty)]
        while pairs:
            a, b = map(base_type, pairs.pop())
            if not (isinstance(a, AdtType) and isinstance(b, AdtType)
                    and a.name == b.name):
                continue
            if a == made:
                yield dict(zip(params, b.type_args))
            pairs.extend(zip(a.type_args, b.type_args))
        if isinstance(base_type(value_ty), FunctionType):
            for ty in info.field_types or ():
                if isinstance(base_type(ty), FunctionType):
                    met: dict[str, Type] = {}
                    self._unify_for_inference(ty, found.position, met)
                    yield {**dict(zip(params, made.type_args)), **met}

    def _refuse_never_result(
        self, node: ast.Expr | ast.Pattern | ast.TypeExpr, value_ty: Type,
        position_ty: Type, gave: str, declare: str, *, value_node: bool,
        own_error: bool,
    ) -> bool:
        """E193 at *node*, where a function value whose result is `Never`
        meets a function type whose result has a value (`never_result`,
        #1909); True where it reported.  The arguments are
        `_refuse_unfit_function_value`'s, and so is the condition: where
        the rest of the pair does not fit either, the flow's own mismatch
        is reported instead."""
        found = never_result(value_ty, position_ty, self.env.parts_at)
        if found is None:
            return False
        if (own_error and not contains_typevar(value_ty)
                and not contains_typevar(position_ty)
                and not fits_narrowing_aside(
                    value_ty, position_ty, self.env.parts_at,
                    never_aside=True)):
            return False
        never = self._shown(found.never.return_type)
        wanted = self._shown(found.valued.return_type)
        nested = base_type(value_ty) is not found.never
        held = self._holder_rewrite(value_ty, position_ty)
        if isinstance(node, ast.TypeExpr):
            fix = (f"{declare[:1].upper()}{declare[1:]}, "
                   f"`{self._shown(value_ty)}`, named by a type alias where "
                   f"it holds a function type.")
        elif found.handed:
            fix = (f"Declare the closure's parameter at the function type "
                   f"the position hands it, whose result is `{never}`: a "
                   f"call of it fits any type.{held}")
        else:
            wrapper = (self._eta_wrapper(node, found.valued)
                       if value_node and not nested else None)
            wrap = (f"  Or wrap the value in a closure of the position's "
                    f"type: `{wrapper}`." if wrapper is not None else "")
            states = (f"the type the position states, `{wanted}` with the "
                      f"variable the call leaves open given a type"
                      if self._leaves_open(found.valued.return_type)
                      else f"`@{wanted}`, the type the position states")
            fix = (f"Declare the closure's result as {states}: a body that "
                   f"never returns fits any result.{wrap}{held}")
        shown = (f"A function value of type {self._shown(found.never)}"
                 if not nested else
                 f"A value of type {self._shown(value_ty)}")
        meets = ("" if not nested else
                 f"  At a parameter it is handed a function of type "
                 f"{self._shown(found.never)} where it takes one of type "
                 f"{self._shown(found.valued)}." if found.handed else
                 f"  Inside it, a function of type "
                 f"{self._shown(found.never)} stands where one of type "
                 f"{self._shown(found.valued)} is expected.")
        self._error(
            node,
            (f"{shown} is used where {gave} gives it the type "
             f"{self._shown(position_ty)}.{meets}  A function whose result "
             f"is `{never}` never returns, and cannot stand where one that "
             f"returns a value is called."),
            rationale=(
                "`Never` fits every type as the type of an expression, since "
                "the code around it is not reached.  A function type's "
                "result is part of how a function value is called, so a "
                "function type whose result is `Never` is no subtype of one "
                "whose result has a value (spec §2.8 rule 5).  A function "
                "that never returns has one form there: its result declared "
                "as the type the position states."),
            fix=fix,
            spec_ref='Chapter 2, Section 2.8 "Subtyping Rules"',
            error_code="E193",
        )
        return True

    def _refuse_never_beside(
        self, node: ast.Expr, ty: Type,
        others: Sequence[tuple[ast.Expr, Type]], sibling: str,
    ) -> bool:
        """E193 for a join that holds no one type for *node*, of type *ty*,
        and one of *others*, where a function value whose result is `Never`
        meets one whose result has a value (#1909): at whichever of the two
        never returns.  *sibling* names the other; True where it
        reported."""
        def written(e: ast.Expr) -> ast.Expr:
            return e.expr if isinstance(e, ast.Block) else e

        return any(
            self._refuse_never_result(written(at), own, beside, sibling, "",
                                      value_node=False, own_error=True)
            for other, other_ty in others
            for at, own, beside in ((node, ty, other_ty),
                                    (other, other_ty, ty)))

    def _eta_wrapper(self, node: ast.Expr | ast.Pattern,
                     fn: FunctionType) -> str | None:
        """A closure of type *fn* that applies the function value the slot
        *node* holds, for E190's fix where the value is not written in
        place (#1819): `fn(@Int -> @Nat) effects(pure) { apply_fn(@F.0,
        @Int.0) }`.  None where *node* is not a slot or a part of *fn* is
        not written."""
        if not isinstance(node, ast.SlotRef):
            return None
        header = self._written_header(fn)
        if header is None:
            return None
        # A `Future<Unit>` erases to no local a slot can read (E182): such
        # a wrapper would not check, so the fix gives none.
        if any(erases_to_unit(p) and not _is_unit(p) for p in fn.params):
            return None
        slots = self._rewrite_slots(list(fn.params))
        if slots is None or node.type_name in slots:
            return None
        # A `Unit` parameter is passed as `()`: it has no local to read
        # (E182), and its declaration keeps the other slots' indices.
        args = [format_expr_canonical(node)] + [
            "()" if _is_unit(p) else f"@{s}.{slots[j + 1:].count(s)}"
            for j, (s, p) in enumerate(zip(slots, fn.params))]
        return f"{header} {{ apply_fn({', '.join(args)}) }}"

    def _written_header(self, fn: FunctionType) -> str | None:
        """A closure header of type *fn* as the fix writes it,
        `fn(@Int, @Pos -> @Nat) effects(pure)`, each type from
        `_writes_as`.  None where a part is in no program as written, or
        where a parameter or the result is a function type, which a header
        does not write out in place (`@fn(Int -> Int) effects(pure)` does
        not parse)."""
        params = [self._writes_as(p) for p in fn.params]
        result = self._writes_as(fn.return_type)
        effect = written_effect(fn.effect, self.env.type_params)
        if (result is None or effect is None  # pragma: no mutate — defensive: a part no program writes (an open variable) leaves the fix with no header
                or None in params):
            return None
        if any("fn(" in (t or "") for t in (*params, result)):
            return None
        declared = ", ".join(f"@{p}" for p in params)
        return f"fn({declared} -> @{result}) {effect}"

    def _rewrite_slots(
            self, params: Sequence[ast.TypeExpr | Type]) -> list[str] | None:
        """The slot each parameter of a header E190's fix writes is read
        by, by the compiler's own rule (`naming.slot_name`): a parameter the
        program wrote, as written (an alias by its name, a refinement
        written in place by its base), and one the fix writes from a type,
        as `type_expr_of` writes it.  None where one has no written form."""
        env = self._naming_env()
        out: list[str] = []
        for p in params:
            te = (p if isinstance(p, ast.TypeExpr)
                  else type_expr_of(p, self.env.type_params))
            if te is None:
                return None
            out.append(naming.slot_name(te, env))
        return out

    def _shown(self, ty: Type) -> str:
        """*ty* as written, a refinement with its predicate, where it can be
        written, and as `pretty_type` shows it otherwise."""
        return self._writes_as(ty) or pretty_type(ty)  # pragma: no mutate — defensive: every type E190 shows is one a declaration, a closure header or an argument writes, so `_writes_as` gives its text; with `pretty_type(None)` here every cell of the instrument passes

    def _unfit_call_source(
        self,
        call: tuple[FunctionInfo, int, Sequence[Type | None]],
        found: UnfitFunctionValue,
        index_at: int,
        cp: str,
        pp: str,
        gave: str,
        other: str,
    ) -> tuple[str, str]:
        """E190's *gave* and *other* at a call's argument: where the
        callee's declared parameter is a function type whose parameter
        *index_at* is a type variable, the instance and the argument that
        fixed it, and that argument at the type that fixes the variable at
        *cp*; otherwise *gave* and *other* unchanged.  The variable stands
        outside every function type only in another argument's parameter,
        never in the closure's own."""
        info, index, arg_types = call
        declared = base_type(info.param_types[index])
        if not (info.forall_vars and isinstance(declared, FunctionType)
                and len(declared.params) == len(found.position.params)):
            return gave, other
        var = declared.params[index_at]
        if not isinstance(var, TypeVar):
            return gave, other
        shown = strip_builtin_typevar_marker(var.name)
        for j, (pt, at) in enumerate(zip(info.param_types, arg_types)):
            if at is None or not _mentions_outside_functions(pt, var.name):
                continue
            fixed = pretty_type(substitute(pt, {var.name: TypeVar(cp)}))
            return (f"'{info.name}', instantiated at `{shown} = {pp}` by "
                    f"argument {j} (`{self._shown(at)}`),",
                    f"pass argument {j} as `{fixed}`, which fixes `{shown}` "
                    f"at `{cp}`")
        return (f"'{info.name}', instantiated at `{shown} = {pp}`,",
                f"fix `{shown}` at `{cp}` by the type of an argument or of "
                f"the result")

    @staticmethod
    def _nonzero_test(expr: ast.Expr, ty: Type | None) -> ast.Expr | None:
        """A Bool predicate over the site's own numeric operand *expr*, of
        type *ty*: ``expr > 0`` (``> 0.0`` for a ``Float64``), for a fix
        whose example is computed from the site (#1763); ``None`` where
        *expr* is not numeric.  The example is written by the canonical
        formatter, which groups each operand as the parser does."""
        base = base_type(ty) if ty is not None else None
        zero: ast.Expr
        if base in (INT, NAT):
            zero = ast.IntLit(0)
        elif base == FLOAT64:
            zero = ast.FloatLit(0.0)
        else:
            return None
        return ast.BinaryExpr(ast.BinOp.GT, expr, zero)

    def _predicate_fix(self, what: str, expr: ast.Expr, ty: Type,
                       clause: str) -> str:
        """E123 / E124's fix: *what* turned into a Bool predicate over the
        site's own operand (:meth:`_nonzero_test`), or the instruction with
        no example where none is computed (#1763)."""
        test = self._nonzero_test(expr, ty)
        if test is None:
            return (f"Turn {what} into a Bool-valued predicate, such as a "
                    f"comparison of the value with a bound.")
        return (f"Turn {what} into a Bool-valued predicate, such as a "
                f"comparison with zero: "
                f"`{clause}({format_expr_canonical(test)})`.")

    def _refinement_predicate_fix(self, te: ast.RefinementType,
                                  ty: Type) -> str:
        """E126's fix: the refinement with its predicate compared with zero
        (:meth:`_nonzero_test`), written as the type it is; no example where
        none is computed (#1763)."""
        test = self._nonzero_test(te.predicate, ty)
        if test is None:
            return ("Turn the predicate into a Bool-valued expression over "
                    "the binder, such as a comparison of it with a bound.")
        written = ast.format_type(ast.RefinementType(te.base_type, test))
        return (f"Turn the predicate into a Bool-valued expression over the "
                f"binder, such as a comparison with zero: `{written}`.")

    def _param_measure(self, fn: ast.FnDecl,
                       inherited: Collection[str] = ()) -> str | None:
        """A measure over *fn*'s own parameter, for a fix whose example is
        computed from the site (#1763): its most recent ``@Nat``, else
        ``@Int``, else one of a data type, else ``array_length`` of an
        array, each by the slot reference the body uses for it; ``None``
        where it has none of them."""
        refs = _param_refs(fn)
        for want in ("Nat", "Int"):
            if want in refs:
                return f"@{want}.0"
        # A type parameter named as a data type is the parameter in this
        # signature, and a type parameter is no measure (E127; PR 1859
        # review): the function's own and, in a `where` helper, the ones it
        # inherits (*inherited*, for a site outside the function's scope,
        # as the whole-program recursion pass is), every one in scope.
        params = (set(self.env.type_params) | set(fn.forall_vars or ())
                  | set(inherited))
        for name in refs:
            head = name.split("<", 1)[0]
            if (head in self.env.data_types and head not in ("Array",)
                    and head not in params):
                return f"@{name}.0"
        for name in refs:
            if name.startswith("Array<"):
                return f"array_length(@{name}.0)"
        return None

    def _error(self, node: ast.Node, description: str, *,
               rationale: str = "", fix: str = "",
               spec_ref: str = "", severity: str = "error",
               error_code: str = "") -> None:
        """Record a type error diagnostic, placed at *node*
        (:meth:`_placement`)."""
        if severity == "error":
            # Counted before the duplicate collapse below: a synthesis that
            # met an error is one, whether or not the error was new (#1812).
            self._errors_raised += 1  # pragma: no mutate (equivalent: its one reader, `_synth_held`, asks only whether the count moved, `== before`, and `-= 1` or `+= 2` moves it exactly when `+= 1` does; measured, #1812)
        span = self._placement(node)
        placed = locate_at(self.file, self.source, span)
        loc = placed["location"]
        # Collapse an exact-duplicate (same code, file, position, severity,
        # and message) to a single entry — see `_seen_diag_keys`.
        key = (
            error_code, str(loc.file), str(loc.line),
            str(loc.column), severity, description,
        )
        if key in self._seen_diag_keys:
            return
        self._seen_diag_keys.add(key)
        self._diag_keys_added.append(key)
        # A module's data type is typed by its identity (#1694); a reader is
        # shown the type's name.
        description, rationale, fix = display_type_names(
            description, rationale, fix)
        self.errors.append(Diagnostic(
            description=description,
            **placed,
            rationale=rationale,
            fix=fix,
            spec_ref=spec_ref,
            severity=severity,
            error_code=error_code,
        ))

    def _literal_range_error(
        self, node: ast.Node, description: str, *,
        rationale: str, fix: str, contextual: bool,
    ) -> None:
        """Emit E149 for *node*, keeping ONE verdict per literal.

        An integer literal can be synthesised more than once — a
        refinement predicate's operands are typed with no expected type
        first and against the refined base afterwards — and the two
        passes answer with different bounds, so a single mistake drew
        two E149s naming the i64 bound and ``@Byte``'s (PR #1282 review).
        ``_error``'s duplicate collapse cannot see it: the messages
        differ, which is precisely the problem.

        The unconstrained pass is provisional.  It reports the i64 bound
        because nothing has told it the target type, not because i64 is
        the target — so a later CONTEXTUAL verdict supersedes it rather
        than joining it, and the earlier diagnostic is withdrawn.  The
        reverse never happens: a guess does not overrule knowledge, and
        an unconstrained verdict arriving second is dropped.  When the
        unconstrained verdict is the only one, it stands — that is the
        #812 gate, and silencing it would reopen the soundness hole.
        """
        prior = self._literal_range_verdict.get(id(node))
        withdrawn: Diagnostic | None = None
        if prior is not None:
            earlier, was_contextual = prior
            if was_contextual or not contextual:
                return
            # Contextual supersedes provisional: withdraw the guess.  Its
            # `_seen_diag_keys` entry stays, so the withdrawn message
            # cannot reappear from a third synthesis of the same literal.
            if earlier in self.errors:
                self.errors.remove(earlier)
                withdrawn = earlier
        before = len(self.errors)
        self._error(
            node, description, rationale=rationale, fix=fix,
            spec_ref='Chapter 4, Section 4.2 "Literals"',
            error_code="E149",
        )
        if len(self.errors) > before:
            self._literal_range_verdict[id(node)] = (
                self.errors[-1], contextual,
            )
        elif withdrawn is not None:
            # The contextual message was byte-identical to the withdrawn
            # provisional one, so the `_seen_diag_keys` entry kept above
            # suppressed it — and the withdrawal has just removed the only
            # verdict this literal had (PR #1283 review).  Put it back: the
            # rule is ONE verdict per literal, never zero, because zero
            # re-opens the #812 gate silently.  The restored diagnostic is
            # recorded as CONTEXTUAL, since that is the verdict now
            # standing; a later unconstrained synthesis is still dropped.
            self.errors.append(withdrawn)
            self._literal_range_verdict[id(node)] = (withdrawn, contextual)

    def _placement(self, node: ast.Node) -> ast.Span | None:
        """Where a diagnostic reported at *node* is placed: its span, or,
        for a piped call the report is about (:meth:`_about_the_call`), its
        stage — the call written on the right of `|>` (`ast._stage`).

        A piped call's span is the pipe's, so in `a |> f() |> g()` the call
        `g` begins at `a`.  A diagnostic about the call itself, which its
        own check reports, names the stage at fault and quotes the line it
        is written on, as `main` placed it.  One its context reports about
        the call's value — a `let` declared at another type, an argument of
        the wrong type — is about the whole expression and stays where the
        value begins, at the pipe."""
        return ast.report_span(
            node, about_the_call=id(node) in self._calls_reported_on)

    @contextmanager
    def _about_the_call(self, node: ast.Node) -> Iterator[None]:
        """What is reported at *node* inside this block is about the call
        *node* itself (:meth:`_placement`).

        The call checks run inside one (`calls._reported_at_the_stage`),
        and so do the reports about a call made after the checking, by the
        walks over the checked program (the call graph's contract cycles,
        a handler clause's operations)."""
        self._calls_reported_on.append(id(node))
        try:
            yield
        finally:
            self._calls_reported_on.pop()

    # -----------------------------------------------------------------
    # Pass 2: Checking
    # -----------------------------------------------------------------

    def check_program(self, program: ast.Program) -> None:
        """Entry point: register modules, then local declarations, then check."""
        self._names = self._bind(program, frozenset())
        self._take_type_names(self._names.types.get(self._namespace_owner(), {}))
        # #1731: known before the import rail asks for a suggestion;
        # `_register_all` sets the same for a module's own checker.
        from vera.checker.registration import _declared_names
        self._namespace_names = _declared_names(program)
        self._register_modules(program)  # C7b: cross-module imports
        self._register_all(program)  # local declarations shadow imports
        self._binding = self._bind_calls(program)
        self._declared_module_path, self._own_module_path = (
            self._own_module_paths(program))
        self._refused_builtin_fn_names = frozenset(
            tld.decl.name for tld in program.declarations
            if isinstance(tld.decl, ast.FnDecl)
            and id(tld.decl) in self._refused_decl_ids
            and tld.decl.name in builtin_reject_names())
        # #991 checker leg: pin each LOCAL top-level function's own info so
        # the scoped lookup prefers it over a nested helper of the same name
        # that clobbered the flat registry (helpers register last) — the
        # checker then resolves helper calls exactly as the verifier and
        # codegen do.  Refused declarations stay out: a built-in
        # redefinition (the built-in is canonical, #815), and a surplus
        # declaration of a name (the first is canonical, #1433).
        for tld in program.declarations:
            decl = tld.decl
            if (isinstance(decl, ast.FnDecl)
                    and id(decl) not in self._refused_decl_ids):
                self._top_level_fn_infos[decl.name] = self._fn_info_for_decl(
                    decl, visibility=tld.visibility,
                )
        # #1307/#1383: which declaration owns each `where`-helper name, over
        # THIS program and every module it resolves.  A helper is local to
        # its parent whichever file it is written in — it carries no
        # visibility, so the import injection never offers it — and the
        # importer's bare call therefore resolves to nothing on both tables.
        # Indexing the module graph is what lets the diagnostic say so:
        # across a file boundary E200's "define it in this file" is worse
        # advice than within one, because the name IS declared, IS visible
        # in the imported source, and cannot be imported (E150).
        self._where_helper_parents = {}
        for label, decls in self._helper_index_sources(program):
            for name, parents in where_helper_parents(decls).items():
                owners = self._where_helper_parents.setdefault(name, set())
                owners.update(
                    f"'{parent}'" if label is None
                    else f"'{parent}' in module '{label}'"
                    for parent in parents
                )
        # #1429: which `data` declarations this module refuses as NON-REGULAR,
        # settled BEFORE any body is checked.  Filling the set as declarations
        # were reached made the report depend on source ORDER: a `data` written
        # BELOW the function comparing its values was not yet in the set when
        # the `Eq` derivation ran, so E243 was recorded and the declaration
        # earned its E129 only afterwards — `['E243', 'E129']` for a program
        # that reads identically to the reader (PR #1432 re-verification).
        # Source order is not part of what a Vera program means, so it may not
        # be part of what the checker reports.  Derived from THIS program's own
        # declarations, one for one with the E129s `_check_data_regularity`
        # goes on to emit: pre-populating from the whole registry would also
        # silence the cascade for an imported irregular type, whose own
        # module's check is what should report it.
        regularity = self.env.regularity_index()
        for tld in program.declarations:
            decl = tld.decl
            if not isinstance(decl, ast.DataDecl):
                continue
            # The registry is keyed by the type's identity (#1694).
            identity = self._type_identity(decl.name)
            if (id(decl) not in self._refused_decl_ids
                    and identity in self.env.data_types
                    and not regularity.is_regular(identity)):
                self.env.refused_non_regular.add(identity)
        for tld in program.declarations:
            # #815/#1433: a refused declaration — a built-in redefinition
            # (E151) or a name's surplus declaration (E184) — is already
            # reported and not registered; skip checking its body so it isn't
            # re-checked against the canonical entry (which would emit bogus
            # diagnostics).  So is the body of a function whose helper was
            # refused, for the same reason one scope down.
            if (id(tld.decl) in self._refused_decl_ids
                    or id(tld.decl) in self._unchecked_body_ids):
                continue
            self._check_decl(tld.decl)
        self._check_recursion(program)

    def _check_recursion(self, program: ast.Program) -> None:
        """Spec §5.6 and §7.7.3 over the program's whole call graph (#1492).

        Every function on a cycle of calls, a self-call included, declares a
        `decreases` measure or names `Diverge` in its effect row (E137).  A
        contract or refinement predicate may not call back into its own
        function, directly or through other calls (E138, #1521): checking it
        would need the very specification it is checking.  The cycles come
        from :class:`~vera.callgraph.CallGraph`, which the verifier reads for
        the measure obligations, so the two agree on what is recursive.

        The graph reads what the check phase read (#1433, #815): a refused
        declaration adds no function and no call, so it draws its refusal
        alone, and a function whose body was skipped adds no call until the
        body is checked.
        """
        graph = CallGraph(
            (tld.decl for tld in program.declarations),
            refused=self._refused_decl_ids,
            unchecked=self._unchecked_body_ids,
            # #1558: a call by the file's own path is the bare call's twin.
            own_path=self._own_module_path,
        )
        # The type parameters a `where` helper inherits from the functions
        # it is declared in: this pass runs outside every function's scope,
        # so `_param_measure` is told them (PR 1859 review).
        inherited: dict[int, frozenset[str]] = {}

        def inherit(fn: ast.FnDecl, outer: frozenset[str]) -> None:
            inherited[id(fn)] = outer
            within = outer | frozenset(fn.forall_vars or ())
            for helper in fn.where_fns or ():
                inherit(helper, within)

        for tld in program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                inherit(tld.decl, frozenset())
        for fn in graph.unmeasured():
            others = [f"'{m.name}'" for m in graph.cycle(fn) if m is not fn]
            how = (f"it is on a call cycle with {', '.join(others)}"
                   if others else "it calls itself")
            self._error(
                fn,
                f"Function '{fn.name}' is recursive ({how}) but declares "
                f"neither a decreases() clause nor the Diverge effect.",
                rationale=(
                    "A function without Diverge in its effect row must be "
                    "proved to terminate, and a recursive one proves it "
                    "with a decreases() measure. Without one nothing shows "
                    "the recursion ends, and a function that never returns "
                    "would have its postcondition reported as verified. "
                    "This holds for every effect row, IO included."
                ),
                fix=(
                    f"Give '{fn.name}' a measure that strictly decreases on "
                    f"every recursive call and stays non-negative"
                    + (f", such as `decreases({measure})` where that "
                       f"parameter shrinks on every call."
                       if (measure := self._param_measure(
                           fn, inherited.get(id(fn), frozenset()))) else
                       ": a decreases() clause over a parameter that "
                       "shrinks on every call.")
                    + " Every function on the "
                    "cycle needs its own measure unless it declares Diverge. "
                    "If the recursion is not meant to end, as in a server or "
                    "read-eval loop, declare it: effects(<Diverge>), or "
                    "effects(<Diverge, IO>) with IO; every function that "
                    "calls it must declare Diverge too."
                ),
                spec_ref='Chapter 5, Section 5.6 "Recursive Functions"',
                error_code="E137",
            )
        for site in graph.spec_cycle_sites():
            if site.callee is site.caller:
                how = f"calls '{site.caller.name}' itself"
            else:
                how = (f"calls '{site.callee.name}', which leads back to "
                       f"'{site.caller.name}'")
            # About the call, after the checking: a piped call's is placed
            # at its stage (`_placement`).
            with self._about_the_call(site.call):
                self._error(
                    site.call,
                    f"A contract or refinement predicate of "
                    f"'{site.caller.name}' {how}.",
                    rationale=(
                        "A contract is the specification its function is "
                        "checked against, so it cannot be defined through that "
                        "function: checking it would need the specification it "
                        "is checking. The verifier has no finite meaning to give "
                        "it, and a run that evaluates it recurses without end."
                    ),
                    fix=(
                        f"State the property without calling back into "
                        f"'{site.caller.name}': write it over the parameters and "
                        f"the result directly, or call a separate specification "
                        f"function that does not reach '{site.caller.name}'."
                    ),
                    spec_ref='Chapter 6, Section 6.3.1 "Allowed in All Contracts"',
                    error_code="E138",
                )

    def _check_decl(self, decl: ast.Decl) -> None:
        """Check a single declaration."""
        if isinstance(decl, ast.FnDecl):
            self._check_fn(decl)
        elif isinstance(decl, ast.DataDecl):
            self._check_data(decl)
        elif isinstance(decl, ast.TypeAliasDecl):
            self._check_alias(decl)
        elif isinstance(decl, (ast.EffectDecl, ast.AbilityDecl)):
            # #861 (PR #876 review): op signatures CAN carry refinement
            # predicates (`op log({ @Int | P } -> ...)`), and registration
            # does not check them — `_register_effect` / `_register_ability`
            # only `_resolve_type` the signature, which wraps the base in
            # `RefinedType(base, predicate)` without ever typing the
            # predicate.
            self._check_op_signatures(decl)

    def _check_op_signatures(
        self, decl: ast.EffectDecl | ast.AbilityDecl,
    ) -> None:
        """Check refinement predicates in effect / ability op signatures
        (#861), with the declaration's type params in scope."""
        saved_params = dict(self.env.type_params)
        if decl.type_params:
            for tv in decl.type_params:
                self.env.type_params[tv] = TypeVar(tv)
        for op in decl.operations:
            # #1433: an operation registration refused (E184, E185) is not
            # checked, like any other refused declaration.
            if id(op) in self._refused_decl_ids:
                continue
            for param_te in op.param_types:
                self._check_refinement_predicates(param_te)
            self._check_refinement_predicates(op.return_type)
            self._check_state_forms(op)
        self.env.type_params = saved_params

    def _check_alias(self, decl: ast.TypeAliasDecl) -> None:
        """Check a type alias's refinement predicates (#861).

        Registration (`_register_alias`) resolves the alias's *base* but does
        not check any refinement predicate it carries.  Do that here, in the
        check phase, so predicates can reference other registered types and
        functions (e.g. `type SmallVia = { @Byte | ident(@Byte.0) < 10 }`).
        """
        saved_params = dict(self.env.type_params)
        if decl.type_params:
            for tv in decl.type_params:
                self.env.type_params[tv] = TypeVar(tv)
        self._check_refinement_predicates(decl.type_expr)
        self._check_state_forms(decl.type_expr)
        self.env.type_params = saved_params

    def _check_data(self, decl: ast.DataDecl) -> None:
        """Check an ADT declaration (invariant well-formedness)."""
        self._check_data_regularity(decl)
        # #861: a constructor field type may carry a refinement
        # (`data Wrap = Wrap({ @Int | @Int.0 > 0 })`); check its predicate
        # with the ADT's type params in scope.
        saved_field_params = dict(self.env.type_params)
        if decl.type_params:
            for tv in decl.type_params:
                self.env.type_params[tv] = TypeVar(tv)
        for ctor in decl.constructors:
            # #1433: nor is a constructor registration refused (E184, E158).
            if ctor.fields is not None and id(ctor) not in self._refused_decl_ids:
                for field_te in ctor.fields:
                    self._check_refinement_predicates(field_te)
                    self._check_state_forms(field_te)
        self.env.type_params = saved_field_params

        if decl.invariant is not None:
            # Push scope with constructor bindings for invariant checking
            self.env.push_scope()
            saved_params = dict(self.env.type_params)
            if decl.type_params:
                for tv in decl.type_params:
                    self.env.type_params[tv] = TypeVar(tv)

            self._check_state_forms(decl.invariant)
            inv_type = self._synth_expr(decl.invariant)
            if inv_type and not is_subtype(inv_type, BOOL, self.env.parts_at):
                self._error(
                    decl.invariant,
                    f"Invariant must be Bool, found {pretty_type(inv_type)}.",
                    rationale="Data type invariants are predicates that must "
                              "evaluate to Bool.",
                    fix="The invariant must be a Bool-valued predicate.  Note "
                        "that `data` invariants are not yet implemented (#686); "
                        "until then, express the constraint as a refinement "
                        "type over a real base type, e.g. "
                        "`type Positive = { @Int | @Int.0 > 0 };`.",
                    spec_ref='Chapter 2, Section 2.4.1 "ADT Invariants"',
                    error_code="E120",
                )

            self.env.type_params = saved_params
            self.env.pop_scope()

    def _check_data_regularity(self, decl: ast.DataDecl) -> None:
        """Refuse NON-REGULAR recursion in a `data` declaration (#1429).

        Read PER TYPE ARGUMENT of a recursive occurrence: each must be a
        bare parameter of the enclosing declaration, passed along unchanged,
        or closed with respect to those parameters.  `data List<T> { Cons(T,
        List<T>), Nil }` passes one along and `data Expr<T> { Lit(T),
        Add(Expr<Int>, Expr<Int>) }` closes one; `data Nest<T> {
        N(Nest<Option<T>>), Z }` does neither — `Option<T>` wraps the
        parameter, so the argument grows at every level and the chain
        `Nest<Int>` -> `Nest<Option<Int>>` -> `Nest<Option<Option<Int>>>`
        never repeats.

        Nothing downstream survives that.  Verification's datatype-group
        closure has no fixed point to reach, so `vera verify` produced no
        verdict for 67-76 s and then an `E699` internal compiler error; the
        SMT sort key doubles in SIZE per level for `Ne<Tuple<T, T>>`, so a
        bound on the NUMBER of instantiations is never even approached; and
        `==` on such a type recurses the CHECKER itself into a
        `RecursionError`, which is an `E699` before verification is reached at
        all — and one that DISCARDED this very diagnostic, until the command
        boundary learned to print what a dying pass had already recorded.
        Refusing the declaration closes all three at the one place the
        program says what it means, which is what DESIGN §0.2 asks for:
        explicit and decidable in preference to a silent cliff further down.

        MUTUAL recursion takes the same rule through the group rather than a
        second one: `data A<T> { CA(B<Option<T>>) }` with `data B<T> {
        CB(A<T>) }` is non-regular at the `B<Option<T>>` occurrence, and a
        per-declaration test that only looked for the declaration's own name
        would see nothing wrong with either half.

        The rule itself lives in :mod:`vera.regularity`, because the SMT layer
        asks it too — `verify()` is a public entry point whose check-clean
        precondition a library caller can violate, and when it is the walk
        does not return.  Two copies would be free to drift into one consumer
        refusing what the other models.
        """
        identity = self._type_identity(decl.name)
        found = self.env.regularity_index().irregular(identity)
        if found is None:
            return
        ctor_name, index, bad = found
        # The refusal is already in `env.refused_non_regular`: `check_program`
        # settles the whole set before any body is checked, which is what
        # makes the report independent of source order.  Recording it again
        # here would be dead — the one entry point that reaches this method
        # runs that pre-pass first, and a mutation removing this line left the
        # suite green while removing the pre-pass took it red.
        expected = tuple(
            self.env.data_types[identity].type_params or ()
        ) if identity in self.env.data_types else ()
        params = ", ".join(expected)
        # Built from the OCCURRENCE, with each growing argument unwrapped to
        # the parameter it wraps.  Taking the enclosing declaration's
        # parameters instead produced remedies that are not types — a
        # mixed-arity pair was told to write `Body` — and would misstate the
        # arity whenever the two members' parameter counts differ
        # (PR #1432 re-verification).
        remedy = suggested_occurrence(bad, expected, identity)
        # A permutation has no varying part to lift out — every argument is
        # already a bare parameter, just in the wrong position — so the
        # remedy is worded per shape (PR #1432 re-verification).
        grows = occurrence_grows(bad, expected)
        self._error(
            self._data_field_node(decl, ctor_name, index),
            f"Non-regular recursion in data declaration "
            f"'{decl.name}': the occurrence '{pretty_type(bad)}' does not "
            f"reuse this declaration's type parameters "
            f"({params if params else 'none'}) unchanged and in order.",
            rationale=(
                "A recursive occurrence may pass the enclosing "
                "declaration's type parameters along unchanged, or use "
                "arguments that do not mention them at all — `Expr<Int>`, "
                "`Body<Int>`, a zero-argument `Decl` — and either keeps the "
                "set of instantiations the type reaches finite.  An argument "
                "that wraps a parameter inside another type constructor "
                "grows at every level instead: `Nest<Int>`, "
                "`Nest<Option<Int>>`, `Nest<Option<Option<Int>>>`, so the "
                "chain never repeats and neither equality nor verification "
                "terminates over it.  An occurrence of the declaration's own "
                "name must also keep its parameters in their original "
                "positions; a permutation stays finite but multiplies — five "
                "parameters reach 610 instantiations — and the rule "
                "Chapter 2 states is reuse unchanged and in order."
            ),
            fix=(
                f"Instantiate the recursive occurrence as '{remedy}', or use "
                "an argument that does not mention this declaration's type "
                "parameters at all"
                + (
                    "; move the varying part into a field of its own, or "
                    "into a separate non-recursive type."
                    if grows else
                    ".  The arguments here are already this declaration's "
                    "own parameters — they are only out of order, and "
                    "nothing needs to move."
                )
            ),
            spec_ref='Chapter 2, Section 2.4 "Algebraic Data Types"',
            error_code="E129",
        )

    @staticmethod
    def _data_field_node(
        decl: ast.DataDecl, ctor_name: str, index: int,
    ) -> ast.Node:
        """The field's own TypeExpr, so the diagnostic points at the
        occurrence rather than at the whole declaration."""
        for ctor in decl.constructors:
            if ctor.name == ctor_name and ctor.fields is not None:
                if index < len(ctor.fields):
                    return ctor.fields[index]
        return decl  # pragma: no cover — the registry mirrors the AST

    def _check_fn(self, decl: ast.FnDecl) -> None:
        """Check a function declaration."""
        saved_params = dict(self.env.type_params)
        saved_return = self.env.current_return_type
        saved_effect = self.env.current_effect_row
        saved_effect_order = self.env.current_effect_order
        saved_row_owner = self._row_owner
        # #991 checker leg: this function's frame joins the lexical scope
        # stack for the duration of its body, contracts, AND its where-helper
        # recursion (step 8) — a helper's body must see this function's
        # helpers as ancestors.  Popped alongside the step-9 restores below
        # (the same non-finally discipline as the type-param save/restore:
        # an exception here aborts check_program entirely, so a leaked frame
        # is unobservable).
        self._fn_scope_stack.append(decl)

        # 1. Bind forall type parameters
        if decl.forall_vars:
            for tv in decl.forall_vars:
                self.env.type_params[tv] = TypeVar(tv)

        # 1b. Validate ability constraints
        if decl.forall_constraints:
            for constraint in decl.forall_constraints:
                # E180: ability must exist
                if (constraint.ability_name in self._refused_import_names
                        and constraint.ability_name not in self.env.abilities):
                    pass  # the import's E192 is the error it owes (#2050)
                elif not self.env.abilities.get(constraint.ability_name):
                    self._error(
                        constraint,
                        f"Unknown ability '{constraint.ability_name}' "
                        f"in constraint.",
                        rationale="Ability constraints must reference a "
                                  "declared ability.",
                        fix=f"Declare 'ability "
                            f"{constraint.ability_name}<T> {{ ... }}' "
                            f"or use a built-in ability like Eq.",
                        spec_ref='Chapter 9, Section 9.8 "Abilities"',
                        error_code="E180",
                    )
                elif not ability_lowerable(constraint.ability_name):
                    # `vera.lowering` rule 4 (#1499): a user ability's
                    # constraint has no lowering at any instantiation.
                    self._refuse_unlowerable_ability(
                        constraint, constraint.ability_name)
                # E181: type var must be declared in forall
                if (decl.forall_vars is None
                        or constraint.type_var not in decl.forall_vars):
                    self._error(
                        constraint,
                        f"Constraint references undeclared type variable "
                        f"'{constraint.type_var}'.",
                        rationale="Type variables in constraints must be "
                                  "declared in the forall clause.",
                        fix=f"Add '{constraint.type_var}' to the forall "
                            f"clause: forall<{constraint.type_var} where "
                            f"{constraint.ability_name}"
                            f"<{constraint.type_var}>>",
                        spec_ref='Chapter 9, Section 9.8 "Abilities"',
                        error_code="E181",
                    )

        # 2. Resolve parameter and return types
        param_types = tuple(self._resolve_type(p) for p in decl.params)
        return_type = self._resolve_type(decl.return_type)
        # #1215: the row AND its source order, from one resolution — a bare op
        # name declared by two effects in this row binds the first in SOURCE
        # order, which the frozenset alone cannot say.  The function's own
        # row: `vera.lowering` rule 6 refuses a row variable here.
        effect_row, effect_order = self._resolve_effect_row_ordered(
            decl.effect, declaration=True)
        # `vera.lowering` rule 2 (#1512) over the row's State / Exn cells.
        self._check_row_cells(decl.effect, effect_order)

        # 2b. Check refinement predicates written directly in the signature —
        # a refinement can reach a param / return via a type argument, e.g.
        # `@Array<{ @Int | @Int.0 > 0 }>` (#861).  Type params are already in
        # scope from step 1.  A signature is checked where no function's row
        # is in force (#1702): a top-level one is checked between functions,
        # and a `where` helper's, checked after its parent's body, would be
        # held to the parent's row.  Step 3 installs this function's own.
        self.env.current_effect_row = None
        self.env.current_effect_order = ()
        self._effect_ops_used = set()
        self._row_owner = None
        for param_te in decl.params:
            self._check_refinement_predicates(param_te)
        self._check_refinement_predicates(decl.return_type)
        self._check_effect_refinements(decl.effect)
        for part in (*decl.params, decl.return_type, decl.effect):
            self._check_state_forms(part)

        # 3. Set context
        self.env.current_return_type = return_type
        self.env.current_effect_row = effect_row
        self.env.current_effect_order = effect_order
        self._effect_ops_used = set()
        self._row_owner = (f"the effects clause of '{decl.name}'", effect_row)

        # 4. Push scope and bind parameters
        self.env.push_scope()
        param_slot_names: set[str] = set()
        for i, (param_te, param_ty) in enumerate(
                zip(decl.params, param_types)):
            tname = self._type_expr_to_slot_name(param_te)
            param_slot_names.add(tname)
            self.env.bind(tname, param_ty, "param")

        # 5. Check contracts
        for contract in decl.contracts:
            self._check_state_forms(
                contract, postcondition=isinstance(contract, ast.Ensures))
            self._check_contract(contract, decl)

        # 6. Check body (pass return type as expected for bidirectional)
        self._check_state_forms(decl.body)
        body_type = self._synth_expr(decl.body, expected=return_type)
        if body_type and not isinstance(body_type, UnknownType):
            if (not is_subtype(body_type, return_type, self.env.parts_at)
                    and not self._refuse_unfit_function_value(
                        decl.body.expr, body_type, return_type,
                        f"the return type of '{decl.name}'",
                        f"declare the return type of '{decl.name}' at")):
                self._error(
                    decl.body,
                    f"Function '{decl.name}' body has type "
                    f"{pretty_inferred_type(body_type)}, expected "
                    f"{pretty_type(return_type)}.",
                    rationale="The function body's type must match the "
                              "declared return type.",
                    fix="Change the return type or adjust the body "
                        "expression.",
                    spec_ref='Chapter 5, Section 5.2 "Function Declaration Syntax"',
                    error_code="E121",
                )

        # 7. Check effect compliance (basic)
        if isinstance(effect_row, PureEffectRow) and self._effect_ops_used:
            ops_str = ", ".join(sorted(self._effect_ops_used))
            self._error(
                decl,
                f"Pure function '{decl.name}' performs effect operations: "
                f"{ops_str}.",
                rationale="Functions declared with effects(pure) cannot "
                          "call effect operations.",
                fix=f"Declare the appropriate effects, e.g. "
                    f"effects(<{next(iter(self._effect_ops_used), '...')}>).",
                spec_ref='Chapter 5, Section 5.5 "Effect Declaration"',
                error_code="E122",
            )

        # 7b. #1233: a handler-clause State operation code generation cannot
        #     lower is refused here rather than skipped at compile.  Asked
        #     while this function's frame is on the scope stack, so a bare
        #     `get` owned by a declaration of that name is told apart from
        #     the operation exactly as the call itself was.
        self._check_clause_op_addressing(decl)

        # 8. Check where-block functions.
        #    Pop the parent's VALUE-slot scope FIRST so a helper body cannot
        #    resolve the outer function's parameter slots (#969).  spec §5:
        #    where-helpers are always local to the parent and carry their own
        #    mandatory contracts over their own params; an implicit outer-frame
        #    capture would move a value across a contract boundary uncontracted
        #    (DESIGN principles 2 and 5).  The backends already compile each
        #    helper param-rooted, so a body @T.n reaching an outer slot passed
        #    check + verify then crashed compile with a dangling-slot E699.
        #    Now it is an ordinary E130.  Parent TYPE params stay in scope
        #    (restored below, after the loop), matching spec §5's intent that
        #    a generic parent's helpers may be written over @T.  Note the
        #    retention is not load-bearing for resolution today — an absent
        #    type name falls through to the opaque AdtType branch in
        #    _resolve_named_type and monomorphization is call-site-driven —
        #    so no test fails if it is removed; it is kept as the semantics
        #    the spec states.
        self.env.pop_scope()
        if decl.where_fns:
            # Record the parent's param slot types so a failed slot resolution
            # of one of them inside a helper body carries the pass-as-argument
            # hint instead of the generic lower-index hint.
            self._where_helper_outer_tnames.append(frozenset(param_slot_names))
            try:
                for wfn in decl.where_fns:
                    # #815/#1433: skip a refused where-helper — one
                    # redefining a built-in (E151) or repeating a name its
                    # block already declares (E184).  It is not registered,
                    # so re-checking would resolve its body against the
                    # canonical entry.  A helper whose OWN helper was refused
                    # is registered, but its body is skipped for the same
                    # reason.
                    if (id(wfn) in self._refused_decl_ids
                            or id(wfn) in self._unchecked_body_ids):
                        continue
                    self._check_fn(wfn)
            finally:
                self._where_helper_outer_tnames.pop()

        # 9. Restore context
        self._fn_scope_stack.pop()
        self.env.type_params = saved_params
        self.env.current_return_type = saved_return
        self.env.current_effect_row = saved_effect
        self.env.current_effect_order = saved_effect_order
        self._row_owner = saved_row_owner

    def _helper_index_sources(
        self, program: ast.Program,
    ) -> list[tuple[str | None, list[ast.FnDecl]]]:
        """(module label, function declarations) for the helper index.

        ``None`` labels this program's own declarations; a resolved
        module is labelled by its dotted path, so E178 can name the file
        the helper lives in.  Transitive modules are included: their
        helpers are no more callable here than a direct import's, and a
        bare call to one fails codegen the same way.
        """
        sources: list[tuple[str | None, list[ast.FnDecl]]] = [(
            None,
            [tld.decl for tld in program.declarations
             if isinstance(tld.decl, ast.FnDecl)],
        )]
        for mod in self._resolved_modules or ():
            sources.append((
                ".".join(mod.path),
                [tld.decl for tld in mod.program.declarations
                 if isinstance(tld.decl, ast.FnDecl)],
            ))
        return sources

    def _fn_info_for_decl(
        self, decl: ast.FnDecl, visibility: str | None = None,
    ) -> FunctionInfo:
        """Build (memoized) the :class:`FunctionInfo` for a specific FnDecl,
        bypassing the flat, last-wins ``env.functions`` registry (#991).

        The checker twin of the verifier's method of the same name: the
        scoped lookup resolves a same-named ``where``-helper to the exact
        decl in scope, not whichever one registered last.  Reuses the shared
        ``build_fn_info`` so the resolved signature is byte-for-byte what
        ``register_fn`` would have stored.  Keyed on ``(id, visibility)`` so
        a cache hit can never return an info built for another visibility.
        """
        key = (id(decl), visibility)
        info = self._scoped_fn_info_cache.get(key)
        if info is None:
            from vera.registration import build_fn_info
            info = build_fn_info(
                self.env, decl,
                self._resolve_type, self._resolve_effect_row,
                visibility=visibility,
            )
            self._scoped_fn_info_cache[key] = info
        return info

    def _bind_calls(self, program: ast.Program) -> Binding:
        """The resolver pass over *program* (#1694), as this check sees it.

        Bound after registration, with every declaration this check and each
        module's registration refused (E151, E184), so a refused declaration
        takes no name on a refused program either: each call binds where the
        checker's resolution put it before the binding replaced it (the gate
        that measured the two over the corpus and the suite found them
        identical on every accepted program).
        """
        refused: set[int] = set(self._refused_decl_ids)
        for reg in (self._module_registration_cache or {}).values():
            refused |= reg.checker._refused_decl_ids
        return self._bind(program, frozenset(refused))

    def _namespace_owner(self) -> tuple[str, ...]:
        """The owner of this namespace's declarations in a binding: the
        module's path for a module checked as itself, else the entry's."""
        from vera.binding import ENTRY
        return self._resolved_as or ENTRY

    def _own_type(
        self, name: str,
    ) -> ast.DataDecl | ast.TypeAliasDecl | None:
        """The `data` or `type` this namespace declares *name* as, by the
        binding, or ``None``.  A signature may name one further down the
        file, which registration has not reached: a forward reference
        (#1489), not an unknown name (E136).

        A `data` declaration taking a built-in type's name is refused (E158)
        and its name stays the built-in's everywhere (#1563), so it is no
        declaration a use can denote (`Binding.refused_types`)."""
        assert self._names is not None  # noqa: S101 — bound by `check_program`
        here = self._namespace_owner()
        decl = self._names.declared(here, name, "type")
        if isinstance(decl, ast.TypeAliasDecl):
            return decl
        if (isinstance(decl, ast.DataDecl)
                and DeclId(here, name, kind="data")
                not in self._names.refused_types):
            return decl
        return None

    def _own_effect(self, name: str) -> ast.EffectDecl | None:
        """The effect this namespace declares *name* as, by the binding, or
        ``None``: as :meth:`_own_type`, for a name in an effect row (E338)."""
        assert self._names is not None  # noqa: S101 — bound by `check_program`
        decl = self._names.declared(self._namespace_owner(), name, "effect")
        return decl if isinstance(decl, ast.EffectDecl) else None

    def _take_type_names(self, types: Mapping[str, DeclId]) -> None:
        """Each module data type this namespace names, by the name it
        writes, to its identity (#1694): what the resolver pass binds the
        name to, a type the namespace declares or the one an import
        supplies.  A name whose identity is the name needs no entry, and nor
        does one whose declaration takes a built-in type's name: it is
        refused (E158) and never registered, so the name denotes the
        built-in."""
        assert self._names is not None  # noqa: S101 — bound by `check_program`
        refused = self._names.refused_types
        self.env.type_names = {
            name: ident.link_name for name, ident in types.items()
            if ident.kind == "data" and ident.link_name != name
            and ident not in refused
        }

    def _bind(
        self, program: ast.Program, refused: frozenset[int],
    ) -> Binding:
        """The resolver pass over *program* and the modules it reaches, with
        the declarations in *refused* taking no name.  A module's own bodies
        are bound as that module's namespace, beside the other modules."""
        from pathlib import Path

        from vera.binding import bind_program, import_tables
        from vera.prelude import prelude_declarations
        from vera.resolver import ResolvedModule

        modules = list(self._resolved_modules)
        entry = program
        own = self._resolved_as
        if own is not None:
            modules = [
                ResolvedModule(own, Path(self.file or "<module>"), program,
                               self.source),
                *(m for m in modules if m.path != own),
            ]
            entry = ast.Program(
                module=None, imports=(), declarations=(), span=None)
        # The prelude checked as a program of its own (`check_prelude_bodies`)
        # is the prelude: it is bound with no second copy beside it.  Its
        # declarations are the ones the prelude's cache hands every check
        # (`vera.prelude._LibraryFile`), so a second copy would be these
        # same nodes, each call bound twice by its identity.  No call under
        # it binds to a prelude declaration rather than its own.
        # The import lists are resolved over the programs' text (#2050), so
        # the second pass over them reads the first's.
        programs = {m.path: m.program for m in modules}
        imports = (self._names.imports if self._names is not None
                   else import_tables(entry, programs))
        prelude, source = ((), "") if self._prelude_namespace else (
            prelude_declarations(entry, programs))
        self._bound_prelude = (prelude, source)
        return bind_program(entry, modules, prelude, refused=refused,
                            imports=imports,
                            prelude_namespace=self._prelude_namespace)

    def _bound_function(self, node: ast.Node) -> FunctionInfo | None:
        """The function the call *node* binds to, read from the binding.

        A bare call binds to the nearest ``where`` helper in its enclosing
        functions, then this namespace's own function, a built-in, a prelude
        function, or the one direct import that supplies the name; a
        qualified call to its module's public function or this file's own
        (spec §5.8, §8.5.3, §8.6).  A refused declaration takes no name, so
        the built-in or the first declaration stays canonical (#815,
        #1433).  ``None`` is a call that binds no function: an effect
        operation, or a name nothing declares.

        A handler clause's operator is not a declaration and the pass binds
        none: ``check_handle_expr`` installs its binding in the flat registry
        for the clause body, which is where it is read.  The name is
        reserved (E153), so no declaration of it can exist to be found.
        """
        from vera.binding import BUILTIN, ENTRY, PRELUDE
        from vera.checker.registration import _HANDLER_OPERATOR_FN_NAMES

        ident = self._binding.of(node) if self._binding is not None else None
        if ident is None:
            name = getattr(node, "name", None)
            if (isinstance(node, ast.FnCall)
                    and name in _HANDLER_OPERATOR_FN_NAMES):
                return self.env.lookup_function(name)
            return None
        if ident.owner in (BUILTIN, PRELUDE):
            return self.env.lookup_function(ident.name)
        if ident.scope:
            decl = self._binding.decls.get(ident) if self._binding else None
            return self._fn_info_for_decl(decl) if decl is not None else None
        if ident.owner == (self._resolved_as or ENTRY):
            return self._top_level_fn_infos.get(ident.name)
        info = self._module_functions.get(ident.owner, {}).get(ident.name)
        return info if isinstance(info, FunctionInfo) else None

    def _type_expr_to_slot_name(self, te: ast.TypeExpr) -> str:
        """Extract the canonical slot name from a type expression used as a
        parameter binding.  The head is the syntactic name — aliases are
        opaque — while type arguments resolve.

        Delegates to :func:`vera.naming.slot_name` (#1208), which is the ONE
        renderer of that rule; the six subsystems that used to answer this
        question independently disagreed about aliases, and a name minted one
        way and looked up another misses silently.  The argument diagnostics
        the old in-place composition emitted as a side effect are preserved
        by ``_check_slot_name_args`` — see its docstring.
        """
        self._check_slot_name_args(te)
        return naming.slot_name(te, self._naming_env())

    # -----------------------------------------------------------------
    # Contracts
    # -----------------------------------------------------------------

    def _check_contract(self, contract: ast.Contract,
                        fn: ast.FnDecl) -> None:
        """Check a contract clause for well-formedness."""
        if isinstance(contract, ast.Requires):
            self.env.in_contract = True
            ty = self._check_predicate("requires", fn.name, contract.expr)
            self.env.in_contract = False
            if ty and not is_subtype(ty, BOOL, self.env.parts_at):
                self._error(
                    contract.expr,
                    f"requires() predicate must be Bool, found "
                    f"{pretty_inferred_type(ty)}.",
                    rationale="Contract predicates must evaluate to Bool.",
                    fix=self._predicate_fix(
                        "the requires() argument", contract.expr, ty,
                        "requires"),
                    spec_ref='Chapter 6, Section 6.2.1 "Preconditions (`requires`)"',
                    error_code="E123",
                )

        elif isinstance(contract, ast.Ensures):
            self.env.in_ensures = True
            self.env.in_contract = True
            ty = self._check_predicate("ensures", fn.name, contract.expr)
            self.env.in_ensures = False
            self.env.in_contract = False
            if ty and not is_subtype(ty, BOOL, self.env.parts_at):
                self._error(
                    contract.expr,
                    f"ensures() predicate must be Bool, found "
                    f"{pretty_inferred_type(ty)}.",
                    rationale="Contract predicates must evaluate to Bool.",
                    fix=self._predicate_fix(
                        "the ensures() argument", contract.expr, ty,
                        "ensures"),
                    spec_ref='Chapter 6, Section 6.2.2 "Postconditions (`ensures`)"',
                    error_code="E124",
                )

        elif isinstance(contract, ast.Decreases):
            if contract is not fn.decreases:
                self._error(
                    contract,
                    f"Function '{fn.name}' has more than one decreases() "
                    f"clause.",
                    rationale="A recursive call compares the callee's one "
                              "termination measure with the caller's. A "
                              "second measure adds no proof of termination, "
                              "and one clause already holds several "
                              "components.",
                    fix="Write one decreases() clause. For several "
                        "components, write them in that clause as a "
                        "lexicographic tuple: `decreases(a, b)`.",
                    spec_ref='Chapter 5, Section 5.6.1 "Decreases Clauses"',
                    error_code="E194",
                )
            self.env.in_contract = True
            for expr in contract.exprs:
                ty = self._check_predicate("decreases", fn.name, expr)
                # #1172: every measure component must carry a well-founded
                # ordering (spec §5.6.1(3)): Nat, Int (floored at zero by
                # the runtime guard), or a constructor-backed algebraic
                # data type (ordered by structural size).  Anything else —
                # Float64 (decreases forever without crossing a floor),
                # String/Bool/Byte (no decrease order), collections,
                # function types, bare type variables — has no ordering
                # the prover or the runtime guard could enforce, and
                # accepting it silently made the decreases clause
                # decorative.  A refinement measures as its base type; an
                # upstream type error (UnknownType) stays silent to avoid
                # cascading.
                if ty is None:
                    continue
                # Unwrap refinement layers in a loop, not once: a
                # refinement-over-refinement (`{ { @Int | P } | Q }`,
                # the shape `_check_one_refinement_predicate` names) is
                # still ordered by its underlying base.
                base: Type = ty
                while isinstance(base, RefinedType):
                    base = base.base
                if isinstance(base, UnknownType):
                    continue
                well_founded = (
                    base in (INT, NAT)
                    or (
                        isinstance(base, AdtType)
                        and base.name in self.env.data_types
                    )
                )
                if not well_founded:
                    self._error(
                        expr,
                        f"decreases() measure must have a well-founded "
                        f"ordering (Nat, Int, or a data type), found "
                        f"{pretty_inferred_type(ty)}.",
                        rationale="Termination is proved (or checked at "
                                  "runtime) by showing the measure "
                                  "strictly decreases and stays "
                                  "non-negative; a type without that "
                                  "order cannot bound recursion.",
                        fix=(
                            "Measure something that shrinks toward a "
                            "floor: a Nat or Int counter, a value of a "
                            "data type, or an array's length"
                            + (f", such as `decreases({measure})`."
                               if (measure := self._param_measure(fn))
                               else ".")),
                        spec_ref='Chapter 5, Section 5.6.1 '
                                 '"Decreases Clauses"',
                        error_code="E127",
                    )
            self.env.in_contract = False

    # -----------------------------------------------------------------
    # Pure predicates (#1708)
    # -----------------------------------------------------------------

    def _check_predicate(self, kind: str, owner: str | None,
                         expr: ast.Expr) -> Type | None:
        """Synthesise *expr*, a contract predicate of *kind*, as pure
        (spec §7.9.1).

        The row in force stays the one around the predicate, which types
        its operations and its state forms (`old`, `new`).  What the
        predicate performs is refused where it is performed (E187): an
        operation, a call to a function whose row names an effect, an
        `apply_fn` of a function value whose row names one, and an
        anonymous function written in it that performs one.  A handler
        written inside the predicate handles its effect there.  A refused
        place is counted nowhere, so none of it counts for the purity of
        the declaration around it (E122)."""
        self._pure_predicates.append(
            _Predicate(kind, owner, len(self._handled_effect_insts)))
        try:
            return self._synth_expr(expr)
        finally:
            self._pure_predicates.pop()

    def _impure_in_predicate(
        self, effects: Iterable[EffectInstance | str],
    ) -> _Impure | None:
        """Which of *effects* the innermost predicate being checked would
        perform: those no handler written inside it handles.  An instance
        is handled by a handler of an equal instance, its name and its type
        arguments (`handle[State<Bool>]` does not handle a `State<Int>`); a
        bare name, an operation's effect, which binds the innermost handler
        of that name, by any handler of that name.  None outside every
        predicate, in the body of a closure written in one, which its own
        row judges, and where every effect is handled."""
        if not self._pure_predicates:
            return None
        predicate = self._pure_predicates[-1]
        if predicate is None:
            return None
        inside = self._handled_effect_insts[predicate.mark:]
        names = {inst.name for inst in inside}
        unhandled = tuple(sorted(
            {e if isinstance(e, str)
             else canonical_type_name(e.name, e.type_args or None)
             for e in effects
             if (e not in names if isinstance(e, str) else e not in inside)}))
        return _Impure(predicate, unhandled) if unhandled else None

    def _refuse_impure_predicate(
        self, node: ast.Node, what: str, performer: str, impure: _Impure,
        *, closure: bool = False,
    ) -> None:
        """E187: *what* performs the effects *impure* names, in its
        predicate.  *performer* is how the fix names it; a *closure*
        written in the predicate, applied or not, has a fix of its own."""
        kind, owner = impure.predicate.kind, impure.predicate.owner
        effects = impure.effects
        if kind in ("requires", "ensures", "decreases"):
            where = f"the {kind} clause of '{owner}'"
        elif kind in ("assert", "assume"):
            where = f"an {kind} in '{owner}'" if owner else f"an {kind}"
        else:
            where = "a refinement predicate"
        bind = ("bind its value with let there and check that value with "
                "assert")
        if kind == "requires":
            fix = (f"Perform {performer} in the body of '{owner}' instead: "
                   f"{bind}, and write the requires clause over the "
                   f"parameters alone.")
        elif kind == "ensures":
            fix = (f"Perform {performer} in the body of '{owner}' instead: "
                   f"{bind}, and write the ensures clause over the "
                   f"parameters and the result alone.")
        elif kind == "decreases":
            fix = (f"Write the measure over the parameters alone, without "
                   f"{performer}.")
        elif kind in ("assert", "assume"):
            fix = (f"Bind the value of {performer} with let before the "
                   f"{kind}, and check the bound value in it.")
        else:
            fix = (f"Perform {performer} in a function's body instead: "
                   f"{bind}, and write the refinement predicate over its own "
                   f"value alone.")
        if closure:
            alone = {"requires": "the parameters alone",
                     "ensures": "the parameters and the result alone"}
            if kind in alone:
                fix = (f"Write the anonymous function in the body of "
                       f"'{owner}' instead, and write the {kind} clause over "
                       f"{alone[kind]}: a contract predicate may write only "
                       f"an anonymous function that performs no effect.")
            elif kind == "decreases":
                fix = ("Write the measure over the parameters alone, "
                       "without the anonymous function.")
            elif kind in ("assert", "assume"):
                fix = (f"Write the anonymous function before the {kind}, "
                       f"outside it, and check in the {kind} only a value "
                       f"bound before it.")
            else:
                fix = ("Write the anonymous function in a function's body "
                       "instead, and write the refinement predicate over its "
                       "own value alone.")
        self._error(
            node,
            f"{what} in {where} performs {', '.join(effects)}: a contract "
            f"predicate must be pure.",
            rationale=(
                "A contract predicate is evaluated by the compiled checks "
                "and modelled by the verifier, where the program never "
                "asked for an effect, so it must be pure whatever the "
                "effects clause of its function names: a requires, ensures "
                "or decreases clause, an assert, an assume, and a refinement "
                "type's predicate.  A handler written inside the predicate "
                "handles its effect there, which keeps the predicate pure."
            ),
            fix=fix,
            spec_ref='Chapter 7, Section 7.9.1 "Pure Contracts"',
            error_code="E187",
        )

    # -----------------------------------------------------------------
    # Refinement predicates (#861)
    # -----------------------------------------------------------------

    def _check_refinement_predicates(self, te: ast.TypeExpr) -> None:
        """Type-check every refinement predicate reachable from *te*.

        A refinement predicate is a *logical* predicate over the refined
        binder (§2.6): `{ @Int | @Int.0 > 0 }`.  Before #861 the predicate
        skipped well-formedness checking entirely — the alias only had its
        *base* resolved (`_register_alias`) — so a non-Bool predicate
        (`{ @Int | @Int.0 }`) or an ill-typed one (`{ @String | @String.0 < 3 }`)
        passed `vera check`.  This is the refinement counterpart of
        `_check_contract`: the predicate must type as Bool — rejected with
        the dedicated code E126, following the registry's one-code-per-
        predicate-position convention (E120 data invariant, E123
        precondition, E124 postcondition) — and its operands are typed by
        the ordinary checker rules.

        Refinements reach the checker not only as a top-level alias body but
        nested inside type arguments (`Array<{ @Int | P }>`) and function-type
        components, so this walks the whole `TypeExpr` tree.  Every
        `type_expr` grammar position routes through this walker: alias
        bodies, fn / anonymous-fn signatures, constructor fields, effect and
        ability op signatures, let / destructure annotations, match binding
        patterns, forall / exists binders, and handler state / clause-param /
        with-clause annotations (PR #876 review — the first pass wired only
        the first three, and a let-annotation escape crashed `vera verify`
        with a raw Z3Exception on the untyped predicate).
        """
        if isinstance(te, ast.RefinementType):
            # Base first: a refinement can nest in its own base
            # (`{ { @Int | P } | Q }`) or reach one via the base's args.
            self._check_refinement_predicates(te.base_type)
            self._check_one_refinement_predicate(te)
            return
        if isinstance(te, ast.NamedType):
            if te.type_args:
                for arg in te.type_args:
                    self._check_refinement_predicates(arg)
            return
        if isinstance(te, ast.FnType):
            for p in te.params:
                self._check_refinement_predicates(p)
            self._check_refinement_predicates(te.return_type)
            self._check_effect_refinements(te.effect)

    def _check_effect_refinements(
        self, effect: ast.EffectRow | ast.EffectRefNode | None,
    ) -> None:
        """Type-check the refinement predicates an effect's type arguments
        carry (#861, #1525): a signature's row (`effects(<Exn<{ @Int | ...
        }>>)`), a function type's or a closure's, and the effect a handler
        handles (`handle[State<Option<{ @Int | ... }>>]`).  Code generation
        lowers each of these predicates as a runtime guard, and lowers a
        node at the type the check gave it, so a predicate the check never
        typed had none."""
        if isinstance(effect, ast.EffectSet):
            refs: tuple[ast.EffectRefNode, ...] = effect.effects
        elif isinstance(effect, ast.EffectRefNode):
            refs = (effect,)
        else:
            refs = ()
        for ref in refs:
            for arg in getattr(ref, "type_args", None) or ():
                self._check_refinement_predicates(arg)

    def _check_one_refinement_predicate(
        self, te: ast.RefinementType,
    ) -> None:
        """Check a single refinement predicate for well-formedness (Bool)."""
        # Bind the predicate's binder `@<base>.0` to the resolved base type,
        # exactly as the verifier / codegen close the predicate over it.
        binder_name = self._type_expr_to_slot_name(te.base_type)
        resolved_base = self._resolve_type(te.base_type)

        # The binder is the SOLE slot in scope (spec §2.6) — isolate the
        # scope stack rather than pushing on top of it, or a predicate
        # checked at a site with live bindings (a fn body, where-helper,
        # handler clause) could resolve slots beyond its binder, e.g.
        # `let @{ @Int | @Int.0 > @Int.1 } = 5;` reaching the enclosing
        # fn's parameter (PR #876 review).
        saved_scopes = self.env.isolate_scopes()
        self.env.bind(binder_name, resolved_base, "refinement")
        saved_in_contract = self.env.in_contract
        self.env.in_contract = True
        # Push this predicate's RESOLVED base for the Byte-literal
        # allowance — a stack keyed per-predicate, so a predicate nested
        # through a forall/exists binder uses its OWN base, not the
        # enclosing predicate's (PR #876 review).
        self.env.refinement_bases.append(resolved_base)
        try:
            ty = self._check_predicate("refinement", None, te.predicate)
        finally:
            self.env.refinement_bases.pop()
            self.env.in_contract = saved_in_contract
            self.env.restore_scopes(saved_scopes)

        if ty and not is_subtype(ty, BOOL, self.env.parts_at):
            self._error(
                te.predicate,
                f"Refinement predicate must be Bool, found "
                f"{pretty_inferred_type(ty)}.",
                rationale="A refinement type `{ @T | P }` constrains its base "
                          "with a logical predicate `P`, which must evaluate to "
                          "Bool — the same rule contract predicates follow.",
                fix=self._refinement_predicate_fix(te, ty),
                spec_ref='Chapter 2, Section 2.6 "Refinement Types"',
                error_code="E126",
            )
