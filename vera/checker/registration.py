"""Pass 1 registration mixin — forward-declares all top-level names."""

from __future__ import annotations

import functools
import re
from collections.abc import Iterator
from typing import TYPE_CHECKING, ClassVar, cast

from vera import ast
from vera.environment import (
    AbilityInfo,
    AdtInfo,
    ConstructorInfo,
    EffectInfo,
    OpInfo,
    TypeAliasInfo,
)
from vera.prelude import (
    BUILTIN_TYPE_CONSTRUCTORS,
    BUILTIN_TYPE_NAMES,
    in_library_namespace,
)
from vera.types import PRIMITIVES, TypeVar

if TYPE_CHECKING:
    from vera.checker.core import TypeChecker



@functools.lru_cache(maxsize=1)
def builtin_reject_names() -> frozenset[str]:
    """Function names a user/module ``fn`` must not take (E151).

    The full built-in registry and every prelude function, which are
    reserved (#1469, :func:`vera.prelude.reserved_function_names`).
    Cached: both sets are static.  Drives the #815 "one canonical form"
    check — redefining an opaque, verifier-modelled built-in (``abs`` /
    ``min`` / ``max`` / …) is the silent verifier↔runtime unsoundness that
    motivates the error, and a second declaration of a prelude function's
    name would be a second meaning of one name.
    """
    from vera.environment import TypeEnv
    from vera.prelude import reserved_function_names

    # #854: apply_fn is a checker special form (variadic and
    # effect-polymorphic — see CallsMixin._check_apply_fn), not a
    # registry row, so it is absent from TypeEnv().functions; add it
    # explicitly.  Codegen unconditionally translates the name to
    # call_indirect (vera/wasm/calls.py), so a user redefinition is the
    # same checker↔codegen desync #815 guards against.
    return (frozenset(TypeEnv().functions) | {"apply_fn"}
            | reserved_function_names())


@functools.lru_cache(maxsize=1)
def builtin_effect_names() -> frozenset[str]:
    """Built-in effect names a user ``effect`` block must not redeclare (E152).

    Read from the live effect registry (:func:`vera.introspect.
    builtin_effect_names`), never a hand-list, so a future built-in effect is
    gated the moment it is registered.  Cached: the registry is static.

    Drives the #1149 "one canonical form" check for effects — the sibling of
    E151 for built-in *functions*.  A built-in host effect is lowered by
    codegen to a fixed host import keyed on the QUALIFIER name, ignoring any
    user declaration, so a redeclaration whose operation signature diverges
    from the built-in (``op print(String, String -> Unit)``) passed both
    ``vera check`` and ``vera compile`` and then trapped at ``vera run`` on
    structurally invalid WASM.
    """
    from vera.introspect import builtin_effect_names as _registry_names

    return _registry_names()


@functools.lru_cache(maxsize=1)
def builtin_ability_ops() -> dict[str, str]:
    """Each built-in ability's operations, as ``{operation: ability}`` (E185).

    Read from the abilities ``TypeEnv`` registers itself, never a hand-list,
    so a future built-in ability is gated the moment it is registered.
    Cached: the registry is static.  The keys of the value are the built-in
    ABILITY names as well, via :func:`builtin_ability_names`.
    """
    from vera.environment import TypeEnv

    return {
        op: ability
        for ability, info in TypeEnv().abilities.items()
        for op in info.operations
    }


@functools.lru_cache(maxsize=1)
def builtin_ability_names() -> frozenset[str]:
    """Built-in ability names a user ``ability`` must not redeclare (E185)."""
    from vera.environment import TypeEnv

    return frozenset(TypeEnv().abilities)


# Identifiers unavailable as function names (E153).  For pieces 1 and 2 the
# grammar claims the spelling in *expression* position, so a function under one
# of those names is a declarable trap: it declares cleanly and no bare call site
# can reach it.  The reservation refuses the mistake at its source rather than
# letting it surface later as a call-site error, the same one-canonical-form
# rule as E151 (built-in functions) and E152 (built-in effects).
#
# The set is assembled from five named pieces so a future addition joins the
# right one deliberately, and each piece carries its own rationale because they
# are reserved for genuinely different reasons.  Pieces 3 and 5 are the
# exceptions to the paragraph above — both ARE reachable from expression
# position.  Piece 3 is reserved because that reachability collides with a
# binding the checker injects; piece 5 because spec §1.4 reserves the
# identifier and a keyword must not acquire a second meaning by position.
# Only pieces 1 and 2 may claim unreachability in a diagnostic.

# 1. The two contract state forms (#1181).  ``old_expr`` and ``new_expr`` in
# ``vera/grammar.lark`` claim ``"old" "("`` and ``"new" "("``, and each demands
# an *effect reference* as its argument: ``old(5)`` is diagnosed as a malformed
# state reference (``[E030]``/``[E031]``, #1173), never resolved as a call.
_STATE_FORM_FN_NAMES = frozenset({"old", "new"})

# 2. The keywords Lark's *contextual* lexer re-lexes as ``LOWER_IDENT`` in
# declaration position (#1187).  Each declares fine and none can be written in
# expression position: a bare ``match(3)`` does not parse at all (``[E005]``),
# and ``assert(3)`` / ``assume(3)`` are read as the statement forms and collide
# (``[E121]`` + ``[E172]``/``[E173]``).  Membership is decided by what the
# *lexer* does with the name — these are the keywords a call site genuinely
# cannot reach, which is what their rationale below claims.  ``resume`` is a
# keyword token nowhere and is reserved by piece 3; every OTHER spec §1.4
# keyword is reachable and is reserved by piece 5.
#
# This set was once described as covering the whole keyword list, on the
# premise that ``with`` / ``effect`` / ``data`` / ``type`` and their kind were
# "refused at parse: the contextual lexer does not admit them as a function
# name".  The tree refuted that premise (#1296): all 21 such names declared,
# type checked, verified, compiled and RAN.  They are now reserved by piece 5,
# which argues from the specification rather than from reachability.
_KEYWORD_FN_NAMES = frozenset({
    "assert", "assume", "forall", "exists", "match",
    "if", "let", "fn", "true", "false", "handle",
})

# 3. The handler-clause operator.  ``resume`` is reserved by spec §1.4, and it
# is the one name here that is not a declarable trap: it is never a keyword
# token, so ``fn resume(...)`` parses, and outside a handler clause a bare
# ``resume(7)`` resolves to the declaration and runs.  What it collides with is
# the binding ``check_handle_expr`` injects into ``env.functions`` for the
# duration of each clause body (``vera/checker/control.py``), typed from the
# handled operation's return type.  One spelling would mean the user's function
# in one position and the resumption operator in another — and measured against
# the pre-reservation tree it was worse than ambiguous: with a top-level
# ``private fn resume(@Int -> @Int)`` in the file, an otherwise valid
# ``handle[State<Int>]`` was rejected, its ``put`` clause's ``resume(())``
# failing ``[E202]`` against the *user's* Int parameter.  Removing the
# declaration made the identical handler check clean.  So the declaration is
# refused here, at the checker: the parser has no keyword to refuse it with.
# That shadowing is also cut off at its source: the resolver pass binds no
# declaration to these names, and :meth:`TypeChecker._bound_function` reads
# them from the flat registry alone — otherwise the rejected declaration
# would still draw a second, misleading error out of the correct clause
# bodies.
_HANDLER_OPERATOR_FN_NAMES = frozenset({"resume"})

# 4. The carve-out: names a *host* invokes rather than Vera source, so being
# uncallable from expression position does not make them dead code.
# ``public fn handle(@Request -> @Response)`` is the ``vera serve`` /
# ``wasi:http`` entry point (spec §9.5.6, ``examples/http_server.vera``).  A
# future host-invoked entry point joins this set — deliberately, with the same
# justification — rather than being dropped from the keyword list above.
_HOST_INVOKED_FN_NAMES = frozenset({"handle"})


@functools.lru_cache(maxsize=1)
def grammar_keyword_names() -> frozenset[str]:
    """Every keyword ``vera/grammar.lark`` claims as a bare string literal.

    Read from the grammar file itself (:data:`vera.parser._GRAMMAR_PATH`, the
    same one the parser is built from), never a hand-list, so a keyword added
    to the grammar is reserved the moment it is added.  This is the shape
    :func:`builtin_effect_names` already uses for E152, adopted here for the
    same reason: the hand-list this replaces had silently fallen 21 names
    behind the grammar (#1296), and no gate could see the drift.

    Filtered to identifiers the lexer could actually produce — ``LOWER_IDENT``
    is ``/[a-z][A-Za-z0-9_]*/``, so the wildcard pattern ``"_"`` is excluded
    as it can never be a function name.  Line comments are stripped first so a
    keyword mentioned only in prose is not picked up.
    """
    from vera.parser import _GRAMMAR_PATH

    src = re.sub(r"//[^\n]*", "", _GRAMMAR_PATH.read_text(encoding="utf-8"))
    return frozenset(
        lit for lit in re.findall(r'"([A-Za-z_][A-Za-z0-9_]*)"', src)
        if re.fullmatch(r"[a-z][A-Za-z0-9_]*", lit)
    )


# 5. The *contextual* keywords: every remaining name the grammar claims (#1296).
# Unlike pieces 1-3 these are not traps.  Lark's contextual lexer admits each
# as a name wherever a name is expected and reads it as the keyword only while
# the keyword's own construct is being parsed, so `private fn with(@Int ->
# @Int)` declares, type checks, verifies, compiles, runs, and answers a bare
# `with(1)` — and stays working inside a contract clause, inside an
# `if`/`then`/`else`, in a function carrying a `where { }` block, and after a
# `let`.  Nothing about the program breaks.
#
# What breaks is the specification.  Spec §1.4 says these identifiers MUST NOT
# be used as function names and nothing held the MUST, so the spec and the
# implementation disagreed about which programs are legal — a model trusting
# §1.4 and a model trusting the compiler derive different programs from the
# same source of truth, and no tool contradicted either.  DESIGN principle 1
# ("checkability over correctness") makes that a defect whatever the program
# does at runtime; principle 6 ("fewer valid programs") chooses enforcement
# over narrowing §1.4; principle 3 supplies the precedent, E152 rejecting even
# a FAITHFUL re-declaration of a built-in effect because a second textual
# spelling is itself the problem.
#
# Derived rather than listed, so the drift cannot recur.  Four of the names
# this reserves — `ability`, `effects`, `op`, `result` — are grammar keywords
# spec §1.4 never listed, found by the derivation rather than by the issue.
# A future grammar keyword lands here by default, which is the safe branch: its
# rationale argues from the reservation, which is true of every reserved
# keyword, rather than from unreachability, which is what proved false.
_CONTEXTUAL_KEYWORD_FN_NAMES = (
    grammar_keyword_names()
    - _STATE_FORM_FN_NAMES
    - _KEYWORD_FN_NAMES
    - _HANDLER_OPERATOR_FN_NAMES
    - _HOST_INVOKED_FN_NAMES
)

# A concrete rename for each, because the generic `<name>_fn` template produces
# `in_fn` / `type_fn` / `pure_fn` — advice no author would take, where DESIGN
# principle 1 asks for "an instruction, not a status report".  A name absent
# here falls back to the template, so a future grammar keyword still gets a
# usable fix; none of these collides with a built-in (E151) or another
# reserved name, which `test_fix_suggests_a_usable_replacement` pins.
_CONTEXTUAL_RENAME_HINTS = {
    "then": "then_branch", "else": "else_branch", "data": "payload",
    "type": "type_of", "module": "module_name", "import": "import_path",
    "public": "is_public", "private": "is_private",
    "requires": "precondition", "ensures": "postcondition",
    "invariant": "invariant_of", "decreases": "measure",
    "effect": "effect_of", "with": "combined_with", "in": "contains",
    "where": "matching", "pure": "is_pure", "ability": "ability_of",
    "effects": "effect_row", "op": "operation", "result": "result_of",
}

# One route did reach a reserved name before it was reserved: a module-qualified
# ``mod::old(...)`` / ``mod::match(...)`` parses through the module-call rule
# rather than any reserved rule, so a module export under one of these names was
# callable cross-module (and only cross-module).  The reservation closes that
# route deliberately — a name that is a trap in every unqualified position is
# reserved outright rather than left half-usable.
_RESERVED_FN_NAMES = (
    (_STATE_FORM_FN_NAMES | _KEYWORD_FN_NAMES | _HANDLER_OPERATOR_FN_NAMES
     | _CONTEXTUAL_KEYWORD_FN_NAMES)
    - _HOST_INVOKED_FN_NAMES
)


@functools.lru_cache(maxsize=1)
def _refused_everywhere() -> frozenset[str]:
    """Every name a declaration is refused whatever the program declares,
    in either form, for :func:`vera.prelude.outside_library_namespace`
    (#1731): a function's (E151, E153, E185, and every grammar keyword,
    which a call cannot always be written with) and a type's, an effect's
    or an ability's (E158, E152, E185, and the primitives).  The two forms
    never share a name, so one set answers for both."""
    from vera.prelude import reserved_type_names

    return (builtin_reject_names() | grammar_keyword_names()
            | _RESERVED_FN_NAMES | frozenset(builtin_ability_ops())
            | reserved_type_names() | frozenset(PRIMITIVES)
            | builtin_effect_names() | builtin_ability_names())


def _declared_names(program: ast.Program) -> frozenset[str]:
    """Every name *program*'s own declarations take: its functions and
    their ``where`` helpers at any depth, its data types and their
    constructors, its aliases, and its effects and abilities and their
    operations (#1731)."""
    names: set[str] = set()

    def fn(decl: ast.FnDecl) -> None:
        names.add(decl.name)
        for wfn in decl.where_fns or ():
            fn(wfn)

    for tld in program.declarations:
        decl = tld.decl
        if isinstance(decl, ast.FnDecl):
            fn(decl)
        elif isinstance(decl, ast.DataDecl):
            names.add(decl.name)
            names.update(c.name for c in decl.constructors)
        elif isinstance(decl, (ast.EffectDecl, ast.AbilityDecl)):
            names.add(decl.name)
            names.update(op.name for op in decl.operations)
        elif isinstance(decl, ast.TypeAliasDecl):
            names.add(decl.name)
    return frozenset(names)


class RegistrationMixin:
    """Methods that register top-level declarations into the type environment."""

    def _register_all(self, program: ast.Program) -> None:
        """Register all top-level declarations (forward reference support)."""
        # #1425: constructor names are unique per NAMESPACE, not per data
        # type (spec §8.4).  This pass IS one namespace — the entry program
        # here, a module's own declarations on the temporary checker
        # `modules.py` builds — so tracking what this pass declares is
        # exactly the right scope, and it deliberately does not consult
        # `env.constructors`, which already holds the prelude's and the
        # imports' entries by the time registration runs.  Shadowing one of
        # those stays legal (§8.4.1, §8.5.2); declaring the same name twice
        # HERE does not.
        self._ns_ctor_owners: dict[str, str] = {}
        # #1489: what this namespace declares, known before any of it is
        # registered, so a signature naming a declaration further down the
        # file is a forward reference rather than an unknown name.
        # A `data` declaration taking a built-in type's name is refused and
        # never registered (E158, #1563), so its name is the built-in's
        # everywhere, never a forward reference to a declaration that does
        # not exist.
        refused_builtin = (frozenset() if self._prelude_namespace
                           else frozenset(BUILTIN_TYPE_NAMES))
        self._forward_type_names = frozenset(
            tld.decl.name for tld in program.declarations
            if isinstance(tld.decl, (ast.DataDecl, ast.TypeAliasDecl))
            and not (isinstance(tld.decl, ast.DataDecl)
                     and tld.decl.name in refused_builtin)
        )
        # Each data type declared here, with its type parameters, which a
        # type written above the declaration is held to (E133, #1732): the
        # first declaration's, as a later one of its name is E184.
        self._forward_data_names: dict[str, tuple[str, ...]] = {}
        for tld in program.declarations:
            if (isinstance(tld.decl, ast.DataDecl)
                    and tld.decl.name not in refused_builtin):
                self._forward_data_names.setdefault(
                    tld.decl.name, tuple(tld.decl.type_params or ()))
        # And the names those declarations take are refused before any of
        # this namespace resolves (`_refused_type_names`), so an alias or a
        # signature ABOVE the declaration reads them as one below it does.
        self._refused_type_names.update(
            tld.decl.name for tld in program.declarations
            if isinstance(tld.decl, ast.DataDecl)
            and tld.decl.name in refused_builtin
        )
        self._forward_effect_names = frozenset(
            tld.decl.name for tld in program.declarations
            if isinstance(tld.decl, ast.EffectDecl)
        )
        # #1731: every name this namespace declares, which an E154's
        # suggested replacement must not take (`_library_name_suggestion`).
        self._namespace_names = _declared_names(program)
        # #1552: and the aliases it declares, so a type expression this pass
        # resolves (an alias body, a constructor field, an operation's
        # signature) reads an alias declared further down by THE ALIAS RULE
        # instead of meeting a name not registered yet.
        from vera.registration import NamespaceAliases
        self._ns_aliases = NamespaceAliases.of_program(
            cast("TypeChecker", self), program)
        # The first declaration of each, for what an E340 at a row naming
        # one says before the declaration is registered (#1681).
        self._forward_effect_decls: dict[str, ast.EffectDecl] = {}
        for tld in program.declarations:
            if isinstance(tld.decl, ast.EffectDecl):
                self._forward_effect_decls.setdefault(tld.decl.name, tld.decl)
        # #1433: the first declaration of each name in each of the four
        # top-level namespaces this pass holds (see `_DECL_NAMESPACES`).  The
        # same scope as `_ns_ctor_owners` and for the same reason: `env`
        # already holds the prelude's and the imports' entries, and
        # shadowing those stays legal (§8.4.1, §8.5.2).
        self._ns_first_decls: dict[tuple[str, str], ast.Decl] = {}
        # #1433: the ability operations this pass declares, with the ability
        # declaring each — one namespace across every ability in scope, the
        # built-in ones included (spec §9.8).
        self._ns_ability_ops: dict[str, tuple[str, ast.OpDecl]] = {}
        for tld in program.declarations:
            # C7c: require explicit visibility on fn/data declarations
            if (tld.visibility is None
                    and isinstance(tld.decl, (ast.FnDecl, ast.DataDecl))):
                name = tld.decl.name
                kind = "fn" if isinstance(tld.decl, ast.FnDecl) else "data"
                # A function's parameters follow its name; a data type's
                # constructors follow its name in braces.
                shape = "(...)" if kind == "fn" else " { ... }"
                self._error(
                    tld.decl,
                    f"Missing visibility on '{name}'. "
                    f"Add 'public' or 'private' before '{kind}'.",
                    rationale=(
                        "Every top-level function and data type must have "
                        "an explicit visibility annotation."
                    ),
                    fix=(f"private {kind} {name}{shape} or "
                         f"public {kind} {name}{shape}"),
                    spec_ref='Chapter 8, Section 8.4 "Visibility"',
                    error_code="E188",
                )
            # #1181/#1187: a fn named after a contract state form (`old` /
            # `new`) or a grammar keyword (`match`, `let`, …) could never be
            # called, because the grammar claims those spellings in expression
            # position.  Checked before the E151 gate and without affecting its
            # control flow, so the two rules stay independent.
            if isinstance(tld.decl, ast.FnDecl):
                self._check_reserved_fn_name(tld.decl)
                # #1731: and a name in the library's reserved namespace,
                # refused before the E151 gate, which leaves it to this one.
                # A refused function takes no name, as E151's does not.
                if self._check_library_fn_names(tld.decl):
                    self._refused_decl_ids.add(id(tld.decl))
                    continue
                # #1221 review: and its `forall` binders, which bind into
                # the same type namespace the two other E154 rails guard.
                self._check_reserved_type_params(tld.decl)
            # #815: redefining a built-in is a one-canonical-form violation
            # (and a silent verifier↔runtime unsoundness for the
            # verifier-modelled built-ins).  Covers top-level and module
            # functions and their where-helpers; prelude combinators exempt.
            if (isinstance(tld.decl, ast.FnDecl)
                    and self._check_builtin_redefinition(tld.decl)):
                # Rejected built-in redefinition — do not register it over the
                # canonical entry in ``env.functions`` (#815); leave the
                # built-in in scope so later references resolve to it, not the
                # invalid user definition.
                continue
            # #1149: the same one-canonical-form rule for effects.  Rejected
            # blocks are likewise not registered, so the built-in stays in
            # scope and the call sites resolve against it rather than
            # cascading arity errors from the invalid declaration.
            if (isinstance(tld.decl, ast.EffectDecl)
                    and self._check_builtin_effect_redeclaration(tld.decl)):
                self._refused_decl_ids.add(id(tld.decl))
                continue
            # #1433: and for abilities (E185).  The built-in stays canonical:
            # code generation compiles `eq`, `compare`, `hash` and `show`
            # against the built-in whatever a declaration says.
            if (isinstance(tld.decl, ast.AbilityDecl)
                    and self._check_builtin_ability_redeclaration(tld.decl)):
                self._refused_decl_ids.add(id(tld.decl))
                continue
            # #1433: a name this file has already declared in the same
            # namespace.  After the two built-in gates, so a declaration
            # those refuse is not ALSO reported here: it was never going to
            # be registered, so it holds no name for a later one to repeat.
            if self._refuse_surplus_declaration(tld.decl):
                continue
            if isinstance(tld.decl, ast.FnDecl):
                # #1433: and the namespaces a function opens inside itself —
                # each `where` block, and each `forall` list.
                self._check_duplicate_names_in_fn(tld.decl)
            self._register_decl(tld.decl, visibility=tld.visibility)

        # Post-registration cycle detection on type aliases (#648).
        # `_register_alias` resolves each alias's target one at a time;
        # when `type A = B` is processed before `B` is registered, the
        # forward-ref fallback in `_resolve_type` returns a placeholder
        # rather than chasing the chain, so `A = B; B = A` reaches the
        # post-loop state with no observable cycle in the resolved
        # types.  Codegen later stores the raw AST `type_expr` and
        # `_type_expr_to_wasm_type` chases the chain through the AST,
        # producing a `RecursionError` instead of a clean diagnostic.
        # Fix: walk the alias chain in the AST after all aliases have
        # registered, emit `[E132]` for any cycle we find.
        self._check_alias_cycles(program)

    def _check_builtin_redefinition(self, decl: ast.FnDecl) -> bool:
        """Emit E151 if ``decl`` (or a nested where-helper) redefines a
        built-in (#815).

        Returns ``True`` if ``decl`` itself redefines a built-in, so the
        caller can skip registering it over the canonical entry.  Recurses
        into ``where_fns`` so a helper named after a built-in is caught too —
        otherwise the verifier models the call with the built-in's idealized
        model while codegen runs the where-body, the exact
        verify-proves / run-violates desync one scope deeper.  A prelude
        function's name is refused the same way (#1469): the prelude is a
        module whose names are reserved.
        """
        if self._prelude_namespace:
            # #1679: the prelude's own names are not reserved in it.
            return False
        from vera.prelude import reserved_function_names

        # #1731: a name in the library's reserved namespace is E154's,
        # whether or not a registry row takes it.
        rejected = (decl.name in builtin_reject_names()
                    and not in_library_namespace(decl.name))
        if rejected and decl.name in reserved_function_names():
            self._refused_decl_ids.add(id(decl))
            bn = decl.name
            self._error(
                decl,
                f"Function '{bn}' takes the name of a prelude function, "
                f"which is reserved.",
                rationale=(
                    f"'{bn}' is declared by the prelude (spec §9.1.2), which "
                    f"is in scope in every file as a module whose names are "
                    f"reserved. A second declaration of the name would give "
                    f"it two meanings in one program: the prelude's own "
                    f"functions call '{bn}' by name, and a program that "
                    f"calls it beside them would read whichever one a "
                    f"namespace happened to see."
                ),
                fix=(
                    f"Rename the function (for example '{bn}_custom') and "
                    f"update every call to it. If you meant the prelude's "
                    f"'{bn}', delete this definition and call it directly — "
                    f"it needs no import."
                ),
                spec_ref='Chapter 9, Section 9.1.2 "Standard Prelude"',
                error_code="E151",
            )
        elif rejected:
            self._refused_decl_ids.add(id(decl))
            bn = decl.name
            self._error(
                decl,
                f"Function '{bn}' redefines a built-in.",
                rationale=(
                    f"'{bn}' is a built-in function (spec §9.6) — it is "
                    f"always in scope as the single canonical '{bn}'. "
                    f"Vera provides exactly one way to express each "
                    f"operation, so re-declaring a built-in is not "
                    f"allowed: there is nothing to gain by rolling your "
                    f"own, and a second definition is a second way to say "
                    f"the same thing. For the verifier-modelled built-ins "
                    f"it is also silently unsound — the verifier reasons "
                    f"about every call using the built-in's model while "
                    f"codegen runs your body, so a postcondition can be "
                    f"proved against the built-in yet violated at runtime "
                    f"by your version."
                ),
                fix=(
                    f"Delete this definition and call the built-in '{bn}' "
                    f"directly — it needs no import. If you intend "
                    f"genuinely different behaviour, give the function a "
                    f"distinct name (e.g. '{bn}_custom')."
                ),
                spec_ref='Chapter 9, Section 9.6 "Built-in Functions"',
                error_code="E151",
            )
        nested_rejected = False
        for wfn in decl.where_fns or ():
            if self._check_builtin_redefinition(wfn):
                nested_rejected = True
        # #815: a rejected nested helper is stripped from registration, so if
        # the parent body calls it the call resolves against the canonical
        # built-in and cascades bogus arity/type errors. Mark the parent so its
        # body is skipped in the check phase too. The return value still
        # reflects only whether ``decl``'s own name shadows a built-in, so the
        # parent itself is still registered under its (legitimate) name — and
        # keeps it (#1433): the mark is not a refusal, so a bare call still
        # reaches the parent and a second declaration of its name is still a
        # duplicate.
        if nested_rejected:
            self._unchecked_body_ids.add(id(decl))
        return rejected

    def _check_reserved_type_name(
        self, decl: ast.TypeAliasDecl | ast.DataDecl,
    ) -> None:
        """Emit E154 for a user type/alias name in the prelude's namespace.

        The prelude's combinators resolve their parameter types through
        generated declarations spelled ``Vera`` + an uppercase letter
        (``VeraOptionMapFn``; type parameters ``VeraA``/``VeraB``, #869).
        ``inject_prelude`` skips any of its declarations whose name a user
        program already spells, so a user ``type VeraOptionMapFn = Int;``
        silently re-types the prelude's own signatures — the program stays
        check-green and then fails WebAssembly validation at run, the
        wrong-layer failure PR #1191 eliminates for the unprefixed names.
        Reserving the prefix outright closes the class (spec §8.4.1); the
        checker never sees the injected twins (injection is a codegen-side
        transform, Pass 1.2), so every declaration reaching this gate is
        user-authored.  Names merely *containing* ``Vera`` (``Veranda``,
        ``MyVeraThing``) stay ordinary: the reservation is anchored at the
        start and requires an uppercase or digit follower.
        """
        kind = "alias" if isinstance(decl, ast.TypeAliasDecl) else "data type"
        self._check_reserved_decl_name(
            decl, decl.name, kind, prelude_occupies=True,
        )

    def _check_reserved_decl_name(
        self, node: ast.Node, name: str, kind: str, *,
        prelude_occupies: bool,
    ) -> None:
        """Emit E154 for any DECLARED name in the prelude's namespace.

        The reservation is one rule, not one rule per namespace (#1260):
        a type, an alias, an effect, an ability and a constructor all
        name something the program declares, and all five run through
        this single :func:`vera.prelude.in_library_namespace` call so the rails
        cannot drift.  What differs per rail is what the diagnostic can
        truthfully SAY, and both variable parts are load-bearing:

        ``kind`` is the noun, and it also settles the fix.  Renaming is
        the only escape any of these namespaces has; the alias escape the
        reference gate offers (``_resolve_named_type``, "write the type
        out or declare your own alias") is a type-position answer and
        would be wrong advice for an effect, an ability or a constructor,
        none of which can be aliased.

        ``prelude_occupies`` settles the RATIONALE, because the prelude
        does not populate every namespace.  It declares reserved type
        ALIASES, type PARAMETERS (``VeraOptionMapFn``,
        ``VeraA``/``VeraB``/…) and data types of its own
        (``VeraRegexNode``), so the type/alias rail can state
        the concrete consequence — ``inject_prelude`` skips a declaration
        whose name the program already spells, the user's declaration
        re-types the prelude's own signatures, and the program checks
        green then fails WebAssembly validation at run.  It declares
        CONSTRUCTORS, ``Decimal``'s and those of its own data types, which
        are reserved so that no program builds or matches a value one
        holds (``vera.prelude.is_opaque``), and that rail says so.  It
        declares no effect and no ability:
        there is nothing there to re-type, and the reason is the forward one #1260 was decided
        on (DESIGN.md principle 6): the namespace is reserved ahead of
        use so the prelude can grow internals into it without breaking
        programs, and so one rule means one thing everywhere rather than
        being discoverable only by tripping over it in one namespace and
        not the next.  Claiming the type rail's consequence here would be
        a false statement in a diagnostic, which no automated gate can
        catch — ``check_diagnostic_fields`` checks that a rationale is
        PRESENT, not that it is true.
        """
        if self._prelude_namespace:
            # #1679: the prelude's own names are not reserved in it.
            return
        if not in_library_namespace(name):
            return
        suggestion = self._library_name_suggestion(name)
        shared = (
            "Names beginning with 'Vera' followed by an uppercase "
            "letter or digit are the prelude's internal namespace — "
            "its combinators resolve through generated declarations "
            "such as 'VeraOptionMapFn' and the type parameters "
            "'VeraA'/'VeraB'. "
        )
        if prelude_occupies:
            because = (
                "A user declaration under such a name re-types those "
                "internals: the program still type-checks, then fails "
                "WebAssembly validation when it runs. Vera reserves the "
                "namespace outright so the mistake is refused where it "
                "is written."
            )
        elif kind == "constructor":
            because = (
                "The standard library's own constructors are declared "
                "there, so that a program reaches a value one holds "
                "through the library's functions alone."
            )
        else:
            because = (
                f"The prelude declares no {kind} there today, so this "
                f"one collides with nothing yet — the namespace is "
                f"reserved ahead of use, in every declaration namespace, "
                f"so the prelude can grow internals into it without "
                f"breaking programs and so the rule means the same thing "
                f"wherever a name is declared."
            )
        self._error(
            node,
            f"{kind.capitalize()} name '{name}' is reserved for the prelude.",
            rationale=shared + because,
            fix=(
                f"Rename the {kind} — any name not starting with 'Vera' "
                f"plus an uppercase letter or digit works (for example "
                f"'{suggestion}')."
            ),
            spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
            error_code="E154",
        )

    def _check_reserved_type_params(
        self,
        decl: (ast.FnDecl | ast.DataDecl | ast.TypeAliasDecl
               | ast.EffectDecl | ast.AbilityDecl),
    ) -> None:
        """Emit E154 for a type-PARAMETER binder in the prelude's namespace.

        The declaration gate above covers the names a program *declares* as
        types, and the reference gate in ``_resolve_named_type`` covers the
        names it *mentions* — but a ``forall`` variable is neither: it BINDS
        a type name for the body of one declaration.  ``_resolve_named_type``
        consults ``env.type_params`` first, precisely so a binder shadows an
        outer alias, so ``forall<VeraOptionMapFn>`` made every mention of the
        reserved name resolve to the type variable and the reservation held
        at neither end (#1221 review).  Gated where the name is BOUND, which
        is the one place both other gates can then rely on.

        Every surface that binds a type name is covered, because they all
        feed the same ``env.type_params`` scope: a function's ``forall``
        variables (and a ``where`` helper's own, one scope deeper — the
        recursion mirrors :meth:`_check_reserved_fn_name`'s), and the type
        parameters of ``data``, ``type``, ``effect`` and ``ability``
        declarations.  This gate covers BINDERS; the names those same
        declarations introduce — type, alias, effect, ability and
        constructor alike — go through :meth:`_check_reserved_decl_name`
        (#1260), on the same predicate.
        """
        if self._prelude_namespace:
            # #1679: the prelude's own names are not reserved in it.
            return
        if isinstance(decl, ast.FnDecl):
            binders = decl.forall_vars or ()
        else:
            binders = decl.type_params or ()
        for name in binders:
            # #1469: a binder under a reserved prelude or built-in type name
            # makes every mention of the name in the declaration mean the
            # type variable (#1556), so it is refused where it is bound.
            self._check_special_cased_builtin_adt(decl, name, "type parameter")
            if not in_library_namespace(name):
                continue
            self._error(
                decl,
                f"Type parameter '{name}' is reserved for the prelude.",
                rationale=(
                    "Names beginning with 'Vera' followed by an uppercase "
                    "letter or digit are the prelude's internal namespace — "
                    "the declarations and type parameters its combinators "
                    "resolve through, injected at code generation and never "
                    "visible to the type checker. A binder in that namespace "
                    "makes every mention of the name inside this declaration "
                    "resolve to the type variable, so neither the "
                    "declaration nor the reference rail can see it, and code "
                    "generation resolves the same spelling to the prelude's "
                    "own declaration."
                ),
                fix=(
                    "Rename the type parameter to anything outside the "
                    "reserved namespace — any name that does not start with "
                    "'Vera' followed by an uppercase letter or digit."
                ),
                spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
                error_code="E154",
            )
        if isinstance(decl, ast.FnDecl):
            for wfn in decl.where_fns or ():
                self._check_reserved_type_params(wfn)

    def _check_reserved_fn_name(self, decl: ast.FnDecl) -> None:
        """Emit E153 if ``decl`` — or a nested where-helper — is named after a
        contract state form (#1181), an unreachable grammar keyword (#1187),
        the handler-clause resumption operator, or a contextual grammar
        keyword (#1296).

        Recurses into ``where_fns``: a helper is called in expression position
        exactly like a top-level function, so a helper named ``old`` or
        ``match`` is unreachable for the same reason, one scope deeper, a
        helper named ``resume`` collides with the same injected binding, and a
        helper named ``with`` is the same second spelling one scope in.

        The rationale branches on which piece of :data:`_RESERVED_FN_NAMES`
        the name came from — the four are reserved for different reasons, and
        telling a reader that ``match`` is a "contract state form", that
        ``resume`` is a keyword no call site can reach, or that ``with`` is
        unreachable when their own program just called it, would each be
        false.  The fix is the same on every branch: rename.

        The rejected declaration is still registered, unlike E151's.  There is
        no canonical built-in for the name to shadow here — nothing can resolve
        to ``old`` at all — so leaving the entry in place costs nothing and
        keeps this gate free of E151's skip bookkeeping.
        """
        if decl.name in _RESERVED_FN_NAMES:
            n = decl.name
            if n in _STATE_FORM_FN_NAMES:
                rationale = (
                    f"'{n}' is a contract state form, not an ordinary "
                    f"identifier: the grammar reads '{n}(' in expression "
                    f"position as a reference to an effect's "
                    f"{'pre' if n == 'old' else 'post'}-state, whose only "
                    f"valid argument is an effect reference such as "
                    f"'{n}(State<Int>)'. A bare call '{n}(...)' therefore never "
                    f"resolves to a function, so no unqualified call site "
                    f"can reach this declaration. The one route that "
                    f"previously could — a module-qualified 'mod::{n}(...)' "
                    f"on an exported function — is deliberately closed by "
                    f"this reservation rather than left half-usable."
                )
                fix = (
                    f"Rename the function to an identifier that is not a "
                    f"contract state form (e.g. '{n}_value' or "
                    f"'{'previous' if n == 'old' else 'updated'}') and "
                    f"update its call sites. Only the exact spellings 'old' "
                    f"and 'new' are reserved — 'older' and 'renew' are "
                    f"ordinary function names."
                )
            elif n in _HANDLER_OPERATOR_FN_NAMES:
                rationale = (
                    f"'{n}' names the operator that resumes a suspended "
                    f"effect operation, which the checker binds inside every "
                    f"handler clause body. Unlike the other reserved names "
                    f"this one is not a keyword and does parse as an ordinary "
                    f"call, so the declaration would give '{n}(...)' two "
                    f"meanings that depend on where it is written: this "
                    f"function outside a handler clause, the resumption "
                    f"operator inside one. Vera provides exactly one way to "
                    f"express each construct, so the name means the operator "
                    f"and nothing else."
                )
                fix = (
                    f"Rename the function to an identifier that is not "
                    f"reserved — one describing what it computes, such as "
                    f"'{n}_with' or 'continue_from' — and update its call "
                    f"sites. The reservation is on the whole identifier, so "
                    f"'{n}d' or '{n}_at' are ordinary function names. "
                    f"Resuming inside a handler clause is unaffected: that "
                    f"'{n}' is bound by the handler, not declared."
                )
            elif n in _CONTEXTUAL_KEYWORD_FN_NAMES:
                hint = _CONTEXTUAL_RENAME_HINTS.get(n, f"{n}_fn")
                rationale = (
                    f"'{n}' is a keyword of the language: the grammar claims "
                    f"the spelling for its own construct, and Chapter 1, "
                    f"Section 1.4 reserves the identifier. Unlike the other "
                    f"reserved names this one is reachable — the contextual "
                    f"lexer admits '{n}' as a name where a name is expected, "
                    f"so the declaration parses and a call resolves to it. "
                    f"That is what makes it worth refusing rather than "
                    f"tolerating: the same spelling would name a language "
                    f"construct in one place and this function in another, "
                    f"and a reader would have to decide which by position. "
                    f"Vera provides exactly one way to express each "
                    f"construct, so a keyword names that construct and "
                    f"nothing else."
                )
                fix = (
                    f"Rename the function to an identifier that is not a "
                    f"keyword — '{hint}', or better a name describing what "
                    f"it computes — and update its call sites. The "
                    f"reservation is on the whole identifier, so a longer "
                    f"name that merely contains '{n}' (such as "
                    f"'{n}_value') is an ordinary function name. 'handle' is "
                    f"the one keyword still available, because 'vera serve' "
                    f"invokes it from the host rather than from Vera source."
                )
            else:
                rationale = (
                    f"'{n}' is a keyword the grammar reserves in expression "
                    f"position, not an ordinary identifier. The declaration "
                    f"parses only because the lexer reads '{n}' as a name "
                    f"after 'fn'; in a body '{n}' is always lexed as the "
                    f"keyword, so '{n}(...)' does not parse as a call and "
                    f"no unqualified call site can reach this declaration. "
                    f"The one route that previously could — a "
                    f"module-qualified 'mod::{n}(...)' on an exported "
                    f"function — is deliberately closed by this reservation "
                    f"rather than left half-usable. Vera provides exactly "
                    f"one way to express each construct, so a keyword names "
                    f"that construct and nothing else."
                )
                fix = (
                    f"Rename the function to an identifier that is not a "
                    f"keyword — '{n}_fn', or better a name describing what "
                    f"it computes — and update its call sites. The "
                    f"reservation is on the whole identifier, so a longer "
                    f"name that merely begins with '{n}' (such as "
                    f"'{n}_value') is an ordinary function name. 'handle' is "
                    f"the one keyword still available, because 'vera serve' "
                    f"invokes 'handle(@Request -> @Response)' from the host "
                    f"rather than from Vera source."
                )
            self._error(
                decl,
                f"Function name '{n}' is reserved.",
                rationale=rationale,
                fix=fix,
                spec_ref='Chapter 5, Section 5.2 "Function Declaration Syntax"',
                error_code="E153",
            )
        for wfn in decl.where_fns or ():
            self._check_reserved_fn_name(wfn)

    def _check_library_fn_names(self, decl: ast.FnDecl) -> bool:
        """E154 for a function, or a ``where`` helper of one at any depth,
        named in the library's reserved namespace (#1731).  Returns whether
        *decl*'s own name was refused."""
        refused = self._refuse_library_name(
            decl, decl.name, "function", declared=True)
        for wfn in decl.where_fns or ():
            self._check_library_fn_names(wfn)
        return refused

    def _library_name_suggestion(self, name: str) -> str:
        """The replacement every E154 that prints one suggests for *name*
        (#1731): :func:`vera.prelude.outside_library_namespace`, asked with
        every name refused whatever the program declares and every name
        this namespace declares (:func:`_declared_names`).  A name only an
        import or the prelude supplies is not taken: a declaration of the
        program's own shadows it (spec §8.4.1, §8.5.2)."""
        from vera.prelude import outside_library_namespace

        refused = _refused_everywhere()
        own = self._namespace_names
        return outside_library_namespace(
            name, lambda n: n in refused or n in own)

    def _refuse_library_name(
        self, node: ast.Node, name: str, kind: str, *, declared: bool,
    ) -> bool:
        """E154 for a function or operation *name* in the library's reserved
        namespace (#1731, spec §8.4.1), written by a program: declared
        (*declared*) or mentioned (a call, a qualified or a module call, a
        handler clause, an import's name list).  Returns whether it refused.

        The library's own sources are exempt: its built-ins share such
        functions among themselves.  The text does not depend on whether
        the library declares *name*, so a program cannot probe which exist;
        a mention is E154 whether or not anything declares it, never E200.
        """
        if self._prelude_namespace or not in_library_namespace(name):
            return False
        suggestion = self._library_name_suggestion(name)
        if name[:1].isupper():
            # The type form, which a mention reaches only in an import's
            # name list: every other position that writes a type name is
            # E154's type rails' or draws the unknown-name code.
            self._error(
                node,
                f"{kind.capitalize()} name '{name}' is reserved for the "
                f"library.",
                rationale=(
                    "Names beginning with 'Vera' followed by an uppercase "
                    "letter or digit are the library's own types, the type "
                    "form of the namespace that names beginning with 'vera_' "
                    "hold for its functions. No module can declare one, so "
                    "none can export one, and the name is refused wherever a "
                    "program writes it, whether or not the library declares "
                    "it."
                ),
                fix=(
                    f"Import a {kind} whose name does not begin with 'Vera' "
                    f"followed by an uppercase letter or digit. If this is "
                    f"your own {kind}, rename it (for example "
                    f"'{suggestion}'), here and where it is declared."
                ),
                spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
                error_code="E154",
            )
            return True
        rationale = (
            "Names beginning with 'vera_' are the library's own functions, "
            "the function-name form of the namespace that names beginning "
            "with 'Vera' followed by an uppercase letter or digit hold for "
            "its types. The library's built-ins share these functions among "
            "themselves; a program reaches them only through the built-ins, "
            "so the name is refused wherever a program writes it, whether "
            "or not the library declares it, and the library can add one "
            "without breaking a program."
        )
        if declared:
            fix = (
                f"Rename the {kind} to a name that does not begin with "
                f"'vera_' (for example '{suggestion}') and update every use "
                f"of it."
            )
        else:
            fix = (
                f"Call the built-in that does what you need ('vera builtins' "
                f"lists them). If this is your own {kind}, rename it to a "
                f"name that does not begin with 'vera_' (for example "
                f"'{suggestion}'), here and where it is declared."
            )
        self._error(
            node,
            f"{kind.capitalize()} name '{name}' is reserved for the library.",
            rationale=rationale,
            fix=fix,
            spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
            error_code="E154",
        )
        return True

    # -----------------------------------------------------------------
    # #1433: one declaration per name per namespace (spec §8.5.5)
    # -----------------------------------------------------------------
    #
    # Every namespace the checker registers a declared name into was a
    # table written last-wins, with no duplicate check: a second declaration
    # replaced the first, the first became unreachable, and the program
    # failed later and elsewhere — two `where` helpers or two top-level
    # functions as wasm-tools' `duplicate func identifier` against a symbol
    # the author never wrote, two clauses for one operation as a handler that
    # silently ran the later one, two `data` declarations of one name as an
    # exhaustiveness error describing the wrong one.  Each namespace now
    # refuses the second and later declarations of a name with E184, at the
    # surplus declaration, and the FIRST stays the one every use resolves
    # against: the surplus is not registered, and (for a declaration with a
    # body) not checked, so no diagnostic reports it against the first's
    # signature.  That is the posture E151 takes for a built-in redefinition,
    # and it keeps the report to one error per surplus declaration.
    #
    # `tests/test_duplicate_names_1433.py` enumerates the namespaces from the
    # tables registration writes (`TypeEnv`, the Info records, the AST's
    # declaration lists) and holds a row for each; a namespace added without
    # one fails there.

    #: The namespace a top-level declaration's name goes in, and the noun an
    #: E184 calls it.  `data` and `type` share one: `_resolve_named_type`
    #: answers a type position's name from the aliases before the data
    #: types, so a `data Foo` beside a `type Foo` was unreachable in every
    #: type position whichever came first.
    _DECL_NAMESPACES: ClassVar[dict[type[ast.Decl], tuple[str, str]]] = {
        ast.FnDecl: ("function", "function"),
        ast.DataDecl: ("type", "data type"),
        ast.TypeAliasDecl: ("type", "type alias"),
        ast.EffectDecl: ("effect", "effect"),
        ast.AbilityDecl: ("ability", "ability"),
    }

    def _refuse_surplus_declaration(self, decl: ast.Decl) -> bool:
        """E184 for a top-level name this file has already declared.

        Returns ``True`` when ``decl`` is the surplus, so the caller skips
        registering it; its id joins ``_refused_decl_ids`` so the check
        phase skips its body too.  A duplicate across FILES is not this
        rule: a local declaration shadows an import (§8.5.2), and two
        imports supplying one name are E155/E156/E157 (§8.5.2.2).
        """
        entry = self._DECL_NAMESPACES.get(type(decl))
        name = getattr(decl, "name", None)
        if entry is None or not isinstance(name, str):
            return False
        namespace, noun = entry
        first = self._ns_first_decls.get((namespace, name))
        if first is None:
            self._ns_first_decls[(namespace, name)] = decl
            return False
        first_noun = self._DECL_NAMESPACES[type(first)][1]
        self._report_duplicate_name(
            decl, noun=noun, name=name, scope="this file", first=first,
            first_noun=None if first_noun == noun else first_noun,
        )
        self._refused_decl_ids.add(id(decl))
        return True

    def _check_duplicate_names_in_fn(self, decl: ast.FnDecl) -> None:
        """E184 inside the namespaces ``decl`` opens: its ``where`` block and
        its ``forall`` list, and — recursively — its helpers' own.

        A ``where`` block is a namespace per BLOCK (§5.6.2): a helper may
        carry a block of its own, and a name there is not a collision with
        the enclosing block's, because codegen names the two
        ``f$where$h$where$k`` and ``f$where$k`` and the scoped lookup finds
        the nearer.  The scoped lookup takes the FIRST same-named helper of
        a frame, so a surplus helper was unreachable, and codegen emitted
        both as ``$f$where$h``.  A surplus helper is refused whole — its own
        block and ``forall`` list are not inspected, since its body will not
        be checked either.

        A helper's own ``forall`` list is a namespace of its own: a binder
        there shadows an enclosing function's parameter of the same name
        inside the helper (§5.6.2), so only a repeat WITHIN one list is a
        duplicate.
        """
        self._check_duplicate_type_params(decl, f"function '{decl.name}'")
        seen: dict[str, ast.FnDecl] = {}
        for wfn in decl.where_fns or ():
            # A helper refused already — redefining a built-in (E151) — is
            # not registered, so it holds no name for a later one to repeat,
            # the posture `_register_all` takes for a top-level declaration.
            if id(wfn) in self._refused_decl_ids:
                continue
            first = seen.get(wfn.name)
            if first is None:
                seen[wfn.name] = wfn
                continue
            self._report_duplicate_name(
                wfn, noun="'where' helper", name=wfn.name,
                scope=f"the 'where' block of '{decl.name}'", first=first,
            )
            self._refused_decl_ids.add(id(wfn))
        for wfn in decl.where_fns or ():
            if id(wfn) not in self._refused_decl_ids:
                self._check_duplicate_names_in_fn(wfn)

    def _check_duplicate_type_params(
        self,
        decl: (ast.FnDecl | ast.DataDecl | ast.TypeAliasDecl
               | ast.EffectDecl | ast.AbilityDecl),
        owner: str,
    ) -> None:
        """E184 for a type parameter bound twice in one list.

        Twice in one list — ``forall<T, T>`` — binds one name twice into
        ``env.type_params``, so every ``@T`` names both and the list's arity
        is not the number of types a use supplies.  The binders of one list
        share the declaration's position, so each report names its binder's
        place in the list: two identical reports would be one after the
        checker's exact-duplicate dedup, and ``forall<T, T, T>`` has two
        surplus binders to remove.
        """
        binders = (
            decl.forall_vars if isinstance(decl, ast.FnDecl)
            else decl.type_params
        ) or ()
        first_at: dict[str, int] = {}
        for at, tv in enumerate(binders, start=1):
            if tv in first_at:
                self._report_duplicate_name(
                    decl, noun="type parameter", name=tv,
                    scope=f"{owner} (position {at} of its list)",
                    first=None,
                    first_scope=f"{owner} (position {first_at[tv]})",
                )
            first_at.setdefault(tv, at)

    def _distinct_ops(
        self, decl: ast.EffectDecl | ast.AbilityDecl, kind: str,
    ) -> list[ast.OpDecl]:
        """``decl``'s operations, with E184 for each surplus one.

        An effect or ability is a namespace of operations: a second ``op a``
        replaced the first in the registry, so every call and every handler
        clause for ``a`` met only the later signature.  The surplus is
        reported and left out, so the first is the one registered.
        """
        first_ops: dict[str, ast.OpDecl] = {}
        distinct: list[ast.OpDecl] = []
        for op in decl.operations:
            first = first_ops.setdefault(op.name, op)
            if first is not op:
                self._report_duplicate_name(
                    op, noun="operation", name=op.name,
                    scope=f"{kind} '{decl.name}'", first=first,
                )
                self._refused_decl_ids.add(id(op))
                continue
            # #1731: an operation in the library's reserved namespace.
            self._refuse_library_name(op, op.name, "operation", declared=True)
            distinct.append(op)
        return distinct

    def _check_builtin_ability_redeclaration(
        self, decl: ast.AbilityDecl,
    ) -> bool:
        """E185 when ``decl`` redeclares a built-in ability (#1433).

        Returns ``True`` when refused, so the caller does not register it
        over the built-in in ``env.abilities``.  Name-keyed and
        unconditional, like E152 for effects: code generation compiles every
        ``eq``, ``compare``, ``hash`` and ``show`` against the built-in and
        never reads the declaration, so a changed signature was checked
        against the declaration and run against the built-in — a ``@Nat``
        result held -7 — and a faithful copy is a second spelling of the
        built-in, which spec §0.2.3 forbids.
        """
        if decl.name not in builtin_ability_names():
            return False
        self._report_builtin_ability(
            decl, what=f"Ability '{decl.name}' redeclares",
            builtin=decl.name,
            fix=(
                f"Delete this 'ability {decl.name}' declaration: the built-in "
                f"'{decl.name}' is always in scope, in constraints such as "
                f"'forall<T where {decl.name}<T>>'. If you mean a different "
                f"ability, give it a distinct name."
            ),
        )
        return True

    def _claim_ability_op(
        self, decl: ast.AbilityDecl, op: ast.OpDecl,
    ) -> bool:
        """Register ``op``'s name in the one ability-operation namespace.

        A bare call names an ability operation without its ability, and
        ``lookup_ability_op`` answered it with the FIRST ability declaring
        the name — the built-ins first — so a second declaration was
        unreachable and the binding was chosen by declaration order.  An
        operation named after a built-in ability's is E185; one another
        ability in this file already declares is E184.  Returns ``False``
        for a refused operation, which is not registered.
        """
        builtin = builtin_ability_ops().get(op.name)
        if builtin is not None:
            self._report_builtin_ability(
                op, what=f"Operation '{op.name}' of ability '{decl.name}' "
                         f"redeclares an operation of",
                builtin=builtin,
                fix=(
                    f"Rename the operation: '{op.name}' is the built-in "
                    f"ability '{builtin}'s, and a bare call "
                    f"'{op.name}(...)' always reaches the built-in."
                ),
            )
            self._refused_decl_ids.add(id(op))
            return False
        prior = self._ns_ability_ops.get(op.name)
        if prior is not None:
            owner, first = prior
            self._report_duplicate_name(
                op, noun="ability operation", name=op.name,
                scope=f"ability '{decl.name}'", first=first,
                first_scope=f"ability '{owner}'",
                why=(
                    f"Ability operations share one namespace across every "
                    f"ability in scope: a bare call '{op.name}(...)' names "
                    f"the operation and not its ability, so it could reach "
                    f"only one of the two — chosen by declaration order, "
                    f"which the program does not state — and the other "
                    f"could never be called."
                ),
            )
            self._refused_decl_ids.add(id(op))
            return False
        self._ns_ability_ops[op.name] = (decl.name, op)
        return True

    def _report_builtin_ability(
        self, node: ast.Node, *, what: str, builtin: str, fix: str,
    ) -> None:
        """The one E185 site: a declaration takes a built-in ability's name,
        or one of its operations'."""
        self._error(
            node,
            f"{what} the built-in ability '{builtin}'.",
            rationale=(
                f"'{builtin}' is a built-in ability (spec §9.8.1), always in "
                f"scope. Code generation compiles its operations against the "
                f"built-in and never reads a declaration, so a declaration "
                f"that changes a signature is checked against one meaning "
                f"and run against another, and one that repeats it is a "
                f"second spelling of the built-in."
            ),
            fix=fix,
            spec_ref='Chapter 9, Section 9.8.1 "Built-in Abilities"',
            error_code="E185",
        )

    def _report_duplicate_name(
        self,
        node: ast.Node,
        *,
        noun: str,
        name: str,
        scope: str,
        first: ast.Node | None,
        first_scope: str | None = None,
        first_noun: str | None = None,
        why: str | None = None,
        fix: str | None = None,
    ) -> None:
        """The one E184 site: ``name`` is declared twice in one namespace.

        Located on the SURPLUS declaration, with the first's line in the
        rationale so the pair can be found from either end: the earlier is
        the one a reader takes as intended, and it is the one every use
        resolves against.  ``first`` is ``None`` for a type parameter
        repeated in one list, whose binders share a line and carry no
        position of their own.  ``first_scope`` names where the first
        declaration is when that is not ``scope`` itself — another ability's
        operation list, or another place in one type-parameter list — and
        ``why``, when given, says why the two are one namespace.
        """
        line = first.span.line if first is not None and first.span else 0
        at = f" at line {line}" if line else ""
        as_ = f", as a {first_noun}" if first_noun else ""
        reason = why or (
            f"A name is declared once per namespace: two declarations of it "
            f"have no distinguishing spelling, so every use of '{name}' "
            f"would reach only one of them — chosen by declaration order, "
            f"which the program does not state — and the other could never "
            f"be used."
        )
        self._error(
            node,
            f"Duplicate {noun} '{name}' in {scope}.",
            rationale=(
                f"'{name}' is already declared in {first_scope or scope}"
                f"{at}{as_}. {reason}"
            ),
            fix=fix or (
                f"Rename this {noun} and update the uses that mean it, or "
                f"delete it if the two are meant to be the same {noun}."
            ),
            spec_ref='Chapter 8, Section 8.5.5 "One Declaration per Name"',
            error_code="E184",
        )

    def _check_builtin_effect_redeclaration(
        self, decl: ast.EffectDecl,
    ) -> bool:
        """Emit E152 if ``decl`` redeclares a built-in effect (#1149).

        Returns ``True`` when rejected, so the caller can skip registering it
        over the canonical entry in ``env.effects``.

        The rule is name-keyed and unconditional — it does not compare the
        declared operations against the built-in's.  Codegen routes a
        qualified ``Effect.op(...)`` to the host import by QUALIFIER name and
        never consults the declaration, so a divergent block miscompiles; and
        a *faithful* block is still a second textual spelling of the same
        program, which spec §0.2 design goal 3 (one canonical form) forbids.
        """
        if decl.name not in builtin_effect_names():
            return False
        en = decl.name
        self._error(
            decl,
            f"Effect '{en}' redeclares a built-in effect.",
            rationale=(
                f"'{en}' is a built-in effect (spec §9.5) — its operations "
                f"are always in scope for a function that declares "
                f"'effects(<{en}>)', so this block is a second way to write "
                f"a program the built-in already expresses, which Vera does "
                f"not allow. It is also silently unsound: codegen lowers "
                f"every qualified '{en}.op(...)' call to the fixed host "
                f"import selected by the qualifier and never reads this "
                f"declaration, so an operation signature that diverges from "
                f"the built-in passes 'check' and 'compile' and then traps "
                f"at 'run' on structurally invalid WASM."
            ),
            fix=(
                f"Delete this 'effect {en}' block — the built-in operations "
                f"are available automatically once a function declares "
                f"'effects(<{en}>)'. If you intend a genuinely different "
                f"effect, give it a distinct name (e.g. '{en}Custom')."
            ),
            spec_ref='Chapter 9, Section 9.5 "Built-in Effects"',
            error_code="E152",
        )
        return True

    def _check_alias_cycles(self, program: ast.Program) -> None:
        """Detect cyclic type aliases and emit `[E132]`.

        Spec §2.6.3 requires the alias reference graph to be acyclic.
        This walks the directed graph whose nodes are the program's
        aliases and whose edges run from an alias to every other alias
        its target *structurally* references — the target's own
        `NamedType` head, every `type_arg` at any nesting depth, and
        the base of any `RefinementType` wrapper.

        The rule is structural: not every cyclic spelling would fail
        later on its own.  `type F = Future<F>` crashes codegen with a
        `RecursionError` (#1059 — `_type_expr_to_wasm_type` recurses
        through `Future`'s type argument); `type L = Array<L>` compiles
        to a degenerate type whose only inhabitant is `[]`; a
        self-reference inside a type argument the generic alias
        discards (`type W<T> = Int; type C = W<C>`) even resolves to
        the generic's concrete body.  All are rejected by the one
        acyclicity rule rather than by enumerating which spellings
        happen to crash — no usage analysis of generic parameters.

        Descending into `type_args` is the #1059 extension.  The original
        #648 pass mirrored codegen's alias walker exactly — bare
        `type A = B` references and `RefinementType` bases only — and so
        followed no `type_arg` edge, silently admitting every
        through-`type_arg` cycle.

        A generic alias's own type *parameters* are excluded from the
        reference set: in `type Box<T> = Array<T>` the `T` is bound
        locally and never counts as a reference to a same-named alias,
        so a parameterised abbreviation is not mistaken for a self-cycle.
        """
        alias_decls: dict[str, ast.TypeAliasDecl] = {}
        for tld in program.declarations:
            # #1433: a surplus declaration (E184) was not registered, so it
            # is not part of the alias graph either — and an alias that
            # repeats a `data` name would otherwise be the first alias of
            # that name here, and report a second error against itself.
            if (isinstance(tld.decl, ast.TypeAliasDecl)
                    and id(tld.decl) not in self._refused_decl_ids):
                alias_decls.setdefault(tld.decl.name, tld.decl)

        # Standard three-colour DFS: `on_stack` (grey) holds the current
        # path so a back-edge into it is a cycle; `safe` (black) holds
        # aliases fully explored with no cycle reachable; `reported`
        # suppresses a second diagnostic for aliases already named in an
        # emitted cycle (one E132 per cycle is enough to act on).
        # Iterative with an explicit frame stack: a *legal* alias chain
        # declared deepest-first would recurse once per hop and overflow
        # Python's call stack around a thousand aliases — a checker
        # crash on valid input, the acyclic sibling of the #1059
        # RecursionError (PR #1066 review).
        safe: set[str] = set()
        reported: set[str] = set()

        def refs_of(name: str) -> list[str]:
            decl = alias_decls[name]
            return self._referenced_aliases(
                decl.type_expr, alias_decls, set(decl.type_params or ())
            )

        def visit(root: str) -> None:
            path = [root]
            on_stack = {root}
            # Each frame pairs an alias with an iterator over its
            # outgoing references; exhausting the iterator pops the
            # frame (the alias is fully explored).
            frames: list[tuple[str, Iterator[str]]] = [
                (root, iter(refs_of(root)))
            ]
            while frames:
                name, refs_iter = frames[-1]
                ref = next(refs_iter, None)
                if ref is None:
                    frames.pop()
                    safe.add(name)
                    on_stack.discard(name)
                    path.pop()
                    continue
                if ref in on_stack:
                    cycle = path[path.index(ref):] + [ref]
                    if not any(n in reported for n in cycle):
                        self._error(
                            alias_decls[cycle[0]],
                            f"Cyclic type alias `{cycle[0]}`: "
                            f"{' -> '.join(cycle)}.",
                            rationale=(
                                "Type aliases must form an acyclic "
                                "reference graph: expanding an alias must "
                                "reach a concrete type in finitely many "
                                "steps.  Cycles threaded through `Future` "
                                "type arguments crash codegen with "
                                "unbounded recursion; every other cyclic "
                                "spelling is rejected by the same "
                                "structural rule rather than special-cased "
                                "by whether it happens to compile."
                            ),
                            fix=(
                                "Replace one alias in the cycle with a "
                                "concrete type, or with an `ADT` declared "
                                "via `data` (which can be self-referential "
                                "because the indirection is a heap "
                                "pointer)."
                            ),
                            spec_ref='Chapter 2, Section 2.6.3 "Type Aliases with Refinements"',
                            error_code="E132",
                        )
                        reported.update(cycle)
                    continue
                if ref in safe or ref in reported:
                    continue
                path.append(ref)
                on_stack.add(ref)
                frames.append((ref, iter(refs_of(ref))))

        for name in alias_decls:
            if name in safe or name in reported:
                continue
            visit(name)

    @staticmethod
    def _referenced_aliases(
        te: ast.TypeExpr,
        aliases: dict[str, ast.TypeAliasDecl],
        exclude: set[str],
    ) -> list[str]:
        """Alias names `te` structurally references, outer-to-inner and
        left-to-right so the reported cycle path is deterministic.

        Descends into `NamedType.type_args` (so a self-reference buried
        in `Future<F>` / `Array<L>` is seen — the #1059 extension) and
        `RefinementType.base_type` (so a cycle hidden behind a refinement
        wrapper is seen — #648).  `FnType` parameter/return positions are
        deliberately NOT descended: a function value is a table-index
        (pointer) indirection, so an alias reference there never
        recursively expands the alias's representation — the same
        exemption spec 2.6.3 grants `data` ADTs.  `type FA = fn(FA ->
        Int) effects(pure);` therefore registers cleanly (and
        self-application is separately bounded by finite alias
        unfolding at the use site).
        `exclude` holds the enclosing alias's own type parameters, which
        are locally bound and never count as a reference to a like-named
        alias.

        Iterative (explicit stack) so a deeply nested spelling cannot
        overflow the Python call stack; pushes type_args reversed to
        keep the traversal depth-first left-to-right.
        """
        out: list[str] = []
        stack: list[ast.TypeExpr] = [te]
        while stack:
            t = stack.pop()
            if isinstance(t, ast.NamedType):
                if t.name in aliases and t.name not in exclude:
                    out.append(t.name)
                stack.extend(reversed(t.type_args or ()))
            elif isinstance(t, ast.RefinementType):
                stack.append(t.base_type)
        return out

    def _register_decl(
        self, decl: ast.Decl, visibility: str | None = None,
    ) -> None:
        """Register a single declaration's signature."""
        if isinstance(decl, ast.DataDecl):
            self._register_data(decl, visibility=visibility)
        elif isinstance(decl, ast.TypeAliasDecl):
            self._register_alias(decl)
        elif isinstance(decl, ast.EffectDecl):
            self._register_effect(decl)
        elif isinstance(decl, ast.FnDecl):
            self._register_fn(decl, visibility=visibility)
        elif isinstance(decl, ast.AbilityDecl):
            self._register_ability(decl)

    #: The built-in type names a ``data`` declaration may not take (#1397,
    #: #1547), because a declaration of one cannot be told apart from the
    #: built-in.
    #:
    #: ``Future`` is the transparent wrapper: several derivations peel a
    #: ``Future<…>`` spelling before asking what the name means, so a declared
    #: ``data Future`` compiled to a module that fails to load.
    #:
    #: ``Tuple`` is the variadic product carrier, recognised by name at render
    #: time: ``show`` under a user ``data Tuple`` dropped the constructor name
    #: and printed ``(7)``, and equality was refused (E243) against the
    #: BUILT-IN's non-Eq fields.  Applying the declared-ADT guard there was
    #: measured REGRESSING the built-in (``show(Tuple(1, 2))`` rendered
    #: ``Tuple(1, 2)`` instead of ``(1, 2)``), so the answer is the one Vera
    #: already gives in the neighbouring namespaces: the name is reserved.
    #:
    #: The built-in types ``Array``, ``Map`` and ``Set`` for another reason.  The resolution spine tells a NAME a namespace writes apart
    #: from a declaration (#1321/#1331), but the checker gives a value of the
    #: container and a value of a declaration taking the same number of type
    #: arguments one type, ``AdtType(name, args)``, so nothing downstream can
    #: tell the two VALUES apart: ``show([1, 2])`` beside a ``data Array<T>`` built a module that fails
    #: to load (#1547).  A different count was told apart (#1539), but a
    #: name that meant the container at one count and the declaration at
    #: another is a trap, so the name is reserved at every count.
    #:
    #: The prelude's data types are reserved too (#1469), at every binder:
    #: :func:`vera.prelude.reserved_type_names` composes the whole set, and
    #: this tuple is its built-in-type part, which the two rationales below
    #: explain.  ``tests/test_name_resolution_spine_1316.py`` reads this
    #: tuple instead of restating it.
    _SPECIAL_CASED_BUILTIN_ADTS = BUILTIN_TYPE_NAMES

    #: The names reserved in the CONSTRUCTOR namespace as well: the two whose
    #: built-in has a constructor of that name, whose layout slot a user's
    #: constructor would take (PR #1404 review).  No built-in constructor is
    #: called ``Array``, ``Map`` or ``Set``, so a constructor of
    #: one of those names collides with nothing and stays legal.
    _SPECIAL_CASED_BUILTIN_CTORS = BUILTIN_TYPE_CONSTRUCTORS

    def _check_special_cased_builtin_adt(
        self, node: ast.Node, name: str, kind: str,
    ) -> bool:
        """Refuse a declaration that takes a reserved built-in type name
        (#1397, #1547).

        The same rule E151 applies to built-in FUNCTIONS and E152 to built-in
        EFFECTS: a name whose meaning the compiler hard-codes cannot also be
        a user declaration, because nothing downstream can tell the two
        apart.  Accepting it was silent for ``Tuple`` — ``show`` dropped the
        constructor name: the outcome DESIGN §0.2 excludes.

        Asked in BOTH namespaces a declaration can put the name in, because
        the collision is keyed differently downstream in each and closing
        only one leaves the other open (PR #1404 review):

        * as a ``data`` TYPE name — the render, compare and layout
          derivations branch on the type's base name, and for a container
          the checker gives the built-in's values and the declaration's one
          type;
        * as a CONSTRUCTOR name inside any ADT, for ``Tuple`` and ``Future``
          (:attr:`_SPECIAL_CASED_BUILTIN_CTORS`) — codegen flattens
          ``ctor_layouts`` by constructor name across every ADT, and both
          the tuple construction site and the SMT synthesis door key on
          ``expr.name``.  A ``data Box { Tuple(Bool) }`` therefore won the
          built-in carrier's flat layout slot with its own fixed layout, and
          was measured, while ``@Nat`` was a u64, DISARMING the #820
          widening guard on a genuine built-in tuple construction elsewhere
          in the same program (a ``@Nat`` above ``i64.MAX`` stored and read
          back negative, no trap),
          while the verifier stopped obligating it because
          ``_lookup_constructor_info`` found the user's constructor.

        A PRIMITIVE type name (#1497) is refused as a ``data`` type and as a
        ``type`` alias alike: ``_resolve_named_type`` answers ``Int``,
        ``Bool``, ``String`` and the rest from :data:`~vera.types.PRIMITIVES`
        before it consults any declaration, so ``type Int = Bool;`` or
        ``data Int { I(Bool) }`` was accepted and could never be named — every
        ``@Int`` still meant the primitive.

        Returns ``True`` for every refusal, so the caller does not register
        the declaration: registered, a primitive's drew secondary errors
        that named the same type on both sides ("has type Int, expected
        Int"), and a built-in type's typed its constructors' values as the
        built-in and took the built-in's own type arguments from it, so
        `Wrap(1)` read as a `Map` and `@Map<String, Int>` was refused as a
        type with no parameters (#1563).
        """
        if self._prelude_namespace:
            # #1679: the prelude's own names are not reserved in it.
            return False
        from vera.prelude import prelude_adt_names, reserved_type_names

        primitive = name in PRIMITIVES and kind in ("data type", "type alias")
        if primitive:
            subject = f"declared as a {kind}"
            rationale = (
                f"'{name}' is a primitive type. Every type position resolves "
                f"'{name}' to the primitive before it consults any "
                f"declaration, so this {kind} could never be named: each "
                f"'@{name}' in the program would still mean the primitive."
            )
        elif (kind == "data type"
                and name in self._SPECIAL_CASED_BUILTIN_ADTS
                and name not in self._SPECIAL_CASED_BUILTIN_CTORS):
            subject = "redeclared as a data type"
            rationale = (
                f"'{name}' is a built-in type. Declared with the "
                f"built-in's number of type arguments, it is the same type "
                f"as the built-in to the type checker, so a built-in "
                f"'{name}' value would be accepted where this declaration's "
                f"is expected and read through the wrong layout when the "
                f"program runs. The name is reserved at every number of "
                f"type arguments, so that it has one meaning."
            )
        elif kind == "data type" and name in self._SPECIAL_CASED_BUILTIN_ADTS:
            subject = "redeclared as a data type"
            rationale = (
                f"'{name}' is recognised by name throughout "
                f"code generation — how it is rendered, compared and laid "
                f"out. A declaration of that name cannot be told apart from "
                f"the built-in, so the program would compile against a "
                f"mixture of the two."
            )
        elif (kind == "constructor"
                and name in self._SPECIAL_CASED_BUILTIN_CTORS):
            subject = "used as a constructor name"
            rationale = (
                f"Constructor layouts are held in one table keyed by "
                f"constructor name across every data type, so a "
                f"constructor called '{name}' displaces the built-in's "
                f"entry rather than sitting beside it. The declared "
                f"constructor is then unreachable — a '{name}(...)' call "
                f"still resolves to the built-in — while the built-in's own "
                f"uses elsewhere in the program are compiled against this "
                f"declaration's layout."
            )
        elif (kind in ("data type", "type alias", "type parameter")
                and name in reserved_type_names()):
            # #1469: the prelude is a module whose names are reserved, and
            # so are the built-in types', at every binder that declares a
            # type name.  Refused, and not registered, so every use of the
            # name keeps meaning the prelude's or the built-in's type.
            subject = f"declared as a {kind}"
            owner = ("the prelude declares it"
                     if name in prelude_adt_names()
                     else "it is a built-in type")
            rationale = (
                f"'{name}' is reserved: {owner}, and it is in scope in "
                f"every file. A second type of that name would let a value "
                f"of one be accepted where the other is expected and read "
                f"through the wrong layout, or a built-in build the one the "
                f"program did not mean. The name is reserved in every file "
                f"and at every number of type arguments, so that it has one "
                f"meaning."
            )
        else:
            return False
        what = "prelude" if name in prelude_adt_names() else "built-in"
        self._error(
            node,
            f"'{name}' is a reserved {what} type name, so it cannot be "
            f"{subject}.",
            rationale=rationale,
            fix=(
                f"Rename the {kind} to a name no prelude or built-in type "
                f"uses (for example 'My{name}'), and update every use of "
                f"it. If you meant the {what} '{name}', use it directly "
                f"instead of declaring it."
            ),
            spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
            error_code="E158",
        )
        return True

    def _check_sibling_ctor_collision(
        self, ctor: ast.Constructor, owner: str,
    ) -> None:
        """Refuse two data declarations in one namespace sharing a
        constructor name (#1425, spec §8.4).

        The intra-namespace sibling of E157 (two imports).  Spec §8.4 puts
        both under one rule — a constructor name clash is "rejected at check
        time, in whichever namespace holds the clash: the entry program's,
        or any module's" — and this is the namespace that had no rail.

        Accepting it was not merely untidy: resolution is by bare name with
        the last declaration winning, so the pair produced diagnostics that
        named neither declaration (`[E212] Constructor 'Node' expects 1
        field(s), got 2` — the OTHER type's arity) and, before #1414's
        per-owner layout keying, a silently wrong value.

        Deliberately NOT fired for the two shadowing shapes §8.4.1 and
        §8.5.2 make legal, neither of which is a second declaration in this
        namespace: a constructor named like a PRELUDE one (#1469 reserves
        the prelude's type and function names, not its constructors;
        ``tests/conformance/ch09_user_ctor_shadows_prelude_ctor.vera``), and
        shadowing an IMPORTED constructor.
        """
        first = self._ns_ctor_owners.get(ctor.name)
        if first is None:
            self._ns_ctor_owners[ctor.name] = owner
            return
        if first == owner:
            # One declaration listing a constructor twice is E184, reported
            # (and skipped) by `_register_data` before this runs, and a
            # second declaration of the TYPE is refused before registration
            # (#1433) — so neither reaches here as a sibling collision.
            return
        self._error(
            ctor,
            f"Constructor '{ctor.name}' is already declared by data type "
            f"'{first}' in this file.",
            rationale=(
                f"Constructor names are resolved by name alone, so one "
                f"namespace cannot hold two constructors called "
                f"'{ctor.name}' — a call could not say which type it "
                f"builds, and the diagnostics it produces would describe "
                f"whichever declaration was registered last rather than "
                f"the collision itself."
            ),
            fix=(
                f"Rename this constructor, or rename '{first}'s. The rule "
                f"is two declarations in ONE file; shadowing a prelude "
                f"type's constructor stays legal."
            ),
            spec_ref='Chapter 8, Section 8.4 "Visibility"',
            error_code="E159",
        )

    def _register_data(
        self, decl: ast.DataDecl, visibility: str | None = None,
    ) -> None:
        """Register an ADT and its constructors."""
        if self._check_special_cased_builtin_adt(decl, decl.name, "data type"):
            # #1497, #1563: refused, and not registered: every `@Int` means
            # the primitive and every `@Map<K, V>` the built-in, so a
            # registered `data Int` or `data Map` could only draw errors at
            # code that is not wrong.  Its constructors are remembered, so a
            # use of one reports nothing further (the E151 posture).
            self._refused_decl_ids.add(id(decl))
            self._refused_ctor_names.update(c.name for c in decl.constructors)
            if decl.name in BUILTIN_TYPE_NAMES:
                self._refused_type_names.add(decl.name)
            return
        self._check_reserved_type_name(decl)
        self._check_reserved_type_params(decl)
        self._check_duplicate_type_params(decl, f"data type '{decl.name}'")
        # #1208: allocate the declaration index BEFORE resolving anything, so
        # data and alias registrations interleave in source order.
        decl_index = self.env.next_decl_index()
        # Set up type params for resolving constructor field types
        saved_params = dict(self.env.type_params)
        if decl.type_params:
            for tv in decl.type_params:
                self.env.type_params[tv] = TypeVar(tv)

        identity = self._type_identity(decl.name)
        ctors: dict[str, ConstructorInfo] = {}
        first_ctors: dict[str, ast.Constructor] = {}
        for ctor in decl.constructors:
            # #1433: one declaration listing a constructor twice.  Refused
            # and not registered, so the first stays the constructor every
            # call and pattern resolves to; E159 is the sibling for two
            # DECLARATIONS sharing one.
            first_ctor = first_ctors.setdefault(ctor.name, ctor)
            if first_ctor is not ctor:
                self._report_duplicate_name(
                    ctor, noun="constructor", name=ctor.name,
                    scope=f"data type '{decl.name}'", first=first_ctor,
                )
                self._refused_decl_ids.add(id(ctor))
                continue
            self._check_reserved_decl_name(
                ctor, ctor.name, "constructor", prelude_occupies=False,
            )
            self._check_special_cased_builtin_adt(
                ctor, ctor.name, "constructor",
            )
            self._check_sibling_ctor_collision(ctor, decl.name)
            if ctor.name in self._SPECIAL_CASED_BUILTIN_CTORS:
                # Registration continues past `_error` so the rest of the
                # declaration still reports, but a REFUSED constructor must
                # not land in `env.constructors` — nothing downstream should
                # be able to resolve a name the checker has just rejected
                # (PR #1404 review).
                self._refused_decl_ids.add(id(ctor))
                continue
            field_types = None
            if ctor.fields is not None:
                field_types = tuple(
                    self._resolve_type(f) for f in ctor.fields)
            ci = ConstructorInfo(
                name=ctor.name,
                parent_type=identity,
                parent_type_params=decl.type_params,
                field_types=field_types,
            )
            ctors[ctor.name] = ci
            self.env.constructors[ctor.name] = ci

        self.env.data_types[identity] = AdtInfo(
            name=identity,
            type_params=decl.type_params,
            constructors=ctors,
            visibility=visibility,
            decl_index=decl_index,
        )
        # The name denotes this declaration here, whatever an import would
        # have it denote (§8.5.2), as the resolver pass binds it
        # (`_take_type_names`).

        self.env.type_params = saved_params

    def _type_identity(self, name: str) -> str:
        """The identity of the data type *name* this namespace declares
        (#1694): its name in the entry file, its link name in a module
        (:class:`vera.binding.DeclId`), so two modules' same-named types are
        two types and a value of one never passes for the other."""
        if self._resolved_as is None:
            return name
        from vera.binding import DeclId
        return DeclId(self._resolved_as, name, kind="data").link_name

    def _register_alias(self, decl: ast.TypeAliasDecl) -> None:
        """Register a type alias."""
        if self._check_special_cased_builtin_adt(decl, decl.name, "type alias"):
            self._refused_decl_ids.add(id(decl))  # #1497, as for `data`
            return
        self._check_reserved_type_name(decl)
        self._check_reserved_type_params(decl)
        self._check_duplicate_type_params(decl, f"type alias '{decl.name}'")
        decl_index = self.env.next_decl_index()
        # #1552: resolved as THE ALIAS RULE reads the namespace, or already,
        # when a declaration above this one named it.
        resolved = self._ns_aliases.resolve_decl(decl).resolved_type
        self.env.type_aliases[decl.name] = TypeAliasInfo(
            name=decl.name,
            type_params=decl.type_params,
            resolved_type=resolved,
            body=decl.type_expr,
            decl_index=decl_index,
        )

    def _register_effect(self, decl: ast.EffectDecl) -> None:
        """Register an effect and its operations."""
        self._check_reserved_decl_name(
            decl, decl.name, "effect", prelude_occupies=False,
        )
        self._check_reserved_type_params(decl)
        self._check_duplicate_type_params(decl, f"effect '{decl.name}'")
        saved_params = dict(self.env.type_params)
        if decl.type_params:
            for tv in decl.type_params:
                self.env.type_params[tv] = TypeVar(tv)

        ops: dict[str, OpInfo] = {}
        for op in self._distinct_ops(decl, "effect"):
            param_types = tuple(self._resolve_type(p) for p in op.param_types)
            ret_type = self._resolve_type(op.return_type)
            ops[op.name] = OpInfo(
                name=op.name,
                param_types=param_types,
                return_type=ret_type,
                parent_effect=decl.name,
            )

        self.env.effects[decl.name] = EffectInfo(
            name=decl.name,
            type_params=decl.type_params,
            operations=ops,
        )

        self.env.type_params = saved_params

    def _register_ability(self, decl: ast.AbilityDecl) -> None:
        """Register an ability and its operations."""
        self._check_reserved_decl_name(
            decl, decl.name, "ability", prelude_occupies=False,
        )
        self._check_reserved_type_params(decl)
        self._check_duplicate_type_params(decl, f"ability '{decl.name}'")
        saved_params = dict(self.env.type_params)
        if decl.type_params:
            for tv in decl.type_params:
                self.env.type_params[tv] = TypeVar(tv)

        ops: dict[str, OpInfo] = {}
        for op in self._distinct_ops(decl, "ability"):
            if not self._claim_ability_op(decl, op):
                continue
            param_types = tuple(
                self._resolve_type(p) for p in op.param_types)
            ret_type = self._resolve_type(op.return_type)
            ops[op.name] = OpInfo(
                name=op.name,
                param_types=param_types,
                return_type=ret_type,
                parent_effect=decl.name,  # stores ability name
            )

        self.env.abilities[decl.name] = AbilityInfo(
            name=decl.name,
            type_params=decl.type_params,
            operations=ops,
        )

        self.env.type_params = saved_params

    def _register_fn(
        self, decl: ast.FnDecl, visibility: str | None = None,
    ) -> None:
        """Register a function signature.

        Only the declaration itself: ``register_fn`` does not descend into
        ``where`` helpers (#1307), so a helper named after a built-in can no
        longer overwrite the canonical entry and needs no pre-registration
        strip.  Its E151 is emitted in
        :meth:`_check_builtin_redefinition`, and the checker's scoped lookup
        skips a rejected helper by id, so the built-in stays canonical for
        the parent's own calls too.
        """
        from vera.registration import register_fn
        register_fn(
            self.env, decl,
            self._resolve_type, self._resolve_effect_row,
            visibility=visibility,
        )
