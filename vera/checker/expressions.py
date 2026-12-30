"""Expression type synthesis and related checking for the Vera type checker.

This mixin provides the core expression type synthesis dispatch
(_synth_expr), slot references, binary/unary operators, indexing,
blocks/statements, anonymous functions, array literals, assert/assume,
quantifiers, and old/new contract expressions.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any, ClassVar

from vera import ast, fold, naming
from vera.formatter import (
    format_effect_ref_structural,
    format_expr_canonical,
    format_type_canonical,
)
from vera.abilities import ability_types_text, satisfies
from vera.checker.sql import resolve_array_len, resolve_literal_string
from vera.lowering import (
    Cell,
    cells_may_coincide,
    instantiation_text,
    PREDICATE_ARITY,
    PREDICATE_PARAMETER,
    PREDICATE_RESULT,
    quantifier_bound_lowerable,
    quantifier_predicate_refusals,
)
from vera.obligations.cache import walk_nodes_within
from vera.types import (
    is_unknown_like,
    AdtType,
    base_type,
    BOOL,
    BYTE,
    ConcreteEffectRow,
    contains_fresh_typevar,
    contains_literal_hole,
    contains_typevar,
    contains_unknown,
    default_literal_holes,
    EffectInstance,
    erases_to_unit,
    FLOAT64,
    FunctionType,
    INT,
    held_effects,
    is_effect_subtype,
    is_literal_hole,
    is_subtype,
    NAT,
    literal_context,
    literal_takes_context,
    numeric_join,
    NUMERIC_TYPES,
    pretty_effect,
    pretty_inferred_type,
    pretty_type,
    PrimitiveType,
    PureEffectRow,
    RefinedType,
    STRING,
    substitute,
    TO_STRING_BUILTINS,
    Type,
    types_equal,
    TypeVar,
    UNIT,
    UnknownType,
    written_effect,
    written_effect_instance,
    yields_no_value,
)

if TYPE_CHECKING:
    from vera.checker.core import HoleSite
    from vera.errors import Diagnostic

# Machine bounds for the integer types (#812): `@Int` is i64 and `@Nat` its
# non-negative half (spec §2.2).  An integer literal must fit — otherwise
# codegen's fixed-width `i64.const` either hard-fails or silently reinterprets
# the bit pattern (a literal above i64.MAX runs as a negative) while the
# verifier reasons over the unbounded mathematical value.  A literal's
# magnitude reaches 2^63 only under a negation, as `Int`'s minimum.
_I64_MAX = 2**63 - 1
_I64_MIN = -(2**63)


# Shared E174/E175 fix text — one copy so the two diagnostics cannot
# drift apart (PR #1180 review).
_STATE_FORM_PLACEMENT_FIX = (
    "Move the predicate into an ensures() clause. A precondition cannot "
    "constrain effect state at all: contract predicates must be pure "
    "(Section 7.9.1), and old()/new() are the only contract forms that "
    "name state."
)


@dataclass(frozen=True, eq=False)
class _Around:
    """What a node of an ``ensures`` clause is written inside: a type, an
    anonymous function, or a handler's clauses or handled body, and what is
    around that in turn (*outer*)."""

    holder: ast.TypeExpr | ast.AnonFn | ast.HandleExpr
    outer: _Around | None
    #: Whether *holder* is a handler and the node is in one of its clauses.
    in_clause: bool
    #: Whether the holder, or anything around it, is a type.
    in_type: bool
    #: The innermost handler whose handled body the node is in.
    handled_by: ast.HandleExpr | None


def _within(node: ast.Node, field: str, around: _Around | None,
            ) -> _Around | None:
    """What the parts of *node* in *field* are inside, *node* itself being
    inside *around*.  A handler's initial value, which is evaluated before
    the handler's cell is, is inside no more than the handler is."""
    if isinstance(node, ast.HandleExpr) and field not in ("clauses", "body"):
        return around
    if not isinstance(node, (ast.TypeExpr, ast.AnonFn, ast.HandleExpr)):
        return around
    return _Around(
        node, around, in_clause=field == "clauses",
        in_type=isinstance(node, ast.TypeExpr) or (
            around is not None and around.in_type),
        handled_by=(
            node if isinstance(node, ast.HandleExpr) and field == "body"
            else around.handled_by if around is not None else None))


@dataclass(frozen=True)
class _StateFormPlace:
    """A place in an ``ensures`` clause where ``old()`` and ``new()`` cannot
    read the function's cell (E191): the words for it, what is wrong there
    and why, and what the value is bound outside of (``None`` for a type,
    whose predicate reads no binding)."""

    where: str
    fault: str
    why: str
    outside: str | None


_CANNOT_NAME = ", where it cannot name the function's own cell"
_MAY_HIDE = ", whose cell may hide the function's own cell"

_IN_A_TYPE = _StateFormPlace(
    "in a type", _CANNOT_NAME,
    "A refinement predicate says which values a type holds, and the value it "
    "refines is all it reads, so it reads no cell.", None)
_IN_A_CLOSURE = _StateFormPlace(
    "in the body of an anonymous function", _CANNOT_NAME,
    "The body of an anonymous function runs under the row it declares, "
    "wherever it is applied, and not in the clause, so it reads no cell of "
    "the function's.", "anonymous function")


class _StateForms:
    """Every ``old()`` and ``new()`` under one root, and the place of each,
    from one walk of the root (#2113).

    :func:`~vera.obligations.cache.walk_nodes_within` reads every field of
    every node, a type's predicate included, so no form is missed for the
    expression, or the type, it is written in.  It carries what is around
    each node, and the handlers are noted as it meets them, so no form's
    place is found by another walk: a clause of 800 forms is read once.
    """

    def __init__(self, root: ast.Node,
                 cell_of: Callable[[ast.EffectRefNode], Cell | None]) -> None:
        self._cell_of = cell_of
        self.forms: list[
            tuple[ast.OldExpr | ast.NewExpr, _Around | None]] = []
        #: The handlers met in each handler's handled body, bar those in the
        #: handled body of one of them.
        self._nested: dict[int, list[ast.HandleExpr]] = {}
        self._places: dict[
            tuple[_Around, Cell | None], _StateFormPlace | None] = {}
        self._hiders: dict[tuple[int, Cell], tuple[ast.HandleExpr, Cell]
                           | None] = {}
        start: _Around | None = None
        for node, around in walk_nodes_within(root, start, _within):
            if isinstance(node, (ast.OldExpr, ast.NewExpr)):
                self.forms.append((node, around))
            elif (isinstance(node, ast.HandleExpr) and around is not None
                    and around.handled_by is not None):
                self._nested.setdefault(
                    id(around.handled_by), []).append(node)

    def place(self, around: _Around | None, cell: Cell | None,
              ) -> _StateFormPlace | None:
        """Where a form that names *cell* and is inside *around* is, if the
        clause cannot read the function's cell there: a type, a closure's
        body, or where a handler's cell of the same family is the innermost.
        The outermost such place, which the value is bound outside of; a
        type first, whose predicate reads no binding at all.

        A handler's cell is the innermost in its handled body, and in its
        own clauses, which run where the body performs their operations.
        For that reason too it is the innermost in a clause of a `State`
        handler whose body holds the other handler: an operation performed
        under the inner cell runs the outer clause there.  An `Exn` clause
        runs after the `throw` has left every handler in the body, so it
        reads the function's cell."""
        if around is None:
            return None
        if around.in_type:
            return _IN_A_TYPE
        key = (around, cell)
        if key not in self._places:
            self._places[key] = (
                self.place(around.outer, cell) or self._here(around, cell))
        return self._places[key]

    def _here(self, around: _Around, cell: Cell | None,
              ) -> _StateFormPlace | None:
        """:meth:`place`, for what *around* itself holds."""
        node = around.holder
        if isinstance(node, ast.AnonFn):
            return _IN_A_CLOSURE
        if not isinstance(node, ast.HandleExpr) or cell is None:
            return None
        own = self._cell_of(node.effect)
        if own is None:
            return None
        handled = _handle_text(node)
        if cells_may_coincide(cell, own):
            return _hidden_by(
                cell, own, f"inside {handled}", handled,
                "The handler has a cell of its own, which hides the "
                "function's until the handler ends.",
                " the handler's cell is of that family and hides the "
                "function's until the handler ends.")
        hider = self._hider(node, cell) if around.in_clause else None
        if hider is None:
            return None
        inner, other = hider
        nested = _handle_text(inner)
        runs = "A handler's clause runs where its operation is performed"
        return _hidden_by(
            cell, other, f"in a clause of {handled}, which encloses {nested}",
            handled,
            f"{runs}, and under {nested} the cell of that handler hides the "
            f"function's.",
            f", under {nested}, the cell of that handler hides the "
            f"function's.",
            f"{runs}.  ")

    def _hider(self, node: ast.HandleExpr, cell: Cell,
               ) -> tuple[ast.HandleExpr, Cell] | None:
        """A handler in the handled body of *node* whose cell may be *cell*'s
        family, with its cell."""
        key = (id(node), cell)
        if key not in self._hiders:
            self._hiders[key] = None
            for inner in self._nested.get(id(node), ()):
                own = self._cell_of(inner.effect)
                found = ((inner, own) if own is not None
                         and cells_may_coincide(cell, own)
                         else self._hider(inner, cell))
                if found is not None:
                    self._hiders[key] = found
                    break
        return self._hiders[key]


def _handle_text(node: ast.HandleExpr) -> str:
    return f"handle[{format_effect_ref_structural(node.effect)}]"


def _hidden_by(cell: Cell, own: Cell, where: str, outside: str,
               hides: str, at_one: str, runs: str = "") -> _StateFormPlace:
    """The place *where* a handler's cell *own* hides *cell*, the function's.
    Two families that differ are one only at some instantiation of a type
    parameter (`cells_may_coincide`), and are said to be so."""
    if cell.family == own.family:
        return _StateFormPlace(where, _CANNOT_NAME, hides, outside)
    return _StateFormPlace(
        where, _MAY_HIDE,
        f"{runs}A generic function is checked once for every instantiation, "
        f"and at {instantiation_text(cell.type, own.type)}{at_one}", outside)


# Widest `Available bindings:` table any diagnostic renders (#558).  The
# scope it reports is unbounded — one row per binding — and the LSP
# concatenates the fix into the hover message, so a wide function turns
# one diagnostic into a wall of rows.  12 sits above the measured corpus:
# across the 2,080 slot-reference positions in `tests/**/*.vera` and
# `examples/` the table is 7 rows at p95 and 11 at p99, so every site
# through the 99th percentile still renders complete and only the tail
# (12 of 2,080) elides.  The cap is a RENDERING rule — see
# `_render_scope_table` — not a change to `_collect_scope_bindings()`,
# whose other consumer is the LSP typed-hole completion, where a dropped
# row is a missing completion item.
_SCOPE_TABLE_MAX_ROWS = 12


def _render_scope_table(bindings: Sequence[tuple[str, str]]) -> str:
    """Render in-scope bindings as ``@T.n: Type; …``, capped.

    One rule for every table: the first `_SCOPE_TABLE_MAX_ROWS` rows in
    scope order, then ``; … and K more`` naming how many rows are not
    shown.  Rows are dropped off the END, so a rendered ``@T.n`` means
    the same thing capped or not — the reader can use any row printed.

    Shared by the E130 unresolved-slot fix and the W001 hole hint so the
    two cannot disagree about the scope they both describe.
    """
    shown = bindings[:_SCOPE_TABLE_MAX_ROWS]
    table = "; ".join(f"{ref}: {ty}" for ref, ty in shown)
    hidden = len(bindings) - len(shown)
    if hidden:
        table += f"; … and {hidden} more"
    return table


@dataclass(frozen=True)
class Held:
    """An expression's first synthesis, before the type its position's
    context names is known (`ExpressionsMixin._synth_held`, #1812): its
    type, the refusals of an index it could not type, held, and whether it
    reported no error of its own.  *notes* are the warnings it reported,
    with the keys that collapse a duplicate of each, and *holes* the typed
    holes it recorded: a synthesis against the context replaces them."""

    ty: Type | None
    refusals: tuple[ast.IndexExpr, ...]
    clean: bool
    notes: tuple[Diagnostic, ...] = ()
    keys: tuple[tuple[str, ...], ...] = ()
    holes: tuple[HoleSite, ...] = ()


def _type_variable_names(ty: Type) -> set[str]:
    """The names of the type variables *ty* holds, at any depth."""
    base = base_type(ty)
    if isinstance(base, TypeVar):
        return {base.name}
    if isinstance(base, AdtType):
        return {v for a in base.type_args for v in _type_variable_names(a)}
    if isinstance(base, FunctionType):
        return {v for part in (*base.params, base.return_type)
                for v in _type_variable_names(part)}
    return set()


#: The name an array literal's element gives the position a literal of it
#: decides, open for the elements whose type is declared there to fill
#: (`ExpressionsMixin._element_join`).
_LITERAL_MASK = "lit?"


def _literal_beside_declared(softs: Sequence[Type]) -> bool:
    """Whether, at some position of the element types *softs* (each with
    the positions its literals decide a hole, `_literal_soft_type`), one
    element's literal decides the type and another's is declared: an
    integer type or a refinement of one.  An element that does not
    complete (`Never`), or of a type the check does not know, takes no
    part, as it takes none in the join (`_join_step`)."""
    softs = [s for s in softs
             if not isinstance(s, UnknownType) and not yields_no_value(s)]
    holes = [is_literal_hole(s) for s in softs]
    if any(holes):
        return any(not hole and base_type(s) in (INT, NAT, BYTE)
                   for hole, s in zip(holes, softs))
    first = softs[0] if softs else None
    if (isinstance(first, AdtType)
            and all(isinstance(s, AdtType) and s.name == first.name
                    and len(s.type_args) == len(first.type_args)
                    for s in softs)):
        return any(_literal_beside_declared([
            s.type_args[k] for s in softs if isinstance(s, AdtType)])
            for k in range(len(first.type_args)))
    return False


def _holds_unknown(ty: Type) -> bool:
    """Whether a part of *ty* is the `Unknown` an unresolvable type leaves."""
    if isinstance(ty, UnknownType):
        return True
    if isinstance(ty, AdtType):
        return any(_holds_unknown(a) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(_holds_unknown(p) for p in ty.params)
                or _holds_unknown(ty.return_type))
    if isinstance(ty, RefinedType):
        return _holds_unknown(ty.base)
    return False


class ExpressionsMixin:
    """Mixin providing expression type synthesis and related methods."""

    def _binding_type_fix(self, what: str, want: Type, got: Type,
                          change: str) -> str:
        """E170 / E171's fix: give *what* the declared type *want*, or
        declare the type it has, *got*; each written as the program writes
        it (#1778), and named in prose where it cannot be written."""
        want_text = self._writes_as(want)
        got_text = self._writes_as(got)
        first = (f"Give {what} type `{want_text}`" if want_text
                 else f"Give {what} the declared type")
        second = (f"{change} `@{got_text}`, the type {what} has"
                  if got_text else f"{change} the type {what} has")
        return f"{first}, or {second}."

    @staticmethod
    def _bound_fix(domain: ast.Expr, base: Type | None) -> str:
        """E128's fix: an array domain's own length as the bound, computed
        from the site (#1763), or the instruction with no example."""
        if isinstance(base, AdtType) and base.name == "Array":
            length = format_expr_canonical(
                ast.FnCall("array_length", (domain,)))
            return (f"Pass an integer bound, the array's length: "
                    f"`{length}`, and index the array inside the predicate.")
        return ("Pass an integer bound, such as an array's length, and "
                "index the collection inside the predicate.")

    def _element_type_fix(self, i: int, element_type: Type, ty: Type) -> str:
        """E162's fix: element *i* at the literal's element type, or every
        element at *ty*; each type written as the program writes it, and a
        type with an open position (``fn(? -> ?)``) named in prose (#1763,
        #1778)."""
        want = self._writes_as(element_type)
        got = self._writes_as(ty)
        first = (f"Give element {i} the type `{want}`" if want
                 else f"Give element {i} the literal's element type")
        second = (f"give every element the type `{got}`" if got
                  else f"give every element element {i}'s type")
        return (f"{first}, or {second} if that is what the array holds.  "
                "To keep values of different types in one array, wrap each "
                "in a constructor of one data type and make the array of "
                "that type.")

    # -----------------------------------------------------------------
    # Expression type synthesis
    # -----------------------------------------------------------------

    def _synth_expr(self, expr: ast.Expr, *,
                    expected: Type | None = None) -> Type | None:
        """Synthesise an expression's type, recording it when artifact
        collection is on (#222 Phase D).

        Thin wrapper around :meth:`_synth_expr_impl` (the dispatcher):
        every synthesis — including recursive sub-expression calls —
        flows through here, so the ``expr_types`` side-table covers the
        whole tree.  With collection off (``self.expr_types is None``,
        the default), this adds a single attribute test per expression.
        """
        if (expected is None and self._pattern_arg_targets
                and isinstance(expr, (ast.ConstructorCall, ast.ArrayLit))):
            # #1503: a pattern that binds this construction at a composite
            # type is its context (`_register_pattern_reads`).
            pattern_key = ast.span_key(expr)
            if pattern_key is not None:
                expected = self._pattern_arg_targets.get(pattern_key)
        result = self._synth_expr_impl(expr, expected=expected)
        # #1679: the same two types by the node's identity, which every
        # check records: the typed program reads them, a span table being
        # unable to tell a clone's node from its template's.
        if self.node_semantic_types is not None and expr.node_id is not None:
            if result is not None:
                self.node_semantic_types[expr.node_id] = result
            if expected is not None and self.node_target_types is not None:
                self.node_target_types[expr.node_id] = expected
        if self.expr_types is not None and expr.span is not None:
            key = ast.span_key(expr)
            if result is not None:
                self.expr_types[key] = pretty_type(result)
                # #747: parallel table of *semantic* result types, so the
                # verifier can resolve the type of a scrutinee / RHS /
                # constructor-call at a deferred narrowing site.
                if self.expr_semantic_types is not None:
                    self.expr_semantic_types[key] = result
            # #747: the ``expected`` (instantiated target) type the
            # expression was checked against — e.g. a generic formal or
            # field fixed to @Nat at this call/construction site.
            if self.expr_target_types is not None and expected is not None:
                self.expr_target_types[key] = expected
        return result

    def _synth_expr_impl(self, expr: ast.Expr, *,
                         expected: Type | None = None) -> Type | None:
        """Synthesise the type of an expression.  Returns None on error.

        When *expected* is provided, it is threaded to constructors,
        if/match, and blocks so that nullary constructors of parameterised
        ADTs can resolve their TypeVars from context (bidirectional checking).

        Each class's synthesis is its arm in ``_SYNTH_ARMS``, a
        ``vera.fold.dispatch`` table, so every `Expr` class has one: the type
        checker is the first pass that sees user code, so every class can
        reach it.
        """
        arm = _SYNTH_ARMS.get(type(expr))
        if arm is not None:
            return arm(self, expr, expected)
        self._error(
            expr,
            f"Unknown expression type: {type(expr).__name__}",
            rationale=(
                "The type checker reached an expression form it does not "
                "recognise; only the expression forms defined by the language "
                "may appear here."
            ),
            fix=(
                "Rewrite the expression using a supported form (literal, slot "
                "reference, operator, call, if/match, block, or quantifier). If "
                "this is valid Vera, it signals a compiler bug — please report "
                "it."
            ),
            spec_ref='Chapter 4, Section 4.1 "Overview"',
            error_code="E176",
        )
        return None

    # -----------------------------------------------------------------
    # String interpolation
    # -----------------------------------------------------------------

    # Types that have a corresponding *_to_string builtin — the shared
    # table (#1347), not a copy of it; codegen's dispatch reads the same
    # object, so the two sides cannot drift about what is interpolable.
    _TO_STRING_TYPES: ClassVar[dict[str, str]] = TO_STRING_BUILTINS

    def _check_interpolated_string(
        self, expr: ast.InterpolatedString,
    ) -> Type:
        """Type-check an interpolated string expression."""
        for part in expr.parts:
            if isinstance(part, str):
                continue
            part_ty = self._synth_expr(part)
            if part_ty is None:
                continue  # error already emitted
            # String expressions are fine as-is
            if is_subtype(part_ty, STRING, self.env.fields_at):
                continue
            # Check for auto-convertible primitive types, on the type's
            # RESOLVED form (#1347).  `base_type` unwraps refinement
            # layers; an alias is already resolved by the time a type
            # reaches here.  A refinement renders exactly as the
            # primitive it refines — the predicate constrains which
            # values exist, not how one prints — so testing
            # `isinstance(part_ty, PrimitiveType)` rejected
            # `{ @Float64 | ... }` while accepting `type C = Float64`,
            # two spellings of the same runtime value.
            resolved = base_type(part_ty)
            type_name = (
                resolved.name
                if isinstance(resolved, PrimitiveType)
                else None
            )
            if type_name not in self._TO_STRING_TYPES:
                self._error(
                    part,
                    f"Type '{pretty_inferred_type(part_ty)}' cannot be "
                    f"automatically converted to String in string "
                    f"interpolation. Only String, Int, Nat, Bool, "
                    f"Byte, and Float64 are supported.",
                    rationale=(
                        "An interpolated expression must be String or a "
                        "primitive with a built-in string conversion; other "
                        "types have no automatic rendering."
                    ),
                    fix=(
                        "Convert the value to String before interpolating, e.g. "
                        "call a *_to_string builtin or wrap it in an explicit "
                        "conversion that yields String."
                    ),
                    spec_ref='Chapter 4, Section 4.13.1 "String Interpolation"',
                    error_code="E148",
                )
        return STRING

    # -----------------------------------------------------------------
    # Slot references
    # -----------------------------------------------------------------

    def _check_slot_ref(self, ref: ast.SlotRef) -> Type | None:
        """Type-check @T.n slot reference."""
        tname = self._slot_type_name(ref.type_name, ref.type_args)
        resolved = self.env.resolve_slot(tname, ref.index)
        if resolved is None:
            count = self.env.count_bindings(tname)
            # #973: a failed slot resolution whose type is the state of the
            # INNERMOST enclosing handler's HANDLED BODY — and for which no
            # real binding exists — is almost certainly an attempt to read
            # handler state directly, which is not a slot there.  Steer the
            # user to the typed operation.  The gate is deliberately narrow
            # (PR #975 review): with a real same-typed binding in scope the
            # likely fix is a lower index, and under nested different-typed
            # handlers get(()) reaches the innermost state, so only its type
            # may carry the hint.
            if (count == 0
                    and self._handler_body_state_tnames
                    and tname == self._handler_body_state_tnames[-1]):
                fix = (
                    f"Handler state is not a slot in the handled body — read "
                    f"it through the typed operation: get(()) returns the "
                    f"current {tname} state, and put(<{tname}>) updates it."
                )
            elif (count == 0
                    and self._where_helper_outer_tnames
                    and tname in self._where_helper_outer_tnames[-1]):
                # #969: inside a where-helper body, an unresolved slot whose
                # type the PARENT function binds is almost certainly an attempt
                # to read the outer parameter.  where-helpers are closed,
                # param-rooted scopes — steer the user to pass the value in.
                # The gate is narrow (PR review discipline mirroring #973):
                # empty outside helper bodies, and only the parent's own param
                # types carry the hint, so an unrelated unresolved slot keeps
                # the generic lower-index message.
                fix = (
                    f"where-helpers are closed, param-rooted scopes (spec §5): "
                    f"the outer function's @{tname} slot is not in scope here. "
                    f"Pass it as an explicit argument — add @{tname} to the "
                    f"helper's parameters and pass the value at the call site."
                )
            else:
                fix = (f"Ensure enough {tname} bindings are in scope, or use a "
                       f"lower index.")
            # #558: append the slot table AT THE ERROR POSITION — deep in a
            # match arm the stack has grown past the signature, which is all
            # `--explain-slots` shows.  Rendered through the same
            # `_render_scope_table` as the W001 hole hint, so the read-time
            # and write-time diagnostics agree on both the set and the cap.
            # The table is the WHOLE scope, zero-size bindings included:
            # the index range in the description counts them, so hiding
            # them makes one diagnostic report two different scopes (a
            # `@Unit.1` against `(@Unit, @Int)` would say "valid indices:
            # 0..0" above a table with no Unit row).  A zero-size read is
            # E182's job, and it says what to write instead.
            scope = self._collect_scope_bindings()
            if scope:
                fix += f" Available bindings: {_render_scope_table(scope)}."
            self._error(
                ref,
                f"Cannot resolve @{tname}.{ref.index}: "
                f"only {count} {tname} binding(s) in scope "
                f"(valid indices: 0..{count - 1})."
                if count > 0
                else f"Cannot resolve @{tname}.{ref.index}: "
                     f"no {tname} bindings in scope.",
                rationale=f"Slot reference @{tname}.{ref.index} requires at "
                          f"least {ref.index + 1} binding(s) of type {tname}.",
                fix=fix,
                spec_ref='Chapter 3, Section 3.4 "Reference Resolution"',
                error_code="E130",
            )
            return UnknownType()
        # #1005: a zero-size slot READ resolves (the binding exists) but the
        # type compiles to no WASM local, so the read would lower to a
        # `local.get` on a local that does not exist — the dangling-slot
        # invariant behind E699.  DECLARING the binding stays legal (it
        # erases cleanly from the ABI — the same declare-vs-read line the
        # E206 generic-at-Unit guard draws via `forall_vars_read`); only
        # the read is rejected, uniformly for fn params, handler-clause op
        # params, and any other binding form.
        if erases_to_unit(resolved):
            self._error(
                ref,
                f"Cannot read @{tname}.{ref.index}: type "
                f"'{pretty_type(resolved)}' is zero-size and carries no "
                f"runtime value.",
                rationale="A zero-size type (`Unit`, or a `Future` wrapping "
                          "one) compiles to no WASM local, so a slot "
                          "reference to it resolves to no runtime location.",
                fix="Write the unit literal `()` where a Unit value is "
                    "needed; a zero-size binding exists only as a "
                    "declaration and cannot be read.",
                spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                error_code="E182",
            )
            # Error recovery: unlike the unresolved-slot arm above, this slot
            # HAS a type — return it so downstream diagnostics stay
            # meaningful (an `UnknownType` here masked the E206 call-site
            # check for `idf(@Future<Unit>.0)` and cascaded E170/E121).
        return resolved

    def _check_result_ref(self, ref: ast.ResultRef) -> Type | None:
        """Type-check @T.result reference."""
        if not self.env.in_ensures:
            self._error(
                ref,
                f"@{ref.type_name}.result is only valid inside ensures() "
                f"clauses.",
                rationale="The @T.result reference refers to a function's "
                          "return value, which is only meaningful in "
                          "postcondition context.",
                fix="Move the @T.result reference inside an ensures() clause.",
                spec_ref='Chapter 3, Section 3.6 "The `@result` Reference"',
                error_code="E131",
            )
            return UnknownType()

        # #1489: a result reference's type ARGUMENTS name types, and resolve
        # like a slot reference's (`_check_slot_name_args`, which
        # `_slot_type_name` runs), so a name in one that nothing declares is
        # refused (E136) instead of being ignored.  The head is a slot-name
        # head, not a type to resolve: a function-typed result is
        # `@Fn.result`, and `Fn` names no declaration.
        key = self._slot_type_name(ref.type_name, ref.type_args)

        ret = self.env.current_return_type
        if ret is None:
            return UnknownType()
        # #1517: the reference names the result only if its name is the
        # return type's (§3.6), judged as a slot reference names its binding
        # (§3.4, §3.8): the reference's key against the key a binding of the
        # declared return type is bound under, one renderer for both.  So the
        # head stays opaque (`@Cnt.result` for a `@Cnt` return, never
        # `@Int.result`), type arguments resolve, a refinement is written as
        # its base and an inline function type as `Fn`.  The return type's
        # own diagnostics were reported when its signature was resolved, so
        # this renders it without the reporting pass, and a return type the
        # check refused where it is written is not judged again
        # (`_return_type_refused`).  `in_ensures` is set only while
        # `_check_fn` checks its own contracts, so the frame on top of the
        # scope stack is the function whose contract this is.
        fn = self._fn_scope_stack[-1]
        ret_key = naming.slot_name(fn.return_type, self._naming_env())
        if key == ret_key or self._return_type_refused(fn.return_type, ret):
            # #1870: a result of a zero-size type is read as a slot of that
            # type is (§2.2.2), so it is refused as one is (E182): there is
            # no value to read, and the read lowered to a local that does
            # not exist (E699).
            if erases_to_unit(ret):
                self._error(
                    ref,
                    f"Cannot read @{key}.result: type "
                    f"'{pretty_type(ret)}' is zero-size and carries no "
                    f"runtime value.",
                    rationale="A zero-size type (`Unit`, or a `Future` "
                              "wrapping one) compiles to no WASM value, so "
                              "a reference to a result of it resolves to "
                              "no runtime location.",
                    fix="Write the unit literal `()` where a Unit value is "
                        "needed; a zero-size result has one value, so a "
                        "postcondition about it says nothing and can be "
                        "written `ensures(true)`.",
                    spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                    error_code="E182",
                )
            return ret
        # The message spells each type as the program does (`_as_written`): a
        # key writes a refinement's predicate in canonical form and resolves
        # every alias in an argument, so it is a name to match and not one to
        # write.  The name the fix gives is the return type's own spelling,
        # which keys as the declaration does, so it is accepted.
        written = self._written_slot_name(fn.return_type, ret_key)
        if erases_to_unit(ret):
            # #1870: the result has no value to read (E182), so no reference
            # names it, and the fix offers none.
            self._error(
                ref,
                f"{self._as_written(ref, f'@{key}.result')} does not refer to "
                f"the result of '{fn.name}', which returns "
                f"{self._as_written(fn.return_type, pretty_type(ret))}: a "
                f"zero-size result has no value to read.",
                rationale=(
                    "@T.result refers to the function's return value, where "
                    "T is the return type.  A zero-size result (`Unit`, or a "
                    "`Future` wrapping one) compiles to no WASM value, so no "
                    "reference reads it, and a postcondition about it says "
                    "nothing: the result has one value."
                ),
                fix=(
                    "Remove the result reference; with nothing else to state, "
                    "write `ensures(true)`."
                ),
                spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                error_code="E163",
            )
            return UnknownType()
        self._error(
            ref,
            f"{self._as_written(ref, f'@{key}.result')} does not refer to "
            f"the result of '{fn.name}', which returns "
            f"{self._as_written(fn.return_type, pretty_type(ret))}: its "
            f"result is @{written}.result.",
            rationale=(
                "@T.result refers to the function's return value, where T is "
                "the return type, written as a slot reference to a binding of "
                "that type is written: an alias at the head stays the alias, "
                "a refinement written out at the head is written as its base "
                "type and a function type written out there as Fn, and type "
                "arguments resolve through aliases, a refinement among them "
                "staying a refinement.  A result reference of any other type "
                "refers to no value, so a contract written with one would be "
                "checked and verified against a value of a type the function "
                "does not return."
            ),
            fix=f"Write @{written}.result.",
            spec_ref='Chapter 3, Section 3.6 "The `@result` Reference"',
            error_code="E163",
        )
        return UnknownType()

    def _return_type_refused(self, te: ast.TypeExpr, ret: Type) -> bool:
        """Whether the check refused the declared return type *te*, which
        resolved to *ret*, where it is written: a part of it resolved to no
        type, or an error is placed inside it (#1517).

        Registration resolves a signature first and reports it then, and the
        diagnostic table keeps one copy of a report (`_seen_diag_keys`), so
        what tells is where the reports stand, not whether resolving the type
        again reports one.  A removed alias is reported at its first use
        only, so a return type that repeats one is reported nowhere; the part
        it leaves unresolved tells instead.  Only an error counts: a warning
        inside the type (a typed hole in its refinement, W001) refuses
        nothing, so the reference is still judged.  Either way the skip only
        ever drops an E163 from a program already refused, since every part
        that resolves to no type was reported as an error where its name was
        first written.
        """
        if _holds_unknown(ret):
            return True
        span = te.span
        if span is None:
            return False
        start = (span.line, span.column)
        end = (span.end_line, span.end_column)
        return any(
            d.severity == "error"
            and d.location.file == self.file
            and start <= (d.location.line, d.location.column) < end
            for d in self.errors)

    def _as_written(self, node: ast.Node, fallback: str) -> str:
        """*node* as ``vera fmt`` writes it, from the node (#1573, #1636):
        an expression by :func:`~vera.formatter.format_expr_canonical`, a
        type by :func:`~vera.formatter.format_type_canonical`, which keeps
        an alias's name where the program writes one; *fallback* for any
        other node."""
        if isinstance(node, ast.TypeExpr):
            return format_type_canonical(node)
        if isinstance(node, ast.Expr):
            return format_expr_canonical(node)
        return fallback

    def _written_slot_name(self, te: ast.TypeExpr, key: str) -> str:
        """The name a slot reference to a binding declared *te* is written
        with, as the source spells it, or the key *key* where no source text
        is held: a refinement written out is named by its base and a function
        type written out by `Fn` (§3.7), and every argument keeps its
        spelling, so the name keys as the declaration does."""
        while isinstance(te, ast.RefinementType):
            te = te.base_type
        if isinstance(te, ast.FnType):
            return "Fn"
        return self._as_written(te, key)

    # -----------------------------------------------------------------
    # Binary operators
    # -----------------------------------------------------------------

    def _check_binary(self, expr: ast.BinaryExpr) -> Type | None:
        """Type-check a binary operator expression.  (A pipe is not one: the
        transform writes `a |> f(b)` as the call `f(a, b)`.)"""
        left_ty = self._synth_expr(expr.left)
        right_ty = self._synth_expr(expr.right)
        if left_ty is None or right_ty is None:
            return None
        # #861: inside a refinement predicate over a `@Byte` BASE (§2.6),
        # an integer literal compared against a Byte-typed operand is typed
        # against Byte, not Int.  `@Byte.0 < 10` has a defined i32
        # runtime-guard lowering (#766's `_translate_byte_binop`), so —
        # unlike a general expression, where Byte-vs-Int is E142 (no
        # implicit numeric coercion, DESIGN §0.2.2) — the literal takes the
        # binder's Byte type here.  A literal is not a runtime value, so
        # this is literal-typing-from-context (the same rule that lets
        # `small(7)` pass a Byte parameter), not a coercion.  Keyed on the
        # INNERMOST active refinement base resolving to Byte (PR #876
        # review): a Byte-typed operand inside an `@Int`-based refinement
        # (`{ @Int | b(@Int.0) < 10 }` with `b : Int -> Byte`) stays E142.
        if (self.env.refinement_bases
                and base_type(self.env.refinement_bases[-1]) == BYTE):
            if (isinstance(expr.right, ast.IntLit)
                    and base_type(left_ty) == BYTE):
                right_ty = self._synth_expr(expr.right, expected=BYTE)
            elif (isinstance(expr.left, ast.IntLit)
                    and base_type(right_ty) == BYTE):
                left_ty = self._synth_expr(expr.left, expected=BYTE)
            if left_ty is None or right_ty is None:
                return None
        if is_unknown_like(left_ty) or is_unknown_like(right_ty):
            return UnknownType()

        op = expr.op

        # #981: a bare nullary constructor operand of `==`/`!=` (e.g. `None`)
        # is synthesized with no expected type, so `@Option<T>.result == None`
        # compares Option<T> with an unrelated Option<T$1> and is rejected
        # E142 — for both operand orders, and even at a concrete Option<Int>.
        # Give the constructor operand its sibling's known ADT type as expected
        # so the #971 fill in `_ctor_result_type` adopts the declared var.
        left_ty, right_ty = self._resynth_eq_ctor_operand(
            op, expr, left_ty, right_ty)

        # Arithmetic: +, -, *, /, %
        if op in (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL,
                  ast.BinOp.DIV, ast.BinOp.MOD):
            left_base = base_type(left_ty)
            right_base = base_type(right_ty)
            if left_base not in NUMERIC_TYPES or right_base not in NUMERIC_TYPES:
                self._error(
                    expr,
                    f"Operator '{op.value}' requires numeric operands, found "
                    f"{pretty_inferred_type(left_ty)} and "
                    f"{pretty_inferred_type(right_ty)}.",
                    rationale="Arithmetic operators work on Int, Nat, or "
                              "Float64.",
                    fix=(
                        f"Apply '{op.value}' to numeric operands (Int, Nat, or "
                        "Float64); convert any non-numeric operand to a numeric "
                        "type first."
                    ),
                    spec_ref='Chapter 4, Section 4.4 "Arithmetic Expressions"',
                    error_code="E140",
                )
                return UnknownType()
            # Mixed numeric arithmetic joins to the *formal* least-upper-bound:
            # Nat <op> Int (either order) => Int, since only Nat <: Int is a
            # formal subtyping rule (Nat = { @Int | @Int.0 >= 0 }; spec §2.2.1).
            # Do NOT use the bidirectional is_subtype here — its Int <: Nat clause
            # is a verifier-mediated narrowing relaxation, and treating it as a
            # widening typed `Int <op> Nat` as Nat (#755), dishonestly asserting
            # non-negativity with no verifier obligation (§0.2.2).
            joined = numeric_join(left_base, right_base)
            if joined is not None:
                # An integer remainder is Euclidean, never negative (§4.4,
                # #1978), so `a % b` on integer operands is a `Nat` whatever
                # their types: the type states what the value already is.
                # Division by zero keeps its own obligation and trap (E526),
                # so no path that yields the value skips the divisor check.
                if op == ast.BinOp.MOD and joined in (INT, NAT):
                    return NAT
                return joined
            self._error(
                expr,
                f"Operator '{op.value}' requires matching numeric types, "
                f"found {pretty_type(left_ty)} and {pretty_type(right_ty)}.",
                rationale="Both operands must be the same numeric type "
                          "(or Nat where Int is expected).",
                fix=(
                    "Make both operands the same numeric type. Vera has no "
                    "implicit numeric coercion — e.g. convert the Int operand "
                    "to Float64 (or vice versa) so both sides match."
                ),
                spec_ref='Chapter 4, Section 4.4 "Arithmetic Expressions"',
                error_code="E141",
            )
            return UnknownType()

        # Comparison: ==, !=, <, >, <=, >=
        if op in (ast.BinOp.EQ, ast.BinOp.NEQ):
            left_base = base_type(left_ty)
            right_base = base_type(right_ty)
            if not (is_subtype(left_base, right_base, self.env.fields_at)
                    or is_subtype(right_base, left_base, self.env.fields_at)):
                self._error(
                    expr,
                    f"Cannot compare {pretty_inferred_type(left_ty)} with "
                    f"{pretty_inferred_type(right_ty)}.",
                    rationale="Equality comparison requires compatible types.",
                    fix=(
                        "Compare values of the same type. One must be a subtype "
                        "of the other — convert one operand so both sides share "
                        "a type before applying '==' or '!='."
                    ),
                    spec_ref='Chapter 4, Section 4.5 "Comparison Expressions"',
                    error_code="E142",
                )
            else:
                # #928: `==` / `!=` is the surface spelling of the `Eq` ability
                # (§9.8.1), so the operand type must be Eq-DERIVABLE — not merely
                # compatible.  Without this gate a non-Eq `==` (two function
                # values, or a State<Rec>/composite whose field is a Map) would
                # compare two addresses.  Reject here, the earliest and loudest
                # gate, mirroring #921's E242 for Ord.
                self._check_eq_ability(expr, left_ty, right_ty)
            return BOOL

        if op in (ast.BinOp.LT, ast.BinOp.GT, ast.BinOp.LE, ast.BinOp.GE):
            left_base = base_type(left_ty)
            right_base = base_type(right_ty)
            # The orderable types are `Ord`'s (§4.5, §9.8.1); the operators
            # take no type parameter, which `compare` does.
            if any(isinstance(operand, TypeVar)
                   or not satisfies("Ord", operand, self.env)
                   for operand in (left_base, right_base)):
                self._error(
                    expr,
                    f"Operator '{op.value}' requires orderable operands, "
                    f"found {pretty_inferred_type(left_ty)} and "
                    f"{pretty_inferred_type(right_ty)}.",
                    rationale=(
                        "Ordering operators (<, >, <=, >=) are defined only on "
                        "orderable types — the numeric types and other types "
                        "with a total order."
                    ),
                    fix=(
                        f"Apply '{op.value}' to orderable operands (e.g. Int, "
                        "Nat, Float64); a non-orderable type must be reduced to "
                        "an orderable value before comparing."
                    ),
                    spec_ref='Chapter 4, Section 4.5 "Comparison Expressions"',
                    error_code="E143",
                )
            elif not (is_subtype(left_base, right_base, self.env.fields_at)
                      or is_subtype(right_base, left_base, self.env.fields_at)):
                # #797: both operands orderable but mutually incompatible (e.g.
                # `@Float64 < @Int`).  Vera has no implicit numeric coercion — the
                # arithmetic (E141) and equality (E142) arms already reject mixed
                # Float64/Int, so ordering must too.  Without this the pair
                # reached the SMT layer and raised an uncaught Z3 sort mismatch
                # once @Float64 became an FP sort (no Int<->FP coercion).
                self._error(
                    expr,
                    f"Cannot compare {pretty_type(left_ty)} with "
                    f"{pretty_type(right_ty)}.",
                    rationale="Ordering comparison requires compatible types.",
                    fix=(
                        "Order values of the same type. Vera has no implicit "
                        "numeric coercion — convert one operand (e.g. Int to "
                        "Float64) so both sides share a type before comparing."
                    ),
                    spec_ref='Chapter 4, Section 4.5 "Comparison Expressions"',
                    error_code="E142",
                )
            return BOOL

        # Logical: &&, ||, ==>
        if op in (ast.BinOp.AND, ast.BinOp.OR, ast.BinOp.IMPLIES):
            left_base = base_type(left_ty)
            right_base = base_type(right_ty)
            if not is_subtype(left_base, BOOL, self.env.fields_at):
                self._error(
                    expr,
                    f"Left operand of '{op.value}' must be Bool, found "
                    f"{pretty_inferred_type(left_ty)}.",
                    rationale=(
                        "Logical operators (&&, ||, ==>) combine Bool values; "
                        "their left operand must already be Bool."
                    ),
                    fix=(
                        "Make the left operand a Bool — e.g. compare it to a "
                        f"value to yield a Bool before applying '{op.value}'."
                    ),
                    spec_ref='Chapter 4, Section 4.6 "Logical Expressions"',
                    error_code="E144",
                )
            if not is_subtype(right_base, BOOL, self.env.fields_at):
                self._error(
                    expr,
                    f"Right operand of '{op.value}' must be Bool, found "
                    f"{pretty_inferred_type(right_ty)}.",
                    rationale=(
                        "Logical operators (&&, ||, ==>) combine Bool values; "
                        "their right operand must already be Bool."
                    ),
                    fix=(
                        "Make the right operand a Bool — e.g. compare it to a "
                        f"value to yield a Bool before applying '{op.value}'."
                    ),
                    spec_ref='Chapter 4, Section 4.6 "Logical Expressions"',
                    error_code="E145",
                )
            return BOOL

        return UnknownType()

    def _resynth_eq_ctor_operand(
        self, op: ast.BinOp, expr: ast.BinaryExpr,
        left_ty: Type, right_ty: Type,
    ) -> tuple[Type, Type]:
        """Re-synth a bare constructor operand of `==`/`!=` bidirectionally.

        #981: the operands of a comparison are each synthesized with no
        expected type, so a nullary constructor (`None`) mints a fresh ctor var
        that never unifies with its sibling's declared type — `Option<T>` vs
        `Option<T$1>` (a `forall<T>` postcondition) or even `Option<Int>` vs
        `Option<T$1>` (a concrete comparison), both rejected E142.  When an
        operand is a constructor expression whose type still carries an
        unresolved var and the other operand has a resolved ADT type, re-synth
        the constructor operand against that type so the #971 bidirectional fill
        can adopt the sibling's type arguments.  The sibling may itself be a
        constructor (`Some(5) == None`, #993) — what matters is that the
        adopted-FROM side carries no FRESH (`$`-marked) var.  A rigid forall
        var is fine: `Some(@T.0) == None` under `forall<T where Eq<T>>`
        adopts `Option<T>`, a fully-resolved type inside its own body (PR
        #1009 review).  Two unresolved ctor operands (`None == None`) still
        fall through to E142.  Restricting to `==`/`!=`
        (ADTs are neither numeric nor orderable) and to a still-unresolved ctor
        type keeps this from re-typing (and possibly re-diagnosing) any operand
        that was already well-typed, and the fill's
        `expected.name == ci.parent_type` guard rejects a genuinely cross-ADT
        comparison (`Result<..> == None`) exactly as before.
        """
        if op not in (ast.BinOp.EQ, ast.BinOp.NEQ):
            return left_ty, right_ty
        left_base = base_type(left_ty)
        right_base = base_type(right_ty)
        if is_subtype(left_base, right_base, self.env.fields_at) or is_subtype(
            right_base, left_base, self.env.fields_at
        ):
            return left_ty, right_ty  # already compatible — nothing to fix
        left_ctor = isinstance(
            expr.left, (ast.ConstructorCall, ast.NullaryConstructor))
        right_ctor = isinstance(
            expr.right, (ast.ConstructorCall, ast.NullaryConstructor))
        if (right_ctor
                and contains_typevar(right_ty)
                and isinstance(left_ty, AdtType)
                and not (left_ctor and contains_fresh_typevar(left_ty))):
            new_right = self._synth_expr(expr.right, expected=left_ty)
            if new_right is not None and not isinstance(
                    new_right, UnknownType):
                right_ty = new_right
        elif (left_ctor
                and contains_typevar(left_ty)
                and isinstance(right_ty, AdtType)
                and not (right_ctor and contains_fresh_typevar(right_ty))):
            new_left = self._synth_expr(expr.left, expected=right_ty)
            if new_left is not None and not isinstance(
                    new_left, UnknownType):
                left_ty = new_left
        return left_ty, right_ty

    def _check_eq_ability(
        self, node: ast.Node, left_ty: Type, right_ty: Type,
    ) -> None:
        """Reject `==` / `!=` / `eq` on a non-Eq-derivable operand type (#928).

        `Eq` is the ability behind equality (§9.8.1); it derives STRUCTURALLY
        (§9.8.2) for the Eq primitives, simple enums, and ADTs whose fields are
        (recursively) all Eq — but NOT for function types, `Array` / `Map` /
        `Set` / `Tuple`, or an ADT/State-composite carrying such a field.  A
        non-derivable operand is judged by the one rule the abilities have
        (:func:`vera.abilities.satisfies`); code generation decides nothing
        about it.

        A type variable (a `forall<T where Eq<T>>` body's operand) satisfies
        `Eq` here: the check holds every instance's type argument to it
        (E613, #1679), so rejecting here would break the legitimate
        constrained-generic form.  `UnknownType` does too (error recovery —
        no cascading E243).
        """
        # The compatibility check (E142) already ran, so the operands share a
        # type up to Nat <: Int, and up to a part one of them leaves open
        # (`None == Some(m)`), which the other names.  A right operand
        # that never yields a value (`Never`) reads as the left one does.
        operands = ((left_ty,) if yields_no_value(right_ty)
                    else (left_ty, right_ty))
        refused = next((ty for ty in operands
                        if not satisfies("Eq", ty, self.env)), None)
        if refused is None:
            return
        self._error(
            node,
            f"Type {pretty_type(refused)} does not satisfy the 'Eq' ability; "
            f"'==' / '!=' requires both operands to be Eq-derivable.",
            rationale=(
                "Equality ('==' / '!=', the surface spelling of the Eq "
                "ability) is defined only on Eq-derivable types — "
                f"{ability_types_text('Eq')}. A function type, "
                "an Array / Map / Set / Tuple, or a composite carrying such a "
                "field has no structural equality, so comparing it would fall "
                "to a raw pointer comparison — identity, not value equality."
            ),
            fix=(
                "Compare Eq-derivable values instead. Reduce the operand to an "
                "Eq-derivable value first (e.g. an Eq primitive or an ADT whose "
                "every field is itself Eq); functions and Array / Map / Set / "
                "Tuple values are not Eq-comparable."
            ),
            spec_ref='Chapter 9, Section 9.8.1 "Built-in Abilities"',
            error_code="E243",
        )

    # -----------------------------------------------------------------
    # Unary operators
    # -----------------------------------------------------------------

    def _check_unary(self, expr: ast.UnaryExpr) -> Type | None:
        """Type-check a unary operator expression."""
        negated = self._negated_literal
        if (expr.op == ast.UnaryOp.NEG
                and isinstance(expr.operand, ast.IntLit)):
            self._negated_literal = expr.operand
        try:
            operand_ty = self._synth_expr(expr.operand)
        finally:
            self._negated_literal = negated
        if operand_ty is None:
            return None
        if is_unknown_like(operand_ty):
            return UnknownType()

        operand_base = base_type(operand_ty)

        if expr.op == ast.UnaryOp.NOT:
            if not is_subtype(operand_base, BOOL, self.env.fields_at):
                self._error(
                    expr,
                    f"Operator '!' requires Bool operand, found "
                    f"{pretty_inferred_type(operand_ty)}.",
                    rationale=(
                        "Logical negation '!' is defined only on Bool; it has "
                        "no meaning for non-Bool operands."
                    ),
                    fix=(
                        "Apply '!' to a Bool — e.g. negate a comparison or a "
                        "predicate that already yields Bool."
                    ),
                    spec_ref='Chapter 4, Section 4.6 "Logical Expressions"',
                    error_code="E146",
                )
            return BOOL

        if expr.op == ast.UnaryOp.NEG:
            if operand_base not in NUMERIC_TYPES:
                self._error(
                    expr,
                    f"Operator '-' requires numeric operand, found "
                    f"{pretty_inferred_type(operand_ty)}.",
                    rationale=(
                        "Unary negation '-' is defined only on the numeric "
                        "types (Int, Nat, Float64)."
                    ),
                    fix=(
                        "Apply '-' to a numeric operand; convert a non-numeric "
                        "value to Int, Nat, or Float64 before negating it."
                    ),
                    spec_ref='Chapter 4, Section 4.4 "Arithmetic Expressions"',
                    error_code="E147",
                )
                return UnknownType()
            # #812: a negated integer literal `-m` is an `@Int` (i64), whose
            # magnitude may reach 2^63 (forming i64.MIN = -2^63) but no further.
            # The operand literal `m` is synthesized as a negation's operand
            # (`_negated_literal`), so the IntLit branch leaves its bound to
            # this check, which names the value the program wrote: a larger
            # magnitude would reinterpret to a wrong value at runtime (e.g.
            # `-9223372036854775809` runs to 9223372036854775807).
            if (isinstance(expr.operand, ast.IntLit)
                    and expr.operand.value > 2**63):
                self._error(
                    expr,
                    f"Integer literal -{expr.operand.value} is out of range "
                    f"for @Int (i64); the minimum is {_I64_MIN}.",
                    rationale=(
                        "A negated integer literal is a signed 64-bit `@Int`; "
                        "its magnitude must fit the i64 range, which is "
                        "asymmetric (the minimum -2^63 has magnitude 2^63, but "
                        "no negative value goes below it).  A larger magnitude "
                        "would reinterpret its bit pattern at runtime (#812)."
                    ),
                    fix=(
                        "Use a value within the signed 64-bit range "
                        f"({_I64_MIN} .. {_I64_MAX})."
                    ),
                    spec_ref='Chapter 4, Section 4.2 "Literals"',
                    error_code="E149",
                )
            # Negating Nat produces Int (may go negative)
            if types_equal(operand_base, NAT):
                return INT
            return operand_base

        return UnknownType()

    # -----------------------------------------------------------------
    # Index
    # -----------------------------------------------------------------

    def _check_index(self, expr: ast.IndexExpr, *,
                     expected: Type | None = None) -> Type | None:
        """Type-check array index: collection[index].

        An element expected at a type is read from an array of that type:
        where the collection's literals decided an element that *expected*
        makes a `Nat`, the collection is checked against it
        (:meth:`_check_in_literal_context`; PR #1583 review).  A literal
        takes only a type that holds its value (#1605), so in
        `let @Nat = array_reverse([0 - 3, 5])[0]` the negative element
        keeps the array at `Array<Int>`, and the binding narrows the one
        element it reads: the program verifies with a run-time check and
        returns 5."""
        coll_ty = self._synth_expr(expr.collection)
        # An element expected at a type is read from an array of that
        # type: a collection whose element type nothing fixed (an empty
        # literal, `[[]][0]`) or a call left open (`empty(())[0]`) is
        # synthesized again against it (#1684).
        coll_base = base_type(coll_ty) if coll_ty is not None else None
        if (expected is not None
                and isinstance(coll_base, AdtType)
                and coll_base.name == "Array" and coll_base.type_args
                and (contains_unknown(coll_base.type_args[0])
                     or contains_fresh_typevar(coll_base.type_args[0]))):
            again = self._synth_expr(
                expr.collection, expected=AdtType("Array", (expected,)))
            if again is not None:
                coll_ty = again
        if expected is not None and coll_ty is not None:
            # The array is held to nothing: the narrowing is the binding's,
            # of the element read, so the context is the element's type only
            # where the array's literals take it, never one an element it
            # does not read would be checked against (W203, #1605).
            coll_ty = self._check_in_literal_context(
                expr.collection, coll_ty, literal_context(
                    self._literal_soft_type(expr.collection, coll_ty),
                    coll_ty, AdtType("Array", (expected,))))
        idx_ty = self._synth_expr(expr.index)
        if coll_ty is None or idx_ty is None:
            return None
        if is_unknown_like(coll_ty):
            return UnknownType()

        coll_base = base_type(coll_ty)

        # Must be Array<T>
        if isinstance(coll_base, AdtType) and coll_base.name == "Array":
            elem_type = coll_base.type_args[0]
            if (isinstance(base_type(elem_type), UnknownType)
                    and not self._error_reported()
                    and not any(isinstance(n, ast.HoleExpr)
                                for n in fold.walk(expr.collection))):
                self._refuse_untyped_index(expr)

            # Index must be Int or Nat
            if idx_ty and not is_unknown_like(idx_ty):
                idx_base = base_type(idx_ty)
                if not is_subtype(idx_base, INT, self.env.fields_at):
                    self._error(
                        expr.index,
                        f"Array index must be Int or Nat, found "
                        f"{pretty_inferred_type(idx_ty)}.",
                        rationale=(
                            "Array elements are addressed by integer position, "
                            "so the index expression must be an Int or Nat."
                        ),
                        fix=(
                            "Use an Int or Nat index — convert the index "
                            "expression to an integer type before indexing."
                        ),
                        spec_ref='Chapter 4, Section 4.12.2 "Array Indexing"',
                        error_code="E160",
                    )
            return elem_type

        self._error(
            expr.collection,
            f"Cannot index {pretty_inferred_type(coll_ty)}: indexing requires "
            f"Array<T>.",
            rationale=(
                "The index operator [] is defined only on Array<T>; other "
                "types have no positional element access."
            ),
            fix=(
                "Index an Array<T> value. If the collection is not an array, "
                "obtain its elements another way (e.g. pattern-match an ADT or "
                "use a built-in accessor)."
            ),
            spec_ref='Chapter 4, Section 4.12.2 "Array Indexing"',
            error_code="E161",
        )
        return UnknownType()

    def _refuse_untyped_index(self, expr: ast.IndexExpr) -> None:
        """E164 (#1862): an index into an array whose element type nothing
        fixes has no type: no element, argument or expected type gives the
        array one (an empty literal with no type around it, spec §4.12.1).
        Code generation cannot choose the element's
        representation, so the program is refused here, with the type to
        write, and not dropped there.  The collection and the index are
        written in canonical form, which every node has, with or without
        the source text.

        Held while a synthesis whose context is not yet known is under way
        (`_synth_held`, #1812): the context may give the array its type."""
        if self._held_refusals:
            self._held_refusals[-1].append(expr)
            return
        coll = format_expr_canonical(expr.collection)
        idx = format_expr_canonical(expr.index)
        fix = (f"Give the array its element type: bind it at its type "
               f"first, `let @Array<Int> = {coll};`, and index the "
               f"binding, `@Array<Int>.0[{idx}]`; or index it where a "
               f"type is expected, as in `let @Int = {coll}[{idx}];`.  "
               f"Write the element type the program means in place of "
               f"`Int`.")
        self._error(
            expr,
            f"The element type of {coll} is not known, so the index "
            f"{coll}[{idx}] has no type.",
            rationale=(
                "An array's element type is fixed by its elements, by an "
                "argument, or by the type the array or its index is "
                "expected at.  Here nothing fixes it, so the indexed value "
                "has no type and no representation to compile to."),
            fix=fix,
            spec_ref='Chapter 4, Section 4.12.2 "Array Indexing"',
            error_code="E164",
        )

    # -----------------------------------------------------------------
    # The type a context names (#1812, spec §5.9 rule E)
    # -----------------------------------------------------------------

    def _synth_held(self, expr: ast.Expr) -> Held:
        """*expr* synthesized before the type its position's context names
        is known (a generic call's or an ability operation's argument, a
        tuple's component, an array literal's element, a `match`
        scrutinee), with the refusal of an index it could not type held
        for :meth:`_settle`, and the warnings and typed holes it recorded,
        which a synthesis against the context replaces."""
        before = self._errors_raised
        notes, keys = len(self.errors), len(self._diag_keys_added)
        holes = self.hole_sites if self.hole_sites is not None else []
        first_hole = len(holes)
        self._held_refusals.append([])
        try:
            ty = self._synth_expr(expr)
        finally:
            held = self._held_refusals.pop()
        return Held(ty, tuple(held), self._errors_raised == before,
                    tuple(self.errors[notes:]),
                    tuple(self._diag_keys_added[keys:]),
                    tuple(holes[first_hole:]))

    def _settle(self, expr: ast.Expr, held: Held, target: Type | None, *,
                foreign: frozenset[str] = frozenset()) -> Type | None:
        """Rule E (spec §5.9): *expr*, synthesized as *held*, is checked
        against *target*, the type its position's context names, where
        *target* closes a part its type leaves open (an unknown, a variable
        a call or a constructor left open, no type at all for an index over
        an empty literal).  Otherwise the type stands and a held refusal is
        made.  *foreign* names the variables of *target* that are not the
        enclosing function's (a callee's no argument fixed)."""
        if (target is not None and held.clean
                and self._closes(target, foreign)
                and (held.ty is None or contains_unknown(held.ty)
                     or self._leaves_open(held.ty))):
            # The first synthesis's warnings and typed holes are withdrawn:
            # this one reports them at the type the context names (a hole's
            # `expected Int`, not `expected unknown`).
            self._withdrawn(held)
            return self._synth_expr(expr, expected=target)
        self._release(held)
        return held.ty

    def _withdrawn(self, held: Held) -> Held:
        """*held*, a clean synthesis, with the warnings, typed holes and
        refusals it recorded withdrawn, for a synthesis against the type
        its context names to report in its place."""
        self.errors[:] = [d for d in self.errors
                          if not any(d is n for n in held.notes)]
        self._seen_diag_keys.difference_update(held.keys)
        if self.hole_sites is not None:
            self.hole_sites[:] = [h for h in self.hole_sites
                                  if not any(h is n for n in held.holes)]
        return Held(held.ty, (), held.clean, (), (), ())

    def _release(self, held: Held) -> None:
        """Make the refusals *held* holds: no context gave the index its
        array's type."""
        for index in held.refusals:
            self._refuse_untyped_index(index)

    def _closes(self, ty: Type, foreign: frozenset[str] = frozenset(),
                ) -> bool:
        """Whether *ty* is a type with no open part: no unknown, no
        literal's hole, and no type variable but the enclosing function's
        own (none of *foreign*)."""
        if contains_unknown(ty) or contains_literal_hole(ty):
            return False
        names = _type_variable_names(ty)
        return names <= set(self.env.type_params) and not names & foreign

    def _error_reported(self) -> bool:
        """Whether an error-severity diagnostic has been reported: the
        error behind a value the check typed `Unknown`, wherever it stands
        (a declaration's E158, an import's E155; #1671)."""
        return any(d.severity == "error" for d in self.errors)

    # -----------------------------------------------------------------
    # Blocks and statements
    # -----------------------------------------------------------------

    def _check_block(self, block: ast.Block, *,
                     expected: Type | None = None) -> Type | None:
        """Type-check a block expression."""
        self.env.push_scope()
        for stmt in block.statements:
            self._check_stmt(stmt)
        result = self._synth_expr(block.expr, expected=expected)
        self.env.pop_scope()
        return result

    def _check_stmt(self, stmt: ast.Stmt) -> None:
        """Type-check a statement."""
        if isinstance(stmt, ast.LetStmt):
            self._check_let(stmt)
        elif isinstance(stmt, ast.LetDestruct):
            self._check_let_destruct(stmt)
        elif isinstance(stmt, ast.ExprStmt):
            self._synth_expr(stmt.expr)

    def _check_let(self, stmt: ast.LetStmt) -> None:
        """Type-check a let binding."""
        # #861: the annotation may carry a refinement whose predicate must be
        # checked — pre-fix, a non-Bool predicate here was check-green and
        # then crashed `vera verify` (uncaught Z3Exception in the refined-
        # binding obligation).
        self._check_refinement_predicates(stmt.type_expr)
        declared_type = self._resolve_type(stmt.type_expr)
        val_type = self._synth_expr(stmt.value, expected=declared_type)

        if val_type and not isinstance(val_type, UnknownType):
            if not isinstance(declared_type, UnknownType):
                if (not is_subtype(val_type, declared_type, self.env.fields_at)
                        and not self._refuse_unfit_function_value(
                            stmt.value, val_type, declared_type,
                            "the `let` binding",
                            "declare the binding at")):
                    self._error(
                        stmt.value,
                        f"Let binding expects {pretty_type(declared_type)}, "
                        f"value has type {pretty_inferred_type(val_type)}.",
                        rationale=(
                            "A let binding's value must be a subtype of the "
                            "binding's declared type."
                        ),
                        fix=self._binding_type_fix(
                            "the value", declared_type, val_type,
                            "change the binding's declared type to"),
                        spec_ref='Chapter 4, Section 4.7 "Let Bindings"',
                        error_code="E170",
                    )

        # #1006: a let of a zero-size type has no WASM representation — the
        # binding could never be read (E182), so its only conceivable use is
        # sequencing, which the expression statement already provides.
        # Pre-fix `let @Unit = put(5);` was check-green and codegen skipped
        # the whole enclosing function (E602).  Uniform over any RHS
        # (effect op or plain call); the value expression above is still
        # checked, so its own diagnostics and effect tracking are kept.
        if erases_to_unit(declared_type):
            self._error(
                stmt.value,
                f"Cannot bind a let of type "
                f"'{pretty_type(declared_type)}': it is zero-size and "
                f"carries no runtime value.",
                rationale="A zero-size type (`Unit`, or a `Future` wrapping "
                          "one) compiles to no WASM local, so the binding "
                          "would have no runtime location and could never "
                          "be read.",
                fix="Evaluate the expression as a statement instead — "
                    "`put(5);` rather than `let @Unit = put(5);` — and "
                    "delete the binding.",
                spec_ref='Chapter 4, Section 4.7 "Let Bindings"',
                error_code="E183",
            )

        tname = self._type_expr_to_slot_name(stmt.type_expr)
        # #309: resolve the value's literal provenance in THIS scope, before
        # ``bind`` shifts slot indices, and record it on the binding.  A later
        # slot reference then reads a value resolved where it was written — the
        # De Bruijn-safe way to follow a ``let`` chain of literals into the SQL
        # provenance gate.  Returns None for any non-literal value.
        # #1160 resolves the array length the same way and for the same reason,
        # so the E208 arity check follows a let chain as the E207 gate does.
        lit = resolve_literal_string(stmt.value, self.env,
                                     self._slot_ref_key)
        alen = resolve_array_len(stmt.value, self.env, self._slot_ref_key)
        self.env.bind(tname, declared_type, "let", literal_str=lit,
                      array_len=alen)

    def _check_let_destruct(self, stmt: ast.LetDestruct) -> None:
        """Type-check a destructuring let."""
        tuple_shape = stmt.constructor == "Tuple"
        self._register_pattern_reads(
            stmt.value, list(stmt.type_bindings),
            lambda name: (name == "Tuple") == tuple_shape,
        )
        value_ty = self._synth_expr(stmt.value)
        # Read before the bindings are resolved, as a `match` reads it
        # before its arms: an error in a binding's type says nothing about
        # the value (#1671).
        after_error = self._error_reported()

        resolved_types: list[Type] = []
        for te in stmt.type_bindings:
            self._check_refinement_predicates(te)  # #861
            resolved_types.append(self._resolve_type(te))

        # #1545: the destructure is the one-arm constructor pattern it
        # names, held to the arm's rules and its bindings to a `let`'s,
        # against the type the value synthesized above, never the type the
        # bindings would give it (`_check_destructure`).
        self._check_destructure(
            stmt, value_ty, resolved_types, after_error=after_error)

        # #1541, PR #1583 review: a tuple destructure's bindings are the
        # type its source is expected at, as a `let`'s declared type is,
        # whatever the source's form: a generic call (a pipe is one), or one
        # reached through `if`, `match` and block tails or an index.  A
        # literal takes only a type that holds its value (#1605), so in
        # `let Tuple<@Nat, @Nat> = id(Tuple(1, 0 - 3))` the call is at
        # `Tuple<Nat, Int>` and the second binding narrows: the program
        # verifies with a run-time check, and the run stops where the
        # negative value binds, as `let @Nat = id(0 - 3)` does.
        if tuple_shape:
            self._check_in_literal_context(
                stmt.value, value_ty, AdtType("Tuple", tuple(resolved_types)))

        for te, resolved in zip(stmt.type_bindings, resolved_types):
            tname = self._type_expr_to_slot_name(te)
            self.env.bind(tname, resolved, "destruct")

    def _check_in_literal_context(self, expr: ast.Expr, ty: Type | None,
                                  context: Type) -> Type | None:
        """*expr*, synthesized as *ty* without an expected type, checked
        again against *context* where a generic call it reaches let its
        literals fix a position that *context* makes a `Nat` or a `Byte`
        holding their values (:meth:`_call_literal_takes_context`; #1541,
        PR #1583 review, #1605).

        `if`, `match`, a block, a tuple, an array literal and an index each
        thread the expected type to the call, which then places each literal
        at the type *context* gives it, where the verifier proves it.  A
        position whose literals' values *context*'s type does not hold (a
        negative one at a `Nat`) keeps its `Int`, and the narrowing is the
        binding's, of the value, in a generic function's body and outside
        one alike.  A literal the source builds directly is not re-checked:
        the destructure's or the binding's own narrowing reads it where it
        is.

        So is a call whose type holds a variable it left open (`T$n`,
        `none_ord(())`'s `Option<T>`): *context* is the type it is expected
        at, which fixes that variable (rule C, spec §5.9), as a constructor's
        argument takes its field's type (#1684, PR 1864 review), and an
        index whose collection leaves its element type open
        (`empty_ord(())[0]`), which rule I then reads at *context*.  An
        array literal's element and a `Tuple`'s component are checked
        against their context directly (`_check_component`, spec §4.12.1,
        §4.11.1).  Returns the type the check settled on."""
        if ty is None or isinstance(ty, UnknownType):
            return ty
        # The open call's re-check is blocked only by what cannot fix its
        # variable: an unknown in the context.  No site hands this check a
        # context holding a literal's hole or a variable a call left open
        # (each caller's context is a written or recorded type; none was
        # reached over the corpus, the generator's seeds and the checker's
        # instruments, #1862).  The enclosing function's own type parameter
        # is a type like any other (`let @Array<Option<T>> = [none_ord(())]`
        # inside a `forall<T>` fixes `none_ord`'s variable at that `T`).
        open_kinds = (ast.FnCall, ast.ModuleCall, ast.IndexExpr)
        left_open = (isinstance(expr, open_kinds)
                     and contains_fresh_typevar(ty)
                     and not contains_unknown(context))
        if not left_open and not self._call_literal_takes_context(
                expr, context):
            return ty
        return self._synth_expr(expr, expected=context)

    def _call_literal_takes_context(self, expr: ast.Expr, context: Type) -> bool:
        """Whether a generic call that *expr* evaluates to, or builds into
        the value, fixed a type argument from its literals where *context*
        holds a `Nat` or a `Byte` that holds their values
        (:func:`literal_takes_context` over the recorded soft result).  Read
        through a block's result, the branches of an `if` and the arms of a
        `match`, a tuple's fields, an array literal's elements, and the
        array an index reads."""
        while isinstance(context, RefinedType):
            context = context.base
        if isinstance(expr, ast.Block):
            return self._call_literal_takes_context(expr.expr, context)
        if isinstance(expr, ast.IfExpr):
            return any(
                self._call_literal_takes_context(branch, context)
                for branch in (expr.then_branch, expr.else_branch))
        if isinstance(expr, ast.MatchExpr):
            return any(self._call_literal_takes_context(arm.body, context)
                       for arm in expr.arms)
        if isinstance(expr, ast.IndexExpr):
            return self._call_literal_takes_context(
                expr.collection, AdtType("Array", (context,)))
        if (isinstance(expr, ast.ConstructorCall) and expr.name == "Tuple"
                and isinstance(context, AdtType) and context.name == "Tuple"
                and len(context.type_args) == len(expr.args)):
            return any(self._call_literal_takes_context(a, c)
                       for a, c in zip(expr.args, context.type_args))
        if (isinstance(expr, ast.ArrayLit) and isinstance(context, AdtType)
                and context.name == "Array" and len(context.type_args) == 1):
            return any(self._call_literal_takes_context(e, context.type_args[0])
                       for e in expr.elements)
        if isinstance(expr, (ast.FnCall, ast.ModuleCall)):
            soft = self._literal_soft_results.get(ast.span_key(expr))
            return soft is not None and literal_takes_context(soft, context)
        return False

    # -----------------------------------------------------------------
    # Anonymous functions
    # -----------------------------------------------------------------

    def _check_anon_fn(self, expr: ast.AnonFn) -> Type | None:
        """Type-check an anonymous function.

        Its body is checked under its own row (#1702), as a function's is
        under the row it declares: that row is the row in force, its order
        resolves a bare operation name, and the operations the body
        performs are held to that row.  A `pure` closure that performs an
        effect is refused at the closure (E122).  The effects any other
        closure performs, directly or through a closure written in it,
        count for the purity of the declaration it is written in, so a
        `pure` function cannot write a closure that performs one (E122 at
        the function); under a row that is not `pure`, the closure's row is
        held where the closure is applied (`apply_fn`, E125).  The type the
        closure is given, its parameters, result and row, is the one it
        declares."""
        # #861: closure signatures carry the same refinement positions as
        # top-level fn signatures.
        for param_te in expr.params:
            self._check_refinement_predicates(param_te)
        self._check_refinement_predicates(expr.return_type)
        self._check_effect_refinements(expr.effect)
        param_types = tuple(self._resolve_type(p) for p in expr.params)
        ret_type = self._resolve_type(expr.return_type)
        eff, eff_order = self._resolve_effect_row_ordered(expr.effect)

        saved_effect = self.env.current_effect_row
        saved_effect_order = self.env.current_effect_order
        saved_ops = self._effect_ops_used
        saved_row_owner = self._row_owner
        self.env.current_effect_row = eff
        self.env.current_effect_order = eff_order
        self._effect_ops_used: set[str] = set()
        self._row_owner = (
            "the anonymous function's effects clause and to the row of the "
            "function type it is given", eff)

        self.env.push_scope()
        for param_te, param_ty in zip(expr.params, param_types):
            tname = self._type_expr_to_slot_name(param_te)
            self.env.bind(tname, param_ty, "param")

        # `vera.lowering` rule 7: the handlers written inside this body are
        # the ones its State and Exn operations lower under.  A quantifier's
        # predicate is inlined into the function around it, not lifted, so
        # it is no closure the rule reads.
        lifted = id(expr) not in self._inlined_closures
        if lifted:
            self._closure_handler_marks.append(len(self._handled_effects))
        self._pure_predicates.append(None)
        body_type = self._synth_expr(expr.body, expected=ret_type)
        self._pure_predicates.pop()
        if lifted:
            self._closure_handler_marks.pop()
        self.env.pop_scope()

        performed = self._effect_ops_used
        self.env.current_effect_row = saved_effect
        self.env.current_effect_order = saved_effect_order
        self._effect_ops_used = saved_ops
        self._row_owner = saved_row_owner
        # The effects the closure performs, those of the closures written in
        # it included, count for the declaration it is written in, so they
        # reach the function at any depth.  A row variable can drop a
        # value's row on the way to an application (a sub with one is
        # permissive, #294), so this is what holds a `pure` function to its
        # closures.  An operation a judgement refused was never counted
        # (`_check_op_call`): its code at the call is its one.  Written in a
        # contract predicate, a closure that performs an effect is refused
        # at the closure, applied or not, as a `pure` function is held to
        # its closures (#1708): its application draws no second code.
        # Judged by the instances the closure's row declares for what it
        # performs, so a handler written inside the predicate handles them
        # only at their own instance.
        impure = None
        if isinstance(eff, ConcreteEffectRow):
            declared = [inst for inst in eff.effects if inst.name in performed]
            impure = self._impure_in_predicate(
                [*declared, *(name for name in performed
                              if all(inst.name != name for inst in declared))])
        if impure is not None:
            self._impure_literals.add(id(expr))
            self._refuse_impure_predicate(
                expr, "An anonymous function written",
                "the anonymous function", impure, closure=True)
        elif isinstance(eff, ConcreteEffectRow):
            self._effect_ops_used |= performed

        if body_type and not isinstance(body_type, UnknownType):
            if (not is_subtype(body_type, ret_type, self.env.fields_at)
                    and not self._refuse_unfit_function_value(
                        expr.body.expr, body_type, ret_type,
                        "the closure's declared return type",
                        "declare the closure's return type at")):
                self._error(
                    expr.body,
                    f"Anonymous function body has type "
                    f"{pretty_inferred_type(body_type)}, expected "
                    f"{pretty_type(ret_type)}.",
                    rationale=(
                        "An anonymous function's body must produce a value that "
                        "is a subtype of its declared return type."
                    ),
                    fix=self._binding_type_fix(
                        "the body", ret_type, body_type,
                        "change the closure's declared return type to"),
                    spec_ref='Chapter 5, Section 5.7 "Anonymous Functions (Closures)"',
                    error_code="E171",
                )

        if isinstance(eff, PureEffectRow) and performed:
            self._refuse_pure_closure_effects(expr, performed)

        return FunctionType(param_types, ret_type, eff)

    def _refuse_pure_closure_effects(
        self, expr: ast.AnonFn, performed: set[str],
    ) -> None:
        """E122 at a `pure` closure whose body performs effects (#1702),
        the purity check a `pure` function's body is held to, worded for
        the closure; each effect the fix names is written with its type
        parameters where it takes them (`State<T>`)."""
        entries = []
        for name in sorted(performed):
            info = self.env.lookup_effect(name)
            params = tuple(info.type_params or ()) if info else ()
            entries.append(EffectInstance(
                name, tuple(TypeVar(p) for p in params)))
        # Each effect's own type parameters stand for the arguments the
        # reader writes, so the row is written over them (#1778).
        wanted = written_effect(
            ConcreteEffectRow(frozenset(entries)),
            {a.name for e in entries for a in e.type_args
             if isinstance(a, TypeVar)}) or "effects(<...>)"
        self._error(
            expr,
            f"Pure anonymous function performs effect operations: "
            f"{', '.join(sorted(performed))}.",
            rationale=(
                "An anonymous function declared with effects(pure) cannot "
                "perform effects: its row is part of its type, and an effect "
                "it performs would be hidden from every function that "
                "applies it."
            ),
            fix=(
                f"Declare the effects in the anonymous function's effects "
                f"clause and in the row of the function type it is given: "
                f"{wanted}."
            ),
            spec_ref='Chapter 5, Section 5.7 "Anonymous Functions (Closures)"',
            error_code="E122",
        )

    # -----------------------------------------------------------------
    # Arrays
    # -----------------------------------------------------------------

    def _check_array_lit(self, expr: ast.ArrayLit, *,
                         expected: Type | None = None) -> Type | None:
        """Type-check an array literal (spec §4.12.1).

        Where the literal's context expects an array type whose element
        type closes (`_closes`), that is the element type, and each element
        is checked against it as a call's argument is checked against its
        parameter (`_check_component`, `_judge_element`).  Otherwise the
        element type is the join of the elements' types, the join a
        `match`'s arms take (`_join_step`, `_value_join`), in whatever
        order the elements come (#1949, #1948, part of #1952)."""
        if not expr.elements:
            # An empty literal takes its element type from its context
            # (spec §4.12.1, #1684); with none it is unknown.
            ctx = base_type(expected) if expected is not None else None
            if (isinstance(ctx, AdtType) and ctx.name == "Array"
                    and len(ctx.type_args) == 1
                    and not contains_unknown(ctx.type_args[0])
                    and not contains_fresh_typevar(ctx.type_args[0])
                    and not contains_literal_hole(ctx.type_args[0])):
                return AdtType("Array", (ctx.type_args[0],))
            return AdtType("Array", (UnknownType(),))
        self._clear_element_targets(expr)
        expected_base = base_type(expected) if expected is not None else None
        element_ctx = (
            expected_base.type_args[0]
            if (isinstance(expected_base, AdtType)
                and expected_base.name == "Array"
                and len(expected_base.type_args) == 1)
            else None)
        if element_ctx is not None and self._closes(element_ctx):
            return self._check_array_against(expr, element_ctx)
        return self._check_array_joined(expr, expected_base)

    def _check_array_against(self, expr: ast.ArrayLit,
                             element_type: Type) -> Type:
        """The literal *expr* whose context expects `Array<element_type>`:
        each element checked against *element_type* as a call's argument is
        checked against its parameter, and refused at the element where it
        is no *element_type* (spec §4.12.1).  The literal is an
        `Array<element_type>` whatever an element gives: a refused element
        is reported once, where it stands, and the context the literal
        meets is not refused again.

        A zero-size element type was refused where it was written (E135,
        `_resolve_type`), so it is not refused here again."""
        for i, elem in enumerate(expr.elements):
            ty = self._check_component(elem, element_type)
            if ty is None or isinstance(ty, UnknownType):
                continue
            self._judge_element(elem, i, ty, element_type,
                                "the type its context expects")
        return AdtType("Array", (element_type,))

    def _check_array_joined(self, expr: ast.ArrayLit,
                            expected_base: Type | None) -> Type:
        """The literal *expr* with no array type expected of it, or one
        whose element type does not close: its element type is the join of
        its elements' types (`_join_step`, the join a `match`'s arms take, then the facts
        every element states, `_value_join`), symmetric in the elements'
        order, and every element is held to it (spec §4.12.1).  `Unknown`
        where no element has a type, or where the elements have no join
        (E162, #1922).

        An element is synthesized with nothing expected of it, its refusal
        of an index it could not type held (`_synth_held`); with the
        element type found, an element that leaves a part open is checked
        again against it (`_settle`, #1812)."""
        helds = [self._synth_held(elem) for elem in expr.elements]
        typed = [(elem, held.ty) for elem, held in zip(expr.elements, helds)
                 if held.ty is not None
                 and not isinstance(held.ty, UnknownType)]
        if not typed:
            for held in helds:
                self._release(held)
            return AdtType("Array", (UnknownType(),))
        # A zero-size element is refused for the whole literal (E135, here
        # or at the annotation the literal meets), whichever element it is,
        # so the elements are not held to one another as well.
        zero = next((ty for _, ty in typed if erases_to_unit(ty)), None)
        if zero is not None:
            self._zero_size_element(expr, zero, expected_base)
            for held in helds:
                self._release(held)
            return AdtType("Array", (zero,))
        element_type, literal = self._element_join(expr, typed)
        if element_type is not None:
            refused = False
            settled: set[int] = set()
            for i, (elem, held) in enumerate(zip(expr.elements, helds)):
                if held.ty is None or isinstance(held.ty, UnknownType):
                    continue
                ty: Type | None = held.ty
                if i in literal and held.clean:
                    # An element a literal types takes the element type
                    # the others give, as a literal argument takes its
                    # parameter's (spec §4.2): checked against it, so a
                    # literal its values do not fit is refused where it
                    # stands (E149 at a `Byte`, E503 into a `Nat`).
                    self._withdrawn(held)
                    settled.add(i)
                    ty = self._synth_expr(elem, expected=element_type)
                elif (held.clean and self._closes(element_type)
                        and (contains_unknown(held.ty)
                             or self._leaves_open(held.ty))):
                    # An element that leaves a part open takes it from the
                    # element type before it is held to it (#1812).
                    settled.add(i)
                    ty = self._settle(elem, held, element_type)
                if ty is None or isinstance(ty, UnknownType):
                    continue
                refused |= self._judge_element(
                    elem, i, ty, element_type,
                    "the join of its elements")
            if not refused:
                for i, (elem, held) in enumerate(zip(expr.elements, helds)):
                    if i not in settled:
                        self._settle(elem, held, element_type)
                return AdtType("Array", (element_type,))
            helds = [Held(None, (), True) if i in settled else held
                     for i, held in enumerate(helds)]
        # The elements have no join (E162): the literal has no type,
        # `Unknown`, which no consumer judges, so the refusal stands alone
        # (#1922).  Not `Array<Unknown>`: that is a type a consumer still
        # judges (an interpolation refuses any array, E148), where the
        # literal is refused already.  An element whose type stands holds
        # refusals of its own (an index inside it it could not type), which
        # are made, as `_settle` makes them; one whose type is open would
        # take the literal's element type, which there is none of, so its
        # open index is the refusal's, not its own.
        for held in helds:
            if not (held.clean and (
                    held.ty is None or contains_unknown(held.ty)
                    or self._leaves_open(held.ty))):
                self._release(held)
        return UnknownType()

    def _element_join(
        self, expr: ast.ArrayLit,
        typed: Sequence[tuple[ast.Expr, Type]],
    ) -> tuple[Type | None, frozenset[int]]:
        """The element type of the literal *expr* with nothing closed
        expected of it, from its elements' types *typed* (spec §4.12.1):
        `None`, with each element that has no join with the others refused
        (E162), where the elements have none.  Also returns the positions
        of the elements a literal types that are to be checked against it.

        A position some element's literal decides (a hole of
        `_literal_soft_type`: `-1`, the `-1` of `Some(-1)` or of
        `Tuple(1, -1)`) where another element's type is declared (a slot,
        a call's result) takes the type the declared ones give, as a
        literal argument takes its parameter's type at a call (§4.2:
        `second(@Nat.0, -1)` is `second` at `Nat`, and the `-1` is
        refused, E503, in either order).  Such a literal is then checked
        against the element type, so a literal it does not fit is refused
        where it stands, whatever the order.  The join of the declared
        types is the symmetric join below, each literal's position left
        open in it; a position only literals decide is the literals' own
        join.  This is not the join an `if`'s branches take: an `if` over
        `@Nat.0` and `-1` is an `Int`."""
        softs = [self._literal_soft_type(elem, ty) or ty
                 for elem, ty in typed]
        if not _literal_beside_declared(softs):
            return self._join_element_types(expr, typed, report=True), \
                frozenset()
        masked = [(elem, self._mask_literal_holes(soft))
                  for (elem, _), soft in zip(typed, softs)]
        joined = self._join_element_types(expr, masked, report=False)
        if joined is None:
            return self._join_element_types(expr, typed, report=True), \
                frozenset()
        minted = {n for _, ty in masked for n in _type_variable_names(ty)
                  if n.startswith(_LITERAL_MASK)}
        rest = minted & _type_variable_names(joined)
        if rest:
            # A position only literals decide: their own join, read off
            # the join of the elements as they are.
            own = self._join_element_types(expr, typed, report=False)
            bound: dict[str, Type] = {}
            if own is not None:
                self._unify_for_inference(joined, own, bound)
            joined = substitute(joined, {
                n: default_literal_holes(bound[n]) if n in bound else INT
                for n in rest})
        literal = frozenset(
            n for n, elem in enumerate(expr.elements)
            for (e, _), soft in zip(typed, softs)
            if e is elem and contains_literal_hole(soft))
        return joined, literal

    def _mask_literal_holes(self, ty: Type) -> Type:
        """*ty* with each literal's hole an open position of its own, one
        the join fills from the elements whose type is declared there."""
        if is_literal_hole(ty):
            return self._fresh_typevar(_LITERAL_MASK)
        if isinstance(ty, AdtType):
            return ty.with_args(tuple(self._mask_literal_holes(a)
                                      for a in ty.type_args))
        return ty

    def _join_element_types(
        self, expr: ast.ArrayLit,
        typed: Sequence[tuple[ast.Expr, Type]], *, report: bool,
    ) -> Type | None:
        """The join of the element types *typed* of the literal *expr*, a
        `match`'s arms' join (spec §4.9, §4.12.1): `None` where the
        elements have none, each element that has no join with the others
        refused (E162) where *report*.

        The elements whose types close are joined first, in the order they
        are written, and those that leave a part open after them, each
        filled from the join of the closed ones: a closed type's join with
        another does not depend on which comes first, and an open one's
        does (an open element first would fix the join's shape before any
        closed element is met, refusing them against it), so the literal's
        element type is the same in every order (#1949)."""
        closed = [t for t in typed if self._closes(t[1])]
        ordered = closed + [t for t in typed if not self._closes(t[1])]
        joined = ordered[0][1]
        refused = False
        for k, (elem, ty) in enumerate(ordered[1:], 1):
            if k == len(closed) and closed:
                # The closed elements' join, its facts stated as the join
                # states them, is what an open element is filled from.
                joined = self._value_join(joined, closed, report=False)
            # An open element is filled from a join that closes, as an
            # open arm first in a `match` is from the arms after it.
            fill = k >= len(closed) and self._closes(joined)
            step = (self._join_step(ty, joined) if fill
                    else self._join_step(joined, ty))
            if step is not None:
                joined = step
                continue
            if not report:
                refused = True
                continue
            i = self._element_index(expr, elem)
            # An open element is met after every closed one, wherever it
            # is written.
            others = ("other elements" if closed and k >= len(closed)
                      else "elements before it")
            refused = True
            # A function value that fits the join only by a narrowing is
            # refused as at any other flow into the type (E190, #1885).
            if self._refuse_unfit_function_value(
                    elem, ty, joined,
                    f"the literal's element type, the join of the {others},",
                    "declare every element at", value_node=False):
                continue
            self._error(
                elem,
                f"Array literal element {i} has type "
                f"{pretty_inferred_type(ty)}, but the literal's element type "
                f"is {pretty_inferred_type(joined)}, the join of the "
                f"{others}.",
                rationale=self._ELEMENT_RATIONALE,
                fix=self._element_type_fix(i, joined, ty),
                spec_ref='Chapter 4, Section 4.12.1 "Array Literals"',
                error_code="E162",
            )
            refused = True
        if refused:
            return None
        pair = self._unjoined_pair(typed)
        if pair is not None:
            if report:
                (i, other_ty), (n, ty) = (
                    (self._element_index(expr, e), t) for e, t in pair)
                self._error(
                    pair[1][0],
                    f"Array literal element {n} has type "
                    f"{pretty_inferred_type(ty)}, which has no join with "
                    f"element {i}'s type {pretty_inferred_type(other_ty)}.",
                    rationale=self._ELEMENT_RATIONALE,
                    fix=(f"Give elements {i} and {n} one type, or declare "
                         "the array's type where the literal is bound "
                         "(`let @Array<T> = [...]`), its element type one "
                         "that every element's type is a subtype of, so "
                         "each element is checked against it."),
                    spec_ref='Chapter 4, Section 4.12.1 "Array Literals"',
                    error_code="E162",
                )
            return None
        return self._value_join(joined, typed, report=False)

    @staticmethod
    def _element_index(expr: ast.ArrayLit, elem: ast.Expr) -> int:
        """The position of *elem* among the elements of *expr*."""
        return next(n for n, e in enumerate(expr.elements) if e is elem)

    def _unjoined_pair(
        self, typed: Sequence[tuple[ast.Expr, Type]],
    ) -> tuple[tuple[ast.Expr, Type], tuple[ast.Expr, Type]] | None:
        """Two of the elements *typed* that have no join with each other,
        the earlier written first, or None where every two have one.

        The fold of the elements meets them one at a time, so where two
        have no join and a third is an upper bound of both (closures under
        `<IO>`, `<Random>` and `<IO, Random>`), it refuses the two met
        first and accepts the bound met first: an order the element type
        may not depend on (spec §4.12.1).  Two elements with no join are
        refused in every order, whatever the others are.  Each distinct
        type is asked once, at the first element written with it."""
        distinct: list[tuple[ast.Expr, Type]] = []
        for elem, ty in typed:
            if not any(types_equal(ty, seen) for _, seen in distinct):
                distinct.append((elem, ty))
        for j, (elem, ty) in enumerate(distinct):
            for other, other_ty in distinct[:j]:
                if (self._join_step(other_ty, ty) is None
                        and self._join_step(ty, other_ty) is None):
                    return (other, other_ty), (elem, ty)
        return None

    def _zero_size_element(self, expr: ast.ArrayLit, element_type: Type,
                           expected_base: Type | None) -> None:
        """Refuse *element_type*, the zero-size type of an element of the
        literal *expr* that nothing expects a closed array type of (E135,
        #945), unless the literal meets an annotation of a zero-size array,
        which `_resolve_type` refused already (PR #938 review)."""
        # A bare array literal `[()]` whose element erases to a zero-size
        # type has no valid WASM layout (the store acts on an empty stack →
        # invalid WASM on a check-green program).  Reject at check,
        # mirroring the `Array<T>` type-resolution gate (E135).  `expected`
        # may be a `RefinedType` (`{ @Array<Unit> | pred }`), stripped to
        # its base by the caller.
        expected_is_zero_size_array = (
            isinstance(expected_base, AdtType)
            and expected_base.name == "Array"
            and len(expected_base.type_args) == 1
            and erases_to_unit(expected_base.type_args[0])
        )
        if not expected_is_zero_size_array:
            self._error(
                expr,
                f"An array literal of a zero-size element type "
                f"'{pretty_type(element_type)}' is not supported.",
                rationale="A zero-size type (`Unit`, or a `Future` wrapping "
                "one) occupies 0 bytes and has no runtime value, so an array "
                "element of that type has no WASM representation to store — the "
                "literal would compile to invalid WASM.",
                fix="Use `Nat` for a count of zero-size items, or give the "
                "element type a runtime value (e.g. `[1, 2, 3]`).",
                spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                error_code="E135",
            )

    def _leaves_open(self, ty: Type) -> bool:
        """Whether *ty* holds a type variable that is not the enclosing
        function's own: one a call left open (`T$3`), or a built-in's a
        failed substitution lost (`T#b`), a position no value fixes."""
        ty = base_type(ty)
        if isinstance(ty, TypeVar):
            return ty.name not in self.env.type_params
        if isinstance(ty, AdtType):
            return any(self._leaves_open(a) for a in ty.type_args)
        if isinstance(ty, FunctionType):
            return (any(self._leaves_open(p) for p in ty.params)
                    or self._leaves_open(ty.return_type))
        return False

    _ELEMENT_RATIONALE = (
        "An array literal has one element type (Section 4.12.1): the "
        "element type of the array its context expects, or, where nothing "
        "expects one, the join of its elements' types whatever their "
        "order, and every element is stored and read back as a value of "
        "that type, so an element of another type would be stored at the "
        "wrong width or read back as a value it does not hold.")

    def _check_component(self, expr: ast.Expr,
                         target: Type | None) -> Type | None:
        """*expr*, a component of a construction whose context names
        *target* as its type (an array literal's element, a `Tuple`'s
        argument), checked against *target* as a call's argument is checked
        against its parameter (spec §4.12.1, §4.11.1): synthesized with
        *target* expected, so a literal takes *target* where it holds the
        literal's value (`Byte`, `Nat`, `Int`, §4.2), and a call, a
        constructor or an index that leaves a part open takes it from
        *target* (§5.9).  A *target* that does not close (`_closes`: an
        unknown, a literal's hole, a variable a call left open) is no type
        to check against: *expr* is synthesized on its own, its held
        refusals made (`_settle`).  Returns *expr*'s type; whether it is a
        *target* is the site's to judge."""
        if target is not None and self._closes(target):
            return self._synth_expr(expr, expected=target)
        return self._settle(expr, self._synth_held(expr), target)

    def _judge_element(self, elem: ast.Expr, i: int, ty: Type,
                       element_type: Type, source: str) -> bool:
        """Hold element *i* of an array literal, *elem* of type *ty*, to
        the literal's *element_type* (named in a message as *source*) by
        the judgement a call's argument is held to its parameter by: by
        subtyping at the enclosing function's own type variable, otherwise
        `_fits` (#1584, spec §4.12.1).  An element it admits whose own type
        is not the element type has the element type recorded as its
        target (:meth:`_record_element_target`).  A function value that
        fits only by a narrowing is E190 (#1885, #1819); any other element
        it refuses is E162, at the element.  Returns whether it reported
        an E162."""
        rigid = self._rigid_variable(element_type) is not None
        if (is_subtype(ty, element_type, self.env.fields_at) if rigid
                else self._fits(ty, element_type)):
            self._record_element_target(elem, ty, element_type)
            return False
        if self._refuse_unfit_function_value(
                elem, ty, element_type,
                f"the literal's element type, {source},",
                "declare every element at", value_node=False):
            return False
        self._error(
            elem,
            f"Array literal element {i} has type "
            f"{pretty_inferred_type(ty)}, but the literal's element type "
            f"is {pretty_inferred_type(element_type)}, {source}.",
            rationale=self._ELEMENT_RATIONALE,
            fix=self._element_type_fix(i, element_type, ty),
            spec_ref='Chapter 4, Section 4.12.1 "Array Literals"',
            error_code="E162",
        )
        return True

    def _record_element_target(self, elem: ast.Expr, ty: Type,
                               element_type: Type) -> None:
        """Record *element_type* as the target of the array literal element
        *elem*, whose own type is *ty*, where the two differ.

        An element joined with no expected type has nothing that records
        the type it is stored at, and one the element type admits by
        is_subtype rule 3b (`[@Option<Nat>.0, @Option<Int>.0]`) is a
        composite coercion the literal does not show: nothing reaches the
        element from the literal (PR #1818 review).  The record is the two
        tables `_synth_expr` writes for an *expected* type, filled where
        they have no entry for the element: an entry there is the element's
        own check against an expected element type (`_check_component`),
        and is kept, since this check of the literal first cleared its own
        earlier record (:meth:`_clear_element_targets`).  The judgement is
        unchanged: only the record moves."""
        if ty == element_type:
            return
        ids = self.node_target_types
        if (ids is not None and elem.node_id is not None
                and elem.node_id not in ids):
            ids[elem.node_id] = element_type
            self._element_target_ids.add(elem.node_id)
        spans = self.expr_target_types
        if spans is not None and elem.span is not None:
            key = ast.span_key(elem)
            if key not in spans:
                spans[key] = element_type
                self._element_target_spans.add(key)

    def _clear_element_targets(self, expr: ast.ArrayLit) -> None:
        """Remove the targets an earlier check of the literal *expr*
        recorded for its elements (:meth:`_record_element_target`).

        A literal is checked again against the context it meets
        (`_check_in_literal_context`), and that check can settle on another
        element type: a generic call among the elements takes the type the
        context gives it.  A record kept from the earlier check names the
        element type the literal is no longer given, and missed the walk of
        a component the last check made a `Nat` (PR #1818 review), so each
        check of a literal records against its own element type alone."""
        for elem in expr.elements:
            if elem.node_id in self._element_target_ids:
                self._element_target_ids.discard(elem.node_id)
                if self.node_target_types is not None:
                    self.node_target_types.pop(elem.node_id, None)
            key = ast.span_key(elem) if elem.span is not None else None
            if key in self._element_target_spans:
                self._element_target_spans.discard(key)
                if self.expr_target_types is not None:
                    self.expr_target_types.pop(key, None)

    # -----------------------------------------------------------------
    # Typed holes
    # -----------------------------------------------------------------

    def _collect_scope_bindings(self) -> list[tuple[str, str]]:
        """All bindings in scope, innermost first, as
        ``(slot_ref_string, pretty_type_string)`` pairs.

        Shared by the W001 hole diagnostic's fix hint, the E130
        unresolved-slot fix (#558) and the LSP typed-hole completion
        (#222 Phase D) — same data, three renderings.

        Returns the WHOLE scope.  The two message renderings cap what
        they print (`_render_scope_table`); completion consumes the list
        itself, where a dropped row is a missing completion item.
        """
        bindings: list[tuple[str, str]] = []
        index_by_type: dict[str, int] = {}
        for scope in reversed(self.env._scopes):
            for binding in reversed(scope):
                tname = binding.type_name
                idx = index_by_type.get(tname, 0)
                index_by_type[tname] = idx + 1
                bindings.append((f"@{tname}.{idx}",
                                  pretty_type(binding.resolved_type)))
        return bindings

    def _check_hole(self, expr: ast.HoleExpr, *,
                    expected: Type | None) -> Type:
        """Emit a hole warning with expected type and available bindings."""
        expected_str = pretty_type(expected) if expected else "unknown"

        bindings = self._collect_scope_bindings()

        if self.hole_sites is not None and expr.span is not None:
            from vera.checker.core import HoleSite
            self.hole_sites.append(HoleSite(
                line=expr.span.line,
                column=expr.span.column,
                end_line=expr.span.end_line,
                end_column=expr.span.end_column,
                expected=expected_str,
                bindings=list(bindings),
            ))

        # The fix names the type as the program writes it (#1778); the
        # description and the hole's record keep the message form.
        written = self._writes_as(expected) if expected else None
        wanted = (f"an expression of type {written}" if written
                  else "an expression of the type the context expects")
        if bindings:
            context = _render_scope_table(bindings)
            fix_hint = (
                f"Replace ? with {wanted}. "
                f"Available bindings: {context}."
            )
        else:
            fix_hint = f"Replace ? with {wanted}."

        self._error(
            expr,
            f"Typed hole: expected {expected_str}.",
            rationale=(
                "? is a placeholder for an incomplete expression. "
                "The compiler reports the expected type and available "
                "bindings so the hole can be filled in."
            ),
            fix=fix_hint,
            spec_ref='Chapter 4, Section 4.17 "Typed Holes"',
            severity="warning",
            error_code="W001",
        )
        return expected if expected is not None else UnknownType()

    # -----------------------------------------------------------------
    # Assert / Assume
    # -----------------------------------------------------------------

    def _predicate_owner(self) -> str | None:
        """The function an `assert` or `assume` is written in, as its E187
        names it: the innermost declaration being checked."""
        return self._fn_scope_stack[-1].name if self._fn_scope_stack else None

    def _check_assert(self, expr: ast.AssertExpr) -> Type | None:
        """Type-check assert(expr), a predicate held to purity (#1708)."""
        ty = self._check_predicate("assert", self._predicate_owner(), expr.expr)
        if ty and not isinstance(ty, UnknownType):
            if not is_subtype(base_type(ty), BOOL, self.env.fields_at):
                self._error(
                    expr.expr,
                    f"assert() requires Bool, found "
                    f"{pretty_inferred_type(ty)}.",
                    rationale=(
                        "assert() states a condition to be verified, so its "
                        "argument must be a Bool predicate."
                    ),
                    fix=(
                        "Pass a Bool condition to assert() — e.g. compare the "
                        "value or call a predicate that returns Bool."
                    ),
                    spec_ref='Chapter 6, Section 6.2.5 "Assertions (`assert`)"',
                    error_code="E172",
                )
        return UNIT

    def _check_assume(self, expr: ast.AssumeExpr) -> Type | None:
        """Type-check assume(expr), a predicate held to purity (#1708)."""
        ty = self._check_predicate("assume", self._predicate_owner(), expr.expr)
        if ty and not isinstance(ty, UnknownType):
            if not is_subtype(base_type(ty), BOOL, self.env.fields_at):
                self._error(
                    expr.expr,
                    f"assume() requires Bool, found "
                    f"{pretty_inferred_type(ty)}.",
                    rationale=(
                        "assume() introduces a condition the verifier may take "
                        "as given, so its argument must be a Bool predicate."
                    ),
                    fix=(
                        "Pass a Bool condition to assume() — e.g. compare the "
                        "value or call a predicate that returns Bool."
                    ),
                    spec_ref='Chapter 6, Section 6.2.6 "Assumptions (`assume`)"',
                    error_code="E173",
                )
        return UNIT

    # -----------------------------------------------------------------
    # Quantifiers
    # -----------------------------------------------------------------

    def _check_forall_expr(self, expr: ast.ForallExpr) -> Type | None:
        """Type-check forall(type, domain, predicate)."""
        self._check_refinement_predicates(expr.binding_type)  # #861
        self._check_quantifier_index(expr.binding_type, "forall")
        self._check_quantifier_bound(expr.domain, "forall")
        self._check_quantifier_predicate(expr.predicate, "forall")
        self._apply_quantifier_predicate(expr, "forall")
        return BOOL

    def _check_exists_expr(self, expr: ast.ExistsExpr) -> Type | None:
        """Type-check exists(type, domain, predicate)."""
        self._check_refinement_predicates(expr.binding_type)  # #861
        self._check_quantifier_index(expr.binding_type, "exists")
        self._check_quantifier_bound(expr.domain, "exists")
        self._check_quantifier_predicate(expr.predicate, "exists")
        self._apply_quantifier_predicate(expr, "exists")
        return BOOL

    def _apply_quantifier_predicate(
        self, expr: ast.ForallExpr | ast.ExistsExpr, form: str,
    ) -> None:
        """Check a quantifier's predicate, and hold the quantifier to its
        row (#1702).

        The predicate is a closure literal, checked as one: its body under
        its own row.  Code generation inlines it into the loop it lowers the
        quantifier to (spec §11.13.2), so the quantifier performs the
        predicate's effects where it is written, and is held to the
        predicate's row as an `apply_fn` of it would be: the row in force
        must permit it (E125), and its effects count for the purity check
        (E122).  Inlined, the predicate is compiled with the function around
        it, so `vera.lowering` rule 7 does not read it: its `State` and
        `Exn` operations reach that function's cell and tag."""
        self._inlined_closures.add(id(expr.predicate))
        pred_ty = self._synth_expr(expr.predicate)
        self._inlined_closures.discard(id(expr.predicate))
        if not isinstance(pred_ty, FunctionType):
            return
        if self._pure_predicates and self._pure_predicates[-1] is not None:
            # In a contract predicate (#1708) the quantifier applies a
            # predicate whose type's row names an effect: refused here,
            # unless the literal was refused where it is written
            # (`_check_anon_fn`), and held to no row in force.
            impure = self._impure_in_predicate(held_effects(pred_ty.effect))
            if impure is not None and id(expr.predicate) not in self._impure_literals:
                self._refuse_impure_predicate(
                    expr, f"The {form} quantifier", f"the {form}", impure)
            return
        effect = pred_ty.effect
        performed = held_effects(effect)
        self._effect_ops_used.update(ei.name for ei in performed)
        row = self.env.current_effect_row
        if row is None or is_effect_subtype(effect, row):
            return
        allowed = row.effects if isinstance(row, ConcreteEffectRow) else frozenset()
        missing = performed - allowed
        target, declared = self._row_owner or (
            "the enclosing function's effects clause", row)
        entries = (declared.effects if isinstance(declared, ConcreteEffectRow)
                   else frozenset())
        row_var = (declared.row_var
                   if isinstance(declared, ConcreteEffectRow) else None)
        # The row and its new members as the program writes them (#1778).
        wanted = written_effect(
            ConcreteEffectRow(entries | missing, row_var),
            self.env.type_params)
        members = [written_effect_instance(e, self.env.type_params)
                   for e in missing]
        shown = (", ".join(sorted(m for m in members if m))
                 if all(members) else "the predicate's effects")
        self._error(
            expr,
            f"{form}: its predicate requires {pretty_effect(effect)} but call "
            f"site only allows {pretty_effect(row)}.",
            rationale=(
                "A quantifier applies its predicate in place, to each value of "
                "its index, so it performs the predicate's effects where it is "
                "written: the call site must permit all of them "
                "(subeffecting), as for apply_fn."
            ),
            fix=(f"Add {shown} to {target}"
                 + (f": `{wanted}`." if wanted else ".")
                 + "  Or write a predicate whose effects the call site "
                   "permits."),
            spec_ref='Chapter 7, Section 7.8 "Effect Subtyping"',
            error_code="E125",
        )

    def _check_quantifier_index(self, te: ast.TypeExpr, form: str) -> None:
        """The index type is ``Int`` or ``Nat``, or a refinement of one
        (spec §6.3.3, E186).

        A refinement of the index is honoured: the quantifier ranges over the
        values below the bound that satisfy it (``forall`` holds when the
        predicate holds for each of them, ``exists`` when it holds for one),
        in the runtime check code generation emits.  Any other index type has
        no meaning there — the index is a count — and was accepted and never
        read, so ``forall(@String, 3, ...)`` checked and ran.  A type
        parameter defers to the instantiation, as the bound's does (PR #1202):
        the generic's integer instantiations are the ones that run, and
        checking the others where the types are known is #1506's remaining
        work.
        """
        before = len(self.errors)
        ty = self._resolve_type(te)
        if len(self.errors) > before:
            return
        base = ty
        while isinstance(base, RefinedType):
            base = base.base
        if (base is None or isinstance(base, (UnknownType, TypeVar))
                or base in (INT, NAT)):
            return
        what = pretty_type(base)
        self._error(
            te,
            f"The {form}() index type must be Int or Nat, or a refinement "
            f"of one: it is {what}.",
            rationale=(
                "A quantifier's first argument is the type of its index, "
                "which runs over 0 up to the bound: a count.  A refinement of "
                "Int or Nat narrows the values it ranges over; any other type "
                "names no count."
            ),
            fix=(
                "Give the index type @Nat or @Int — or a refinement such as "
                "@{ @Nat | @Nat.0 > 0 } to range over the values that "
                "satisfy it — and read anything else inside the predicate."
            ),
            spec_ref='Chapter 6, Section 6.3.3 "Quantified Expressions"',
            error_code="E186",
        )

    def _check_quantifier_predicate(
        self, pred: ast.AnonFn, form: str,
    ) -> None:
        """The predicate is a function of the INDEX to Bool (#1506, E179).

        Spec §6.3.3: the index runs over ``0 .. bound-1`` and the predicate is
        applied to each value, so it takes exactly one parameter, the index —
        of type ``Int`` or ``Nat``, or an alias of either — and returns
        ``Bool``.  Nothing checked it, and code generation, which lowers the
        quantifier as a loop binding an i64 counter under the parameter's type
        and reading an i32 result, stopped with E699 on a refined parameter or
        a wrong arity, and emitted a module that fails to load for a ``Bool``
        parameter or an ``Int`` result.

        A refinement of the PARAMETER is refused.  The predicate is applied
        to every value of the index, so a refinement narrower than the index
        type cannot hold for all of them, and binding a value the declared
        type excludes would mislead every guard downstream.  A refinement
        that means "range over these values" belongs on the index type,
        where it is honoured (`_check_quantifier_index`), or in the body, as
        ``P ==> ...`` for ``forall`` and ``P && ...`` for ``exists``.

        A type parameter is refused at either position (#1506): the predicate
        lowers only at the instantiations that make it ``Int``/``Nat`` ->
        ``Bool``, and the template answers for all of them.  The rule is
        `vera.lowering.quantifier_predicate_refusals` (rule 3), which code
        generation's ``_translate_quantifier`` backstops.
        """
        connective = "==>" if form == "forall" else "&&"

        def refuse(node: ast.Node, what: str) -> None:
            self._error(
                node,
                f"The {form}() predicate must be a function of the index to "
                f"Bool, fn(@Nat -> @Bool) or fn(@Int -> @Bool): {what}.",
                rationale=(
                    "A quantifier applies its predicate to every value of "
                    "the index, 0 up to the bound, so the predicate takes "
                    "exactly one parameter — the index, an Int or a Nat — "
                    "and returns Bool.  A refinement narrower than the index "
                    "type cannot hold for every value in the range, and any "
                    "other shape has no lowering: code generation binds the "
                    "index as a 64-bit integer and reads a Bool."
                ),
                fix=(
                    f"Write the predicate as fn(@Nat -> @Bool) (or @Int, or "
                    f"an alias of either).  For a refinement {{ @Nat | P }}, "
                    f"refine the index type instead — "
                    f"{form}(@{{ @Nat | P }}, ...) — or test P in the body: "
                    f"fn(@Nat -> @Bool) effects(pure) {{ P {connective} ... }}."
                ),
                spec_ref='Chapter 6, Section 6.3.3 "Quantified Expressions"',
                error_code="E179",
            )

        def resolve(te: ast.TypeExpr) -> Type | None:
            """*te* resolved — or ``None`` when resolving it was itself
            refused (an unknown name, E136; an alias arity, E133), which is
            the one diagnostic that mistake gets."""
            before = len(self.errors)
            ty = self._resolve_type(te)
            return None if len(self.errors) > before else ty

        param = (resolve(pred.params[0]) if len(pred.params) == 1 else None)
        result = resolve(pred.return_type)
        at: dict[str, ast.Node] = {
            PREDICATE_ARITY: pred,
            PREDICATE_PARAMETER: (pred.params[0] if pred.params else pred),
            PREDICATE_RESULT: pred.return_type,
        }
        for position, why in quantifier_predicate_refusals(
                len(pred.params), param, result):
            refuse(at[position], why)

    def _check_quantifier_bound(self, domain: ast.Expr, form: str) -> None:
        """The quantifier's domain is a numeric BOUND (spec §6.3.3:
        ``forall(@IndexType, @BoundExpr, @PredicateFn)`` quantifies the
        index over ``0 .. bound-1``) — require an @Int/@Nat bound (#1204).

        An array-typed domain previously type-checked and then died at
        codegen with a raw WASM translation error (`_translate_quantifier`
        lowers only the count form); rejecting it here keeps the
        check-green ⇒ compilable contract.

        The rule is `vera.lowering.quantifier_bound_lowerable` (rule 3).  A
        bound typed by a type parameter is refused at the template (#1506):
        the counter loop compares an ``i64``, so it lowers only at the
        integer instantiations, and at any other the module failed to load.
        """
        domain_ty = self._synth_expr(domain)
        if quantifier_bound_lowerable(domain_ty):
            return
        base = base_type(domain_ty) if domain_ty is not None else None
        if isinstance(base, TypeVar):
            self._error(
                domain,
                f"{form}() bound must be an integer count, got the type "
                f"parameter {base.name}.",
                rationale=(
                    "A quantifier's second argument is the exclusive upper "
                    "BOUND of the index range, which code generation "
                    "compares as a 64-bit integer.  A bound typed by a type "
                    "parameter is a count only at the instantiations that "
                    "make it Int or Nat, and the template answers for all of "
                    "them."
                ),
                fix=(
                    f"Type the bound as a count: give the parameter it comes "
                    f"from the type @Int or @Nat in place of @{base.name}, "
                    f"or pass a length — array_length(...) — as the bound."
                ),
                spec_ref='Chapter 6, Section 6.3.3 "Quantified Expressions"',
                error_code="E128",
            )
            return
        shown = getattr(base, "name", None) or {
            "FunctionType": "a function type",
        }.get(type(base).__name__, type(base).__name__)
        self._error(
            domain,
            f"{form}() bound must be an integer count, got {shown}.",
            rationale=(
                "A quantifier's second argument is the exclusive upper "
                "BOUND of the index range — the quantified variable runs "
                "over 0 .. bound-1 — not a collection to iterate. To "
                "quantify over an array's indices, pass its length as the "
                "bound and index the array inside the predicate."
            ),
            fix=self._bound_fix(domain, base),
            spec_ref='Chapter 6, Section 6.3.3 "Quantified Expressions"',
            error_code="E128",
        )

    # -----------------------------------------------------------------
    # Old / New (contract expressions)
    # -----------------------------------------------------------------

    def _check_state_forms(
        self, root: ast.Node, *, postcondition: bool = False,
    ) -> None:
        """Refuse each ``old()`` and ``new()`` under *root* that names no
        cell where it is written (spec §7.9.2).  This is the one place that
        says where the two forms may be written.

        Both name a cell of the enclosing function's OWN row, before and
        after the call, so a form is refused outside an ``ensures`` clause
        (E174, E175), where its effect has no state (E189), where the row
        does not declare its cell (E177), and where the clause cannot read
        that cell (E191, :meth:`_StateForms.place`).

        Two faults of one form are both reported where they are independent,
        and one that only follows from the other is not (#2113).  Outside
        every ``ensures`` no cell is being read, so the row is not asked
        about: E177's fix could not help until the form is moved.  An effect
        with no state is wrong wherever the form stands, so its E189 is
        given beside E174 or E175.  In an ``ensures``, E189 or E177 stands
        in place of E191: where the function has no such cell, there is none
        to be hidden.

        Asked of each root the checker checks, *postcondition* being whether
        the root is an ``ensures`` clause, while the function's declared row
        is the row in force: before a handler or a closure in *root*
        installs its own."""
        found = _StateForms(root, self._state_cell)
        for expr, around in found.forms:
            form = "old" if isinstance(expr, ast.OldExpr) else "new"
            if not postcondition:
                self._refuse_outside_ensures(expr, form)
            ei = self._resolve_effect_ref(expr.effect_ref)
            if ei is None or self._refuse_stateless_effect(expr, ei, form):
                continue
            if not postcondition:
                continue
            place = found.place(around, self._state_cell(expr.effect_ref))
            shown = format_effect_ref_structural(expr.effect_ref)
            fix = ""
            if place is not None and place.outside is None:
                fix = (f"Take {form}({shown}) out of the type, and state the "
                       f"condition on the value in the ensures clause itself, "
                       f"beside the binding.")
            elif place is not None:
                held = shown.removeprefix("State<").removesuffix(">")
                fix = (f"Bind the value with a let in the ensures clause, "
                       f"outside the {place.outside}, and use the binding "
                       f"there: `let @{held} = {form}({shown});`.")
            if self._refuse_undeclared_cell(expr, ei, form, fix):
                continue
            if place is not None:
                self._error(
                    expr,
                    f"{form}({shown}) is written {place.where}{place.fault}.",
                    rationale=(
                        f"{form}({shown}) is the value of the function's "
                        f"{shown} cell "
                        f"{'before' if form == 'old' else 'after'} the call. "
                        f"{place.why}"),
                    fix=fix,
                    spec_ref='Chapter 7, Section 7.9.2 "State in Contracts"',
                    error_code="E191",
                )

    def _refuse_outside_ensures(
        self, expr: ast.OldExpr | ast.NewExpr, form: str,
    ) -> None:
        """E174 / E175: the form is written in no ``ensures`` clause."""
        if form == "old":
            self._error(
                expr,
                "old() is only valid inside ensures() clauses.",
                rationale=(
                    "old() snapshots effect state from before the call, which "
                    "is only meaningful in a postcondition that relates "
                    "before- and after-states. A requires() or decreases() "
                    "clause is itself evaluated before the body runs, so "
                    "every expression in it already observes the pre-state "
                    "and old() has nothing left to refer to."
                ),
                fix=_STATE_FORM_PLACEMENT_FIX,
                spec_ref='Chapter 7, Section 7.9 "Effect-Contract Interaction"',
                error_code="E174",
            )
            return
        self._error(
            expr,
            "new() is only valid inside ensures() clauses.",
            rationale=(
                "new() snapshots effect state from after the call, which "
                "is only meaningful in a postcondition that relates "
                "before- and after-states. A requires() or decreases() "
                "clause is evaluated before the body runs, so the "
                "after-state new() names does not exist yet at that "
                "point."
            ),
            fix=_STATE_FORM_PLACEMENT_FIX,
            spec_ref='Chapter 7, Section 7.9 "Effect-Contract Interaction"',
            error_code="E175",
        )

    def _state_cell(self, ref: ast.EffectRefNode) -> Cell | None:
        """The cell the reference *ref* names, as `vera.lowering`'s rule 5
        compares two, or ``None`` where it names none: an effect other than
        `State`, or `State` without its one type argument (E337)."""
        if (isinstance(ref, ast.EffectRef) and ref.name == "State"
                and ref.type_args and len(ref.type_args) == 1):
            cell: Cell = self._clause_cell(
                ref.type_args[0], {}, None).identity
            return cell
        return None

    def _check_state_form(self, expr: ast.OldExpr | ast.NewExpr) -> Type:
        """The type of ``old(E)`` / ``new(E)``: its cell's.  Whether it may
        be written here is :meth:`_check_state_forms`'s to say."""
        ei = self._resolve_effect_ref(expr.effect_ref)
        return self._effect_state_type(ei) if ei else UnknownType()

    def _refuse_stateless_effect(
        self, expr: ast.OldExpr | ast.NewExpr, ei: EffectInstance, form: str,
    ) -> bool:
        """E189 (#1862): ``old()`` and ``new()`` read a `State` cell, so
        their argument MUST name a stateful effect (spec §7.9.2).  An effect
        with no state (`IO`, `Exn<Int>`, a user effect) has no value for the
        form to read, and the check gave it no type, with no diagnostic
        behind it.  Refused here, once, in place of the row's E177 too: the
        form names no cell whether the row declares the effect or not.
        Returns whether it refused.

        The effect and the cell are written as the source writes them (the
        form's argument, the enclosing function's row), in the formatter's
        structural form, the one the checker names a cell by: the fix is
        pasted, and must read back as the row's own cell.  A resolved type's
        rendering expands an alias and elides a refinement's predicate
        (`State<{@Int | ...}>` does not parse), and canonical form drops a
        match arm's redundant block (`0 -> { true }` reads back as
        `0 -> true`, another cell).  With no function around the form (a
        refinement or invariant in a declaration, already refused by E174 or
        E175) there is no row, and the fix is the one for a row with no
        cell."""
        if ei.name == "State" or self.env.lookup_effect(ei.name) is None:
            # `State`'s cell, or a name no effect in scope declares (effect
            # declarations are module-local, spec §8.4.1, and a row naming
            # one is refused, E338 or an unknown effect): the row's E177 or
            # that refusal is the error behind it.
            return False
        row = self._fn_scope_stack[-1].effect if self._fn_scope_stack else None
        cells = sorted(
            format_effect_ref_structural(r)
            for r in (row.effects if isinstance(row, ast.EffectSet) else ())
            if isinstance(r, ast.EffectRef)
            and r.name == "State" and r.type_args)
        shown = format_effect_ref_structural(expr.effect_ref)
        if cells:
            cell = cells[0]
            fix = (f"Name the State cell the postcondition means: "
                   f"`{form}({cell})` in place of `{form}({shown})`.")
        else:
            fix = (f"Name a State cell, `{form}(State<Int>)` in place of "
                   f"`{form}({shown})`, and declare it in the function's "
                   f"effects row, `effects(<State<Int>>)`, with the cell's "
                   f"type in place of `Int`.")
        self._error(
            expr,
            f"{form}({shown}) names an effect with no state: {form}() "
            f"reads a State cell.",
            rationale=(
                f"{form}() refers to the value of a State effect's cell "
                f"{'before' if form == 'old' else 'after'} the call.  "
                f"{shown} holds no state, so there is no value for the "
                f"form to name."),
            fix=fix,
            spec_ref='Chapter 7, Section 7.9.2 "State in Contracts"',
            error_code="E189",
        )
        return True

    def _refuse_undeclared_cell(
        self, expr: ast.OldExpr | ast.NewExpr, ei: EffectInstance, form: str,
        move: str,
    ) -> bool:
        """Refuse an ``old()`` / ``new()`` naming an effect the row omits
        (#1298), and return whether it did.

        Both forms read the same cell, so one rule serves both.  The cell is
        keyed by effect FAMILY (`State<Bool>` and `State<Int>` are different
        cells since #1285), and a family the enclosing row never declares has
        no cell at all: `old()` finds no snapshot local and `new()` no
        registered getter, so codegen raised E699 — the
        internal-compiler-error diagnostic whose own text says the type
        checker should have rejected the input, on a check-green program,
        carrying a bug-report request the user should not act on.

        The row is the function's DECLARED one.  `env.current_effect_row` is
        that row where :meth:`_check_state_forms` asks, before any handler
        or closure of the clause is entered; read where the form is typed,
        it was the row a `handle` in the clause extends, which let through a
        cell only that handler has (#2113).  *move* is E191's fix, where
        the clause cannot read a cell where the form is: the fix is then in
        two steps.
        """
        row = self.env.current_effect_row
        if row is None:
            return False
        declared: frozenset[EffectInstance] = (
            row.effects if isinstance(row, ConcreteEffectRow) else frozenset()
        )
        if ei in declared:
            return False
        if isinstance(row, ConcreteEffectRow) and row.row_var is not None:
            # An OPEN row's tail may carry the family at a call site, so the
            # declaration here does not settle it.  Refusing would reject a
            # program that is legal under some instantiation.
            return False
        # The effect and the row are written as the source writes them, in
        # the formatter's structural form, as E189 writes them (#1887): a
        # resolved effect's rendering expands an alias and elides a
        # refinement's predicate (`State<{@Int | ...}>` does not parse), and
        # the fix is pasted.
        written = self._fn_scope_stack[-1].effect
        named = format_effect_ref_structural(expr.effect_ref)
        refs = ([format_effect_ref_structural(r) for r in written.effects]
                if isinstance(written, ast.EffectSet) else [])
        have = ", ".join(sorted(refs)) or "pure"
        row_text = ", ".join([*refs, named])
        self._error(
            expr,
            f"{form}({named}) names an effect this function does not "
            f"declare. Declared: {have}.",
            rationale=(
                f"{form}() reads the state cell of the effect it names, and "
                f"cells are keyed by effect family — {named} and a different "
                f"instantiation of the same effect are different cells. A "
                f"family absent from the effect row has no cell in this "
                f"function, so there is no state for the contract to refer to."
            ),
            fix=(
                f"Add {named} to the effects row — effects(<{row_text}>) — or "
                f"name a family the row already declares."
                + (f"  {move}" if move else "")
            ),
            spec_ref='Chapter 7, Section 7.9 "Effect-Contract Interaction"',
            error_code="E177",
        )
        return True

    def _effect_state_type(self, ei: EffectInstance) -> Type:
        """Get the state type of a State-like effect."""
        if ei.name == "State" and ei.type_args:
            return ei.type_args[0]
        # For other effects, return Unknown
        return UnknownType()


# =====================================================================
# `_synth_expr_impl`: one arm per expression class
# =====================================================================

def _synth_int_lit(ctx: ExpressionsMixin, expr: ast.IntLit,
                   expected: Type | None) -> Type | None:
    # Byte coercion: integer literals 0–255 accepted as Byte when
    # the expected type resolves to Byte (bidirectional checking).
    # #865: see through a refinement wrapper (`{ @Byte | P }`, incl.
    # via a `type SmallByte = { @Byte | P }` alias) with `base_type`,
    # not a bare `isinstance(expected, PrimitiveType)` — otherwise
    # `let @{ @Byte | @Byte.0 < 10 } = 5` fell through to @Nat and
    # rejected the literal with E170, the same coercion gap as the
    # #865 call-argument site (the predicate is deferred to the
    # verifier, which is exactly how a `@Byte` argument to a refined
    # parameter is already handled).
    if expected is not None and base_type(expected) == BYTE:
        if 0 <= expr.value <= 255:
            return BYTE
        # #1252: `@Byte` is a target machine type like `@Int` and
        # `@Nat`, so an out-of-range literal in a `@Byte` context is
        # the same E149 — reported HERE, where the mistake is, rather
        # than left to fall through to `@Nat` and be described by
        # whatever downstream mismatch that caused.  In a join it was
        # E301 ("then-branch is Nat, else-branch is Byte"), true but
        # about a consequence; at a call argument, E202; under a `let`,
        # E170.  The literal keeps the type its context asked for, so
        # the one real error is the only one reported.
        ctx._literal_range_error(
            expr,
            f"Integer literal {expr.value} is out of range for "
            f"@Byte; the range is 0..255.",
            rationale=(
                "`@Byte` is an unsigned 8-bit integer, stored and "
                "compared at that width.  A literal outside 0..255 "
                "cannot be represented in it, so the value the "
                "verifier reasons about and the value the runtime "
                "holds would differ (#812/#1252)."
            ),
            fix=(
                "Use a literal in 0..255, or give the surrounding "
                "binding, argument or return a wider type such as "
                "`@Nat` or `@Int`."
            ),
            # This pass KNOWS the target is `@Byte`, so it supersedes
            # an unconstrained verdict on the same literal.
            contextual=True,
        )
        return BYTE
    # #812: range-check the literal against its target machine type
    # before typing it.  Every target but `@Byte` is i64 — `@Int`, and
    # `@Nat`, its non-negative half — so the bound is i64.MAX wherever
    # the literal is written, whatever its context.  A literal past it
    # is a clean error here instead of (loud) an opaque `i64.const …
    # out of range` codegen failure or (silent, unsound) a Tier-1
    # proof over a value the i64 runtime reinterprets.  The operand of
    # a negation reaches 2^63, `Int`'s minimum, and `_check_unary`
    # bounds it there.
    if (expr.value > _I64_MAX
            and ctx._negated_literal is not expr):
        base = base_type(expected) if expected is not None else None
        type_name = ("@Nat" if isinstance(base, PrimitiveType)
                     and base.name == "Nat" else "@Int")
        ctx._literal_range_error(
            expr,
            f"Integer literal {expr.value} is out of range for "
            f"{type_name} (i64); the maximum is {_I64_MAX}.",
            rationale=(
                "Integer literals are fixed-width at runtime: `@Int` "
                "is a signed 64-bit integer and `@Nat` holds its "
                "non-negative half, so neither holds a value above "
                f"{_I64_MAX}.  A literal beyond that range cannot be "
                "represented: codegen would either reject it or "
                "silently reinterpret its bit pattern, diverging from "
                "what the verifier proved (#812)."
            ),
            fix=(
                "Use a literal no greater than "
                f"{_I64_MAX}, or hold a larger value as a `@Float64` "
                "or a `@Decimal`."
            ),
            # `expected is None` names no target, so a later
            # contextual verdict (a `@Byte` one) wins.
            contextual=expected is not None,
        )
    # Every integer literal is an `Int` (spec §4.2).  In a `@Nat` or
    # refined context it is a narrowing, which the checker admits
    # (`Int` where `Nat` is expected) and the verifier obligates.
    return INT


def _synth_fn_call(ctx: ExpressionsMixin, expr: ast.FnCall,
                   expected: Type | None) -> Type | None:
    result = ctx._check_fn_call(expr, expected=expected)
    # Bidirectional coercion: when a generic call returns a type
    # with unresolved TypeVars (e.g. map_new() → Map<K, V>) and
    # we have an expected concrete type (e.g. Map<String, Int>),
    # use the expected type where one instantiation of the call's
    # variables gives it: the join an argument is fitted by (`_fits`,
    # #1684), which binds each open variable once and keeps one in a
    # position code generation compiles behaviour for, and the enclosing
    # function's own.  So `Two<T, T>`, from a call no argument of which
    # fixes `T`, is not taken as a `Two<Int, String>`, nor `Two<A, A>` in
    # a `forall<A>` body as a `Two<Int, Int>`: the call keeps its type,
    # and the site's own judgement refuses it.  A built-in's variable a
    # failed substitution lost keeps the adoption it had (#1688).  The
    # adoption is the fit an argument is given (`_fits`, #1896): the join
    # says what the open variables are and `is_subtype` whether the result
    # is the expected type, so `first([Tuple(b, fn(@Nat -> @Int) ...)])` is
    # not taken at a `Tuple<Int, fn(Int -> Int)>`, nor a `fn(P -> Int)`
    # beside an open `Option<X>` at a `fn(I -> Int)` whose `I` performs IO,
    # where the site would compare the expected type with itself.  The
    # call keeps its type, and the site refuses it.
    if (result is not None
            and expected is not None
            and contains_typevar(result)
            and not contains_typevar(expected)
            and isinstance(result, AdtType)
            and isinstance(expected, AdtType)
            and result.name == expected.name
            and len(result.type_args) == len(expected.type_args)):
        if ctx._fits(result, expected):
            return expected
    return result


_SynthArm = Callable[[ExpressionsMixin, Any, "Type | None"], "Type | None"]

#: The type an expression synthesises, by class.
_SYNTH_ARMS: Mapping[type[ast.Expr], _SynthArm] = fold.dispatch(
    "_synth_expr_impl", {
        ast.IntLit: _synth_int_lit,
        ast.FloatLit: lambda ctx, e, expected: FLOAT64,
        ast.StringLit: lambda ctx, e, expected: STRING,
        ast.InterpolatedString:
            lambda ctx, e, expected: ctx._check_interpolated_string(e),
        ast.BoolLit: lambda ctx, e, expected: BOOL,
        ast.UnitLit: lambda ctx, e, expected: UNIT,
        ast.HoleExpr:
            lambda ctx, e, expected: ctx._check_hole(e, expected=expected),
        ast.SlotRef: lambda ctx, e, expected: ctx._check_slot_ref(e),
        ast.ResultRef: lambda ctx, e, expected: ctx._check_result_ref(e),
        ast.BinaryExpr: lambda ctx, e, expected: ctx._check_binary(e),
        ast.UnaryExpr: lambda ctx, e, expected: ctx._check_unary(e),
        ast.IndexExpr:
            lambda ctx, e, expected: ctx._check_index(e, expected=expected),
        ast.FnCall: _synth_fn_call,
        ast.ConstructorCall: lambda ctx, e, expected:
            ctx._check_constructor_call(e, expected=expected),
        ast.NullaryConstructor: lambda ctx, e, expected:
            ctx._check_nullary_constructor(e, expected=expected),
        ast.QualifiedCall:
            lambda ctx, e, expected: ctx._check_qualified_call(e),
        ast.ModuleCall: lambda ctx, e, expected:
            ctx._check_module_call(e, expected=expected),
        ast.IfExpr:
            lambda ctx, e, expected: ctx._check_if(e, expected=expected),
        ast.MatchExpr:
            lambda ctx, e, expected: ctx._check_match(e, expected=expected),
        ast.Block:
            lambda ctx, e, expected: ctx._check_block(e, expected=expected),
        ast.AnonFn: lambda ctx, e, expected: ctx._check_anon_fn(e),
        ast.HandleExpr:
            lambda ctx, e, expected: ctx._check_handle(e, expected=expected),
        ast.ArrayLit: lambda ctx, e, expected:
            ctx._check_array_lit(e, expected=expected),
        ast.AssertExpr: lambda ctx, e, expected: ctx._check_assert(e),
        ast.AssumeExpr: lambda ctx, e, expected: ctx._check_assume(e),
        ast.ForallExpr: lambda ctx, e, expected: ctx._check_forall_expr(e),
        ast.ExistsExpr: lambda ctx, e, expected: ctx._check_exists_expr(e),
        ast.OldExpr: lambda ctx, e, expected: ctx._check_state_form(e),
        ast.NewExpr: lambda ctx, e, expected: ctx._check_state_form(e),
    })
