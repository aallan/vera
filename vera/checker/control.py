"""Control-flow, pattern, and handler type-checking mix-in."""

from __future__ import annotations

import dataclasses
from collections.abc import Collection, Mapping, Sequence
from typing import cast
from dataclasses import dataclass

from vera import ast, fold, naming, narrowing, patterns
from vera.checker.calls import TypePath, _variable_name, describe_position
from vera.checker.registration import builtin_effect_names
from vera.environment import AdtInfo, Binding, ConstructorInfo, FunctionInfo
from vera.errors import span_text
from vera.formatter import format_expr_canonical, format_type_canonical
from vera.lowering import (
    CLAUSE_RESUME_IN_WITH,
    STATE_CLAUSE_INLINE_DEPTH_CAP,
    Cell,
    cell_type_spelling_lowerable,
    contract_exprs,
    exn_payload_type_lowerable,
    handler_lowerable,
    shadowing_cell,
    state_cell_type_lowerable,
    state_clause_refusal,
    instantiation_text,
)
from vera.prelude import is_opaque
from vera.slots import (
    family_fallback_name,
    type_expr_slot_name,
)
from vera.types import (
    BOOL,
    BYTE,
    INT,
    NAT,
    STRING,
    UNIT,
    AdtType,
    ConcreteEffectRow,
    EffectInstance,
    EffectRowType,
    FunctionType,
    PartsAt,
    PrimitiveType,
    PureEffectRow,
    RefinedType,
    Type,
    TypeVar,
    UnknownType,
    argument_accepts,
    base_type,
    contains_typevar,
    contains_unknown,
    fresh_typevar_origin,
    holds_function,
    is_pair_represented,
    is_subtype,
    is_unknown_like,
    pretty_type,
    pretty_inferred_type,
    written_type,
    state_cell_decl_equal,
    substitute,
    types_equal,
    yields_no_value,
)


def _holds_variable(ty: Type, rigid: Collection[str]) -> bool:
    """Whether one of the enclosing function's own type variables
    (*rigid*) stands anywhere in *ty*.  A variable is one of them where its
    name is in *rigid*: a variable a call minted (`T$3`) never is, since a
    minted name holds a `$` and a declared one cannot (`UPPER_IDENT`)."""
    if isinstance(ty, TypeVar):
        return ty.name in rigid
    if isinstance(ty, AdtType):
        return any(_holds_variable(a, rigid) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(_holds_variable(p, rigid) for p in ty.params)
                or _holds_variable(ty.return_type, rigid))
    if isinstance(ty, RefinedType):
        return _holds_variable(ty.base, rigid)
    return False


def _holds_open(ty: Type, rigid: Collection[str]) -> bool:
    """Whether a type variable not one of *rigid* stands anywhere in *ty*."""
    if isinstance(ty, TypeVar):
        return fresh_typevar_origin(ty) is not None or ty.name not in rigid  # pragma: no mutate — equivalent: every variable a call leaves open is a minted one, read by `fresh_typevar_origin` (0 others reached)
    if isinstance(ty, AdtType):
        return any(_holds_open(a, rigid) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(_holds_open(p, rigid) for p in ty.params)
                or _holds_open(ty.return_type, rigid))
    if isinstance(ty, RefinedType):
        return _holds_open(ty.base, rigid)
    return False


def _rigid_named(ty: Type, rigid: Collection[str]) -> list[str]:
    """The enclosing function's own type variables in *ty*, in the order
    they first stand, each once; a minted variable is none of them, as in
    `_holds_variable`."""
    names: list[str] = []

    def walk(t: Type) -> None:
        t = base_type(t)
        if isinstance(t, TypeVar):
            if t.name in rigid and t.name not in names:
                names.append(t.name)
        elif isinstance(t, AdtType):
            for a in t.type_args:
                walk(a)
        elif isinstance(t, FunctionType):
            for p in t.params:
                walk(p)
            walk(t.return_type)

    walk(ty)
    return names


def _open_bindings(value: Type, written: Type,
                   found: dict[str, Type]) -> bool:
    """Bind each open variable of *value* to the part of *written* it
    stands against, into *found*; False where the two differ in shape or
    a variable meets two types."""
    if isinstance(value, TypeVar):
        if value.name in found:
            return types_equal(found[value.name], written)
        found[value.name] = written
        return True
    value, written = base_type(value), base_type(written)
    if isinstance(value, AdtType) and isinstance(written, AdtType):  # pragma: no mutate — equivalent: a pair of two kinds binds nothing, and the fix then holds the instantiated value to the binder (`_holds_at`), which refuses it
        return (value.name == written.name
                and len(value.type_args) == len(written.type_args)
                and all(_open_bindings(a, b, found)
                        for a, b in zip(value.type_args, written.type_args)))
    if isinstance(value, FunctionType) and isinstance(written, FunctionType):  # pragma: no mutate — equivalent: as for a data type, the fix's `_holds_at` refuses a pair of two kinds
        return (len(value.params) == len(written.params)
                and all(_open_bindings(a, b, found)
                        for a, b in zip(value.params, written.params))
                and _open_bindings(value.return_type, written.return_type,
                                   found))
    return True


#: The State operations a bare or ``State.``-qualified call can name.
_STATE_OPS = frozenset({"get", "put"})

#: The largest value an integer literal pattern can name: i64's, which an
#: `@Int` is and a `@Nat` is the non-negative half of, and `@Byte`'s.
_I64_MAX = 2**63 - 1
_BYTE_MAX = 255


@dataclass(frozen=True)
class _ClauseCell:
    """The State cell a ``get``/``put`` reaches, as code generation sees it.

    ``family`` is the cell's identity (:func:`vera.naming.family_name`, the
    name code generation's host intrinsics are keyed by); ``clauses`` the
    reaching handler's clauses, empty for a cell of the declared row; and
    ``scope`` the handler's DECLARATION-time scope, which a clause body is
    resolved in when code generation inlines it (#1211).
    """

    family: str
    base: str
    clauses: Mapping[str, ast.HandlerClause]
    scope: _OpScope | None
    #: The checker's semantic type of the cell, which E339 unifies when a
    #: type parameter is in it (#1522).
    type: Type | None = None
    #: The cell type as its handler or row writes it, alias-opaque, which
    #: E339's type-parameter fix names the cell's handler by.
    written: str = ""

    @property
    def identity(self) -> Cell:
        """The cell as `vera.lowering`'s shadowing rule compares it."""
        return Cell(self.family, self.type)


@dataclass(frozen=True)
class _OpScope:
    """Which cell each State operation reaches here, and from which index of
    the pushed-cell stack the cells are this scope's own (#1233)."""

    cells: Mapping[str, _ClauseCell]
    addressable_from: int


@dataclass
class _ClauseWalk:
    """One E339 walk's results, and the clause inlinings it has walked.

    An inlining is keyed by the clause, the scope it resolves in, the cells
    pushed and the depth: under the same key the clause body reaches the
    same operations, so it is walked once rather than once per path to it
    (a nest whose clauses each perform *k* operations has ``k ** depth``).
    Each key's clause and scope are held here, so no id in a key is reused
    while the walk runs.
    """

    #: Each refused operation: the call, why ("shadowed" or "depth"), the
    #: cell it means, and for "shadowed" the pushed cell that shadows it.
    refused: list[tuple[ast.Node, str, _ClauseCell, Cell | None]]
    inlined: dict[
        tuple[int, int, tuple[Cell, ...], int],
        tuple[ast.HandlerClause, _OpScope],
    ]


@dataclass(frozen=True)
class _HeadMisfit:
    """Why a constructor head cannot take a value of a type
    (`ControlFlowMixin._head_misfit`): it is a constructor of *owner*,
    another type; `Tuple` over a tuple of *components* components, another
    number; or `Tuple` over a value that is no tuple (neither is set)."""

    owner: str | None = None
    components: int | None = None


# #1315: the built-in ADTs that carry no constructors — the containers
# `_resolve_named_type` builds directly rather than from a `data`
# declaration.  Their absence from `env.data_types` is what let a
# constructor pattern over one through: it reads as "type not registered"
# to a lookup that cannot tell the two apart.  A user `data Array { ... }`
# registers the name, and is then ruled on as the declared ADT it is.
_CONSTRUCTORLESS_BUILTIN_TYPES = frozenset(
    {"Array", "Map", "Set", "Tuple"}
)

# #1320: what each literal pattern form can be compared against — the
# types whose values an integer / string / boolean literal can equal.
# Every integer type is admitted, `Byte` included: the rule refuses what
# can never match, and a `Byte` is an integer 0..255 that an integer
# literal can name.  `Float64` is not an integer type and the grammar has
# no float literal pattern, so a `Float64` scrutinee is matched by a
# wildcard or a binding pattern.
_LITERAL_PATTERN_TYPES: dict[type, tuple[str, tuple[Type, ...]]] = {
    ast.IntPattern: ("Int", (INT, NAT, BYTE)),
    ast.StringPattern: ("String", (STRING,)),
    ast.BoolPattern: ("Bool", (BOOL,)),
}


def _render_literal_pattern(pat: ast.Pattern) -> str:
    """The literal as written, for the E314 instruction."""
    if isinstance(pat, ast.StringPattern):
        return f'"{pat.value}"'
    if isinstance(pat, ast.BoolPattern):
        return "true" if pat.value else "false"
    if isinstance(pat, ast.IntPattern):
        return str(pat.value)
    return "<literal>"  # pragma: no cover — only literal forms reach here


def _names_any(te: ast.TypeExpr, names: Collection[str]) -> bool:
    """Whether the type expression *te* names one of *names* anywhere in
    it: a type, an effect, or a slot reference's type, a refinement's
    predicate and the closures in it included."""
    stack: list[ast.Node] = [te]
    while stack:
        node = stack.pop()
        if isinstance(node, (ast.NamedType, ast.EffectRef)):
            if node.name in names:
                return True
        elif isinstance(node, ast.SlotRef) and node.type_name in names:
            return True
        for fld in dataclasses.fields(node):
            val = getattr(node, fld.name)
            if isinstance(val, ast.Node):
                stack.append(val)
            elif isinstance(val, (list, tuple)):
                stack.extend(v for v in val if isinstance(v, ast.Node))
    return False


def _no_call(_call: ast.Expr) -> str | None:
    """A call-type oracle that reads no call: a call's result is never a
    constant, and the checker's types for one are a table only artifact
    collection fills."""
    return None


def _no_guarded_subtraction(_sub: ast.Expr) -> bool:
    """A subtraction-guard oracle that guards none: in an `@Int` arm every
    subtraction can go below zero as far as the join knows (a `@Nat`
    subtraction of two `@Nat` values is itself a `@Nat` arm)."""
    return False


def _refinement_chain(ty: Type) -> tuple[Type, tuple[ast.Expr, ...]]:
    """*ty*'s base under its refinements, and their predicates, innermost
    first: `{ { @Int | P } | Q }` is `Int` and `(P, Q)`."""
    predicates: list[ast.Expr] = []
    while isinstance(ty, RefinedType):
        predicates.append(ty.predicate)
        ty = ty.base
    predicates.reverse()
    return ty, tuple(predicates)


def _shared_prefix(
    a: tuple[ast.Expr, ...], b: tuple[ast.Expr, ...],
) -> tuple[ast.Expr, ...]:
    """The refinements two chains share, innermost first: each compared by
    its predicate, as `narrowing.same_established` compares them."""
    shared = 0
    for x, y in zip(a, b):
        if x != y:
            break
        shared += 1
    return a[:shared]


def _accepted_row(rows: list[EffectRowType],
                  joined: EffectRowType) -> EffectRowType:
    """The effect row every arm's function accepts at a position that
    accepts a function (#1716): the effects every row names (`pure` beside
    `<IO>` is `pure`, `<IO, State<Int>>` beside `<IO>` is `<IO>`), with a
    row variable kept only where every row ends in that same variable;
    otherwise the row is closed at those effects (`pure` beside
    `<IO, E>` is `pure`).  *joined*, the join's own row, comes back
    where it is that row already, or where there are no rows."""
    if not rows:
        return joined
    named = [row.effects if isinstance(row, ConcreteEffectRow)
             else frozenset[EffectInstance]() for row in rows]
    shared = named[0].intersection(*named[1:])
    tails = {row.row_var if isinstance(row, ConcreteEffectRow) else None
             for row in rows}
    (tail,) = tails if len(tails) == 1 else (None,)
    if tail is None and not shared:
        return joined if isinstance(joined, PureEffectRow) else PureEffectRow()
    if (isinstance(joined, ConcreteEffectRow) and joined.row_var == tail
            and joined.effects == shared):
        return joined
    return ConcreteEffectRow(shared, tail)


def _constrains(ty: Type, joined_base: Type) -> bool:
    """Whether an arm of type *ty* states anything at a position the join
    holds *joined_base* at: not where it is open (a type variable the join
    filled from another arm, or the checker's unknown), and not where it
    yields no value (`Never`).  A type variable the join kept (the
    enclosing function's own, the same on both sides) is no open position:
    the arm states its refinements there."""
    base = _refinement_chain(ty)[0]
    if isinstance(base, TypeVar):
        return isinstance(joined_base, TypeVar) and base.name == joined_base.name
    if isinstance(base, UnknownType):
        return False
    return not yields_no_value(base)


def _shared_facts(
    joined: Type, arms: Sequence[tuple[ast.Expr | None, Type]],
    data_parts: PartsAt,
) -> Type:
    """*joined*, stating at each position only the facts every arm that
    yields a value states there (#1716).

    The join of two types (`CallsMixin._join`) answers with its second, each
    open position filled from the first, and keeps the second's refinements
    whatever the first states; `is_subtype` admits a base where its
    refinement is expected, and an `@Int` where a `@Nat` is.  So an `if`
    came out at its else branch's type, a `match` at its first value arm's
    and an `Exn` handler at its body's, and every reader of the type took
    one arm's refinement as a fact of a value that may be another arm's.  A
    join's value is one of its arms', so it states what they all state:

    * a refinement every arm states at a position stays; one an arm does not
      state, or states with another predicate, is dropped to the base there
      (the chains' shared prefix, each refinement compared by its
      predicate);
    * a `@Nat` beside an `@Int` is an `@Int`, spec §4.4's meet of the two,
      at every position that holds a value; at a position that accepts
      one, a function type's parameter, it is a `@Nat` (below); at the head an `@Int` arm that is statically
      non-negative (`narrowing.is_static_nat_typed`, the rule code
      generation's guard reads: a non-negative literal, `@Nat.0 + 1`) and
      holds no subtraction (`narrowing.has_underflow_leaf`: `@Nat.0 - 1`
      can be negative, and an `Exn` handler's stand-in would take the
      `@Nat` as a fact of it) is read as a `@Nat`, spec §4.8's exception
      (#1756), so a join of `@Nat` arms and such `@Int` arms is a `@Nat` in
      either order;
    * an arm open at a position (a type variable the join filled from
      another arm, the checker's unknown) or one that yields no value
      (`Never`) states nothing there.

    The structure (the data types, each open position's filling) is the
    join's; this judgement only removes facts, so it admits nothing the join
    did not, and its answer does not depend on the order of the arms.  A
    function type's parameter is a position that accepts a value: the join
    is applied to one argument, which must suit whichever arm it is, so a
    `@Nat` beside an `@Int` there is a `@Nat`, and binding an `@Int`
    argument into it is the `Nat` narrowing, obligated where it is bound.
    The side flips at each parameter (a parameter's own parameter holds a
    value again) and carries through a return type and a data type's
    argument, unless the type's fields hold that argument the other way
    round, as a function's parameter (`argument_accepts`, #1909).  A
    function type at an accepting position has the effect row every arm
    accepts there, the effects every row names, a row variable kept only
    where every row ends in it (`_accepted_row`: a `pure` callback beside
    an `<IO>` one, or an `<IO, E>` one, is `pure`).  At a
    position that holds a value the row is the join's, the wider
    (`_join_either`).  A parameter's refinements are what every arm
    accepts too: where the arms' chains are nested and the arm that owns
    the longest has the position's base (after the `Nat` rule), that arm's
    own chain, so `fn(Int -> X)` beside `fn(Small -> X)` is
    `fn(Small -> X)`; a chain is never moved onto another base (a refined
    `Int` beside a `Nat` gives a plain `Nat`).  Where two chains state
    different predicates at one level the parameter has the shared prefix,
    which an arm stating one of them does not fit under rule 9's formal
    relation: `ControlFlowMixin._value_join` refuses that arm (E190, #1885),
    so a callback's result whose arms differ by base (a `Nat` beside a
    refined `Int`, where no chain is kept) is refused there too.  Binding
    the join where a refined type is expected is then the narrowing it is,
    obligated by its leaves.
    """
    return _shared_at(joined, list(arms), data_parts)


def _shared_at(
    joined: Type, arms: list[tuple[ast.Expr | None, Type]],
    data_parts: PartsAt, accepting: bool = False,
) -> Type:
    """:func:`_shared_facts` at one position, *arms* the arms' types there,
    each with its expression at the head (where the static-literal exception
    reads it) and ``None`` below; *accepting* where the position accepts a
    value (a function type's parameter, or a type argument a data type
    holds that way: `argument_accepts`) rather than holds one."""
    base, predicates = _refinement_chain(joined)
    if isinstance(base, UnknownType):
        return joined
    stating = [(expr, ty) for expr, ty in arms if _constrains(ty, base)]
    kept = predicates
    for _, ty in stating:
        kept = _shared_prefix(kept, _refinement_chain(ty)[1])
    shared_base = base
    if isinstance(base, PrimitiveType) and base.name in ("Nat", "Int"):
        nat_arm = int_arm = False
        every_int_static = True
        for expr, ty in stating:
            arm_base = _refinement_chain(ty)[0]
            if not isinstance(arm_base, PrimitiveType):
                continue
            if arm_base.name == "Nat":
                nat_arm = True
            elif arm_base.name == "Int":
                int_arm = True
                if not (expr is not None
                        and narrowing.is_static_nat_typed(expr, _no_call)
                        and not narrowing.has_underflow_leaf(
                            expr, _no_guarded_subtraction)):
                    every_int_static = False
        if nat_arm and int_arm:
            shared_base = NAT if accepting or every_int_static else INT
    elif isinstance(base, AdtType) and base.type_args:
        args = []
        for i, arg in enumerate(base.type_args):
            parts: list[tuple[ast.Expr | None, Type]] = []
            for _, ty in stating:
                arm_base = _refinement_chain(ty)[0]
                if (isinstance(arm_base, AdtType)
                        and arm_base.name == base.name
                        and len(arm_base.type_args) == len(base.type_args)):
                    parts.append((None, arm_base.type_args[i]))
            args.append(_shared_at(
                arg, parts, data_parts,
                accepting != argument_accepts(base, i, data_parts)))
        if any(a is not b for a, b in zip(args, base.type_args)):
            shared_base = AdtType(base.name, tuple(args))
    elif isinstance(base, FunctionType):
        params: list[Type] = []
        returns: list[tuple[ast.Expr | None, Type]] = []
        per_param: list[list[tuple[ast.Expr | None, Type]]] = [
            [] for _ in base.params]
        rows: list[EffectRowType] = []
        for _, ty in stating:
            arm_base = _refinement_chain(ty)[0]
            if (isinstance(arm_base, FunctionType)
                    and len(arm_base.params) == len(base.params)):
                for i, param in enumerate(arm_base.params):
                    per_param[i].append((None, param))
                returns.append((None, arm_base.return_type))
                rows.append(arm_base.effect)
        for param, parts in zip(base.params, per_param):
            params.append(_shared_at(param, parts, data_parts, not accepting))
        ret = _shared_at(base.return_type, returns, data_parts, accepting)
        effect = base.effect
        if accepting:
            effect = _accepted_row(rows, effect)
        if (ret is not base.return_type or effect is not base.effect
                or any(p is not q for p, q in zip(params, base.params))):
            shared_base = FunctionType(tuple(params), ret, effect)
    if accepting and stating:
        # What every arm accepts: where the chains are nested and the arm
        # that owns the longest has the position's base, that arm's own
        # chain; otherwise the shared prefix above.
        chains = [_refinement_chain(ty) for _, ty in stating]
        owner_base, longest = max(chains, key=lambda chain: len(chain[1]))
        if owner_base == shared_base and all(
                _shared_prefix(chain, longest) == chain
                for _, chain in chains):
            kept = longest
    if shared_base is base and kept == predicates:
        return joined
    out = shared_base
    for predicate in kept:
        out = RefinedType(out, predicate)
    return out


def _variable_names(ty: Type) -> set[str]:
    """The names of the type variables *ty* holds, at any depth."""
    base = base_type(ty)
    if isinstance(base, TypeVar):
        return {base.name}
    if isinstance(base, AdtType):
        return {v for a in base.type_args for v in _variable_names(a)}
    if isinstance(base, FunctionType):
        return {v for part in (*base.params, base.return_type)
                for v in _variable_names(part)}
    return set()


class ControlFlowMixin:

    #: The scrutinee whose arm's pattern is being checked, its expression
    #: and type, for a binder's fix that names it (`_open_variable_fix`).
    _match_scrutinee: tuple[ast.Expr, Type] | None = None

    # -----------------------------------------------------------------
    # Control flow
    # -----------------------------------------------------------------

    def _value_join(
        self, joined: Type, arms: Sequence[tuple[ast.Expr | None, Type]],
        *, expected: Type | None = None, report: bool = True,
    ) -> Type:
        """The type a value join is recorded at: an `if` over its branches,
        a `match` over its arms, an `Exn` handler over its body and clauses,
        *joined* being the structure the join of their types gives
        (`_join`), stating only the facts every arm states
        (:func:`_shared_facts`, #1716).

        Where the arms state two refinements at a function type's
        parameter, the join keeps their shared prefix, which no arm accepts
        all of: that arm is refused at the join (E190, #1885), as it is at
        any other flow into the type.  An arm that fits *expected*, the type
        the join's context holds its value to, is not: the value goes there
        and nowhere else, so it is judged against that type, and what the
        join's own type owes there is owed where the value binds (#1909).
        Without *report* nothing is refused here: an array literal holds
        each element to the join itself, one report an element
        (`_judge_element`)."""
        shared = _shared_facts(joined, arms, self.env.parts_at)
        for expr, ty in arms if report else ():
            if (expr is None or self._holds_at(ty, shared)
                    or (expected is not None
                        and not contains_unknown(expected)
                        and is_subtype(ty, expected, self.env.parts_at))):
                continue
            node = expr.expr if isinstance(expr, ast.Block) else expr
            if self._refuse_unfit_function_value(
                    node, ty, shared, "the join with its sibling arms",
                    "declare every arm at", value_node=False,
                    own_error=False,  # pragma: no mutate — equivalent: a join that forms has every arm fitting its shared type with narrowings aside; False so an arm is never accepted for want of an error of its own
            ):
                break
            # An arm no E190 or E193 explains is refused all the same: a
            # value is never given a type it does not fit (#1909).
            self._error(
                node,
                f"This value has type {pretty_inferred_type(ty)}, which "
                f"does not fit {pretty_inferred_type(shared)}, the type it "
                f"and its sibling arms have together.",
                rationale="A join has one type, which every one of its "
                          "arms fits.",
                fix=self._arm_fix(shared),
                spec_ref='Chapter 4, Section 4.8 "Conditional Expressions"',
                error_code="E302",
            )
            return UnknownType()
        return shared

    def _complete_arms(self, arms: list[tuple[ast.Expr, Type]],
                       joined: Type) -> None:
        """Each arm of a join, its type *ty* now part of *joined*, with the
        variables its constructors left open completed in its recorded
        types (#1866).  An arm is synthesized once, against the type the
        join's context expects, never against a sibling's type (spec §5.9):
        a sibling's type fixes no variable and sets no expectation.  What
        the arm's own synthesis could not give a constructor (`None` beside
        `Some(3)`), the join gives here, in the record alone.

        Only a variable a constructor minted (`_constructor_minted`) is
        completed, and never one a call's recorded instantiation holds
        (`idg(None)`'s `Option<T$n>`): an instance is the call's own, read
        off `instantiations`, which this never writes, so no join fixes a
        call's type arguments."""
        for arm, ty in arms:
            if not contains_typevar(ty):
                continue
            bound: dict[str, Type] = {}
            self._unify_for_inference(ty, joined, bound)
            records = self.instantiations or {}
            held = {v for node in fold.walk(arm)
                    if node.node_id is not None
                    and (rec := records.get(node.node_id)) is not None
                    for part in rec.mapping.values()
                    for v in _variable_names(part)}
            sigma = {v: b for v, b in bound.items()
                     if v in self._constructor_minted and v not in held
                     and not contains_typevar(b)}
            if sigma:
                self._record_completion(arm, sigma)

    def _record_completion(self, arm: ast.Expr,
                           sigma: dict[str, Type]) -> None:
        """*sigma* substituted into the type recorded for each node of
        *arm*, in every table that records one (`node_semantic_types`, the
        span tables)."""
        for node in fold.walk(arm):
            if not isinstance(node, ast.Expr):
                continue
            if (self.node_semantic_types is not None
                    and node.node_id is not None
                    and node.node_id in self.node_semantic_types):
                self.node_semantic_types[node.node_id] = substitute(
                    self.node_semantic_types[node.node_id], sigma)
            key = ast.span_key(node)
            if key is None:
                continue  # pragma: no mutate — unreached: every expression the parser builds has a span, so no completed arm holds one without (run 0 times over 33 test files: those that import this module bar the mutation lane's own, and `tests/test_checker*.py` and `tests/test_typed*.py`)
            if (self.expr_semantic_types is not None
                    and key in self.expr_semantic_types):
                done = substitute(self.expr_semantic_types[key], sigma)
                self.expr_semantic_types[key] = done
                if self.expr_types is not None:
                    self.expr_types[key] = pretty_type(done)

    def _join_either(self, ty: Type, onto: Type) -> Type | None:
        """The structure of a value join of an arm of *ty* with what the
        arms before it give, *onto*, as the `match` and the `Exn` handler
        take it (#1716): *ty* joined onto *onto* (`_join`), or *ty* itself
        where *onto* is a subtype of it.  The walk is directional over a
        function type's effect row (the first side's row a subtype of the
        second's), so a pure function beside an `<IO>` one is the `<IO>`
        one in either order, the wider row; and under a subtype it answers
        the onto side where it refuses (`_join_parts`), so *onto* joined
        onto *ty* is *ty*.  Where the walk refuses one order it is asked
        the other, as an `if`'s branches are, so the arms' order is not the
        walk's: a `fn(Int, P -> Int)` arm beside a `fn(Nat, I -> Int)` one
        (`P` pure, `I` under `<IO>`) joins to `fn(Nat, P -> Int)` whichever
        comes first (#1885)."""
        merged = self._join(ty, onto)
        if merged is None:
            merged = self._join(onto, ty)
        if merged is None and is_subtype(onto, ty, self.env.parts_at):
            merged = ty
        return merged

    def _join_step(self, onto: Type, ty: Type, *,
                   settled: bool = False) -> Type | None:
        """The structure of a value join of a value of type *ty* with what
        the values before it give, *onto*: a `match`'s arms (spec §4.9) and
        an array literal's elements with nothing expected of the literal
        (spec §4.12.1), one value at a time (`_join`, #1668); `None` where
        no type holds the two.  A value that does not complete (`Never`),
        or of a type the check does not know, takes no part.  Where the values so far leave a position open and
        this one leaves none, it is this value's type, with any part it
        leaves unknown given by them; otherwise it is theirs, with each
        position they leave open given by this value (`_join_either`).
        The facts the join states are `_value_join`'s, read over every
        value at once.  *settled* is `_join_past_lost`'s."""
        if isinstance(onto, UnknownType) or yields_no_value(onto):
            return ty
        if isinstance(ty, UnknownType) or yields_no_value(ty):
            return onto
        if contains_typevar(onto) and not contains_typevar(ty):
            outcome = self._join_parts(onto, ty)
            if outcome.joined is None and outcome.builtin:
                # The join stops at a built-in's type variable a failed
                # substitution lost (#1688), and at nothing else.
                return self._join_past_lost(onto, ty, settled=settled)
            return outcome.joined
        return self._join_either(ty, onto)

    def _check_if(self, expr: ast.IfExpr, *,
                  expected: Type | None = None) -> Type | None:
        """Type-check if-then-else."""
        cond_ty = self._synth_expr(expr.condition)
        if cond_ty and not isinstance(cond_ty, UnknownType):
            if not is_subtype(base_type(cond_ty), BOOL, self.env.parts_at):
                self._error(
                    expr.condition,
                    f"If condition must be Bool, found "
                    f"{pretty_inferred_type(cond_ty)}.",
                    rationale="The condition of an if-expression must have "
                              "type Bool.",
                    fix=self._condition_fix(expr.condition, cond_ty),
                    spec_ref='Chapter 4, Section 4.8 "Conditional Expressions"',
                    error_code="E300",
                )

        then_ty = self._synth_expr(expr.then_branch, expected=expected)
        else_ty = self._synth_expr(expr.else_branch, expected=expected)

        if then_ty is None or else_ty is None:  # pragma: no cover — defensive: _synth_expr returns UnknownType, not None
            return then_ty or else_ty
        if isinstance(then_ty, UnknownType):
            return else_ty
        if isinstance(else_ty, UnknownType):
            return then_ty

        # Never propagation
        if yields_no_value(then_ty):
            return else_ty
        if yields_no_value(else_ty):
            return then_ty

        # Branches must have compatible types.  The `if` has the type the
        # two have together (`_join`, #1668): the type of the branch the
        # other is a subtype of, with each position it leaves open given by
        # the other, so `[]` beside `["abc"]` is an `Array<String>` in
        # either order.
        branches = [(expr.then_branch, then_ty), (expr.else_branch, else_ty)]
        if is_subtype(then_ty, else_ty, self.env.parts_at):
            # Under a subtype the join answers: `_join_parts` gives the
            # onto side where the walk refuses.  The other order (the else
            # branch a subtype of the then branch alone: a function type
            # whose effect row widens) is the general path's below.
            return self._value_join(
                cast(Type,  # pragma: no mutate — equivalent: `cast` returns its argument; the type it names is read by mypy alone
                     self._join(then_ty, else_ty)), branches,
                expected=expected)

        # Each branch was synthesized once, against the `if`'s own
        # `expected`, never against its sibling's type (#1866).  Where one
        # branch leaves a position open and the other none, the open one's
        # type is joined onto the closed one's, which gives each open
        # position its type (that one order alone is asked, #1918);
        # otherwise the join is asked in both orders.  `_complete_arms`
        # then writes what the join gave into each branch's recorded
        # types; branches of two types no position reconciles are refused.
        joined: Type | None
        if contains_typevar(then_ty) and not contains_typevar(else_ty):
            joined = self._join(then_ty, else_ty)
        elif contains_typevar(else_ty) and not contains_typevar(then_ty):
            joined = self._join(else_ty, then_ty)
        else:
            outcome = self._join_parts(else_ty, then_ty)
            joined = outcome.joined or self._join(then_ty, else_ty)
            if joined is None and outcome.builtin:
                # The join stops at a built-in's type variable a failed
                # substitution lost (#1688), and at nothing else.
                joined = self._join_past_lost(else_ty, then_ty)
        if joined is not None:
            self._complete_arms([(expr.then_branch, then_ty),
                                 (expr.else_branch, else_ty)], joined)
            return self._value_join(joined, [(expr.then_branch, then_ty),
                                             (expr.else_branch, else_ty)],
                                    expected=expected)

        if self._refuse_never_beside(expr.then_branch, then_ty,
                                     [(expr.else_branch, else_ty)],
                                     "the `if`'s other branch"):
            return UnknownType()
        self._error(
            expr,
            f"If branches have incompatible types: then-branch is "
            f"{pretty_inferred_type(then_ty)}, else-branch is "
            f"{pretty_inferred_type(else_ty)}.",
            rationale="Both branches of an if-expression must have "
                      "the same type.",
            fix=self._branch_fix(then_ty, else_ty),
            spec_ref='Chapter 4, Section 4.8 "Conditional Expressions"',
            error_code="E301",
        )
        # A refused join has no type: `Unknown`, which no consumer judges,
        # so the refusal stands alone (#1922).  Neither branch's type is
        # the `if`'s, and a consumer judging one would report a mismatch
        # by the order of the branches.
        return UnknownType()

    def _check_match(self, expr: ast.MatchExpr, *,
                     expected: Type | None = None) -> Type | None:
        """Type-check a match expression."""
        for arm in expr.arms:
            self._register_arm_pattern_reads(expr.scrutinee, arm.pattern)
        # #1812: a binding pattern names the scrutinee's type, which settles
        # a part the scrutinee leaves open (`match none_ord(()) {
        # @Option<Int> -> .. }`).
        named = next((ty for arm in expr.arms
                      if isinstance(arm.pattern, ast.BindingPattern)
                      and (ty := self._pattern_binding_type(
                          arm.pattern.type_expr)) is not None), None)
        scrutinee_ty = self._settle(
            expr.scrutinee, self._synth_held(expr.scrutinee), named)
        if scrutinee_ty is None:  # pragma: no cover — defensive: _synth_expr returns UnknownType, not None
            return None
        # #1671: an expression the check has refused is typed `Unknown`,
        # which gives the arms no type to cover, so a scrutinee typed
        # `Unknown` is not judged for coverage.  A diagnostic stands behind
        # every `Unknown` (#1862): an error, at the expression or at a
        # declaration (E158) or an import (E155), or a typed hole's W001.
        # A position inside the scrutinee left a type variable no inference
        # bound is not judged once an error has been reported, read here,
        # before the arms are checked: an error inside an arm says nothing
        # about the scrutinee (`_pattern_domain`, #1697).
        after_error = self._error_reported()
        in_error = isinstance(base_type(scrutinee_ty), UnknownType)

        result_type: Type | None = None
        refused = False
        arm_types: list[tuple[ast.Expr, Type]] = []
        for arm in expr.arms:
            # Check pattern and collect bindings.  A binder's fix may name
            # the scrutinee (`_binder_mismatch`), so it is held while the
            # arm's pattern is checked.
            self._match_scrutinee = (expr.scrutinee, scrutinee_ty)
            bindings = self._check_pattern(arm.pattern, scrutinee_ty)
            self._match_scrutinee = None  # pragma: no mutate — equivalent: read only while an arm's pattern is checked, after it is set; each arm sets it before its pattern, and a nested `match` is in a body, checked after

            # Push scope with pattern bindings
            self.env.push_scope()
            for b in bindings:
                self.env.bind(b.type_name, b.resolved_type, "match")

            # Synth arm body type (pass expected for bidirectional)
            arm_ty = self._synth_expr(arm.body, expected=expected)
            self.env.pop_scope()

            if arm_ty is None or isinstance(arm_ty, UnknownType):
                continue
            arm_types.append((arm.body, arm_ty))

            if result_type is None or isinstance(result_type, UnknownType):
                result_type = arm_ty
            else:
                joined = self._join_step(result_type, arm_ty)
                if joined is not None:
                    result_type = joined
                else:
                    # Both types are inferred, so an open position shows
                    # as `?` (`pretty_inferred_type`): an arm synthesized
                    # again, as a call argument is, then reports once.
                    refused = True
                    if self._refuse_never_beside(
                            arm.body, arm_ty, arm_types[:-1],
                            "the `match`'s other arm"):
                        continue
                    self._error(
                        arm.body if hasattr(arm, 'body') else expr,
                        f"Match arm type {pretty_inferred_type(arm_ty)} is "
                        f"incompatible with previous arm type "
                        f"{pretty_inferred_type(result_type)}.",
                        rationale="All match arms must have the same type.",
                        fix=self._arm_fix(result_type),
                        spec_ref='Chapter 4, Section 4.9 "Match Expressions"',
                        error_code="E302",
                    )

        # #1497: a match naming a refused declaration's constructor was
        # written against that declaration, so its coverage is not judged.
        if not (self._refused_ctor_names and any(
                self._names_refused_ctor(arm.pattern) for arm in expr.arms)):
            self._check_exhaustiveness(expr, scrutinee_ty, in_error=in_error,
                                       after_error=after_error)
        # A refused join has no type (#1922): `Unknown`, which no consumer
        # judges, so each E302 stands alone; the arms before a refused one
        # are no more the `match`'s type than the arms after it.
        if result_type is None or refused:
            return UnknownType()
        self._complete_arms(arm_types, result_type)
        return self._value_join(result_type, arm_types, expected=expected)

    def _names_refused_ctor(self, pat: ast.Pattern) -> bool:
        """Whether *pat* names a constructor of a refused declaration.

        Only a name nothing registered answers: a refused `data Int
        { Some(Bool) }` leaves the prelude's `Some` resolvable, and a match
        on it must still be judged for coverage — the guard the pattern and
        call sites apply too.
        """
        if isinstance(pat, (ast.NullaryPattern, ast.ConstructorPattern)) and (
                pat.name in self._refused_ctor_names
                and self.env.lookup_constructor(pat.name) is None):
            return True
        if isinstance(pat, ast.ConstructorPattern):
            return any(
                self._names_refused_ctor(sub) for sub in pat.sub_patterns)
        return False

    def _check_exhaustiveness(
        self, expr: ast.MatchExpr, scrutinee_ty: Type, *, in_error: bool,
        after_error: bool,
    ) -> None:
        """Check that match arms cover all possible values of the scrutinee.

        Spec Section 4.9.2: compiler MUST verify match is exhaustive.
        Spec Section 4.9.3: compiler SHOULD warn about unreachable arms.

        A scrutinee *in_error* (#1671) has no type to judge coverage by, so
        only the arms are judged: an arm after a catch-all is unreachable
        whatever the scrutinee's type.  *after_error*: an error had been
        reported when the scrutinee was typed, which decides how a position
        inside it whose type the check did not settle is read
        (`_pattern_domain`).
        """
        raw_ty = base_type(scrutinee_ty)

        # --- Unreachable arm detection ---
        catch_all_idx: int | None = None
        for i, arm in enumerate(expr.arms):
            pat = arm.pattern
            if isinstance(pat, (ast.WildcardPattern, ast.BindingPattern)):
                catch_all_idx = i
                break

        if catch_all_idx is not None:
            # Warn about arms after the catch-all
            for j in range(catch_all_idx + 1, len(expr.arms)):
                self._error(
                    expr.arms[j].pattern,
                    "Unreachable match arm: pattern after catch-all "
                    "will never match.",
                    severity="warning",
                    rationale="A wildcard or binding pattern already "
                    "matches all remaining values.",
                    fix="Remove this arm or move it before the catch-all.",
                    spec_ref='Chapter 4, Section 4.9.3 "Redundancy"',
                    error_code="E310",
                )
            return  # catch-all guarantees exhaustiveness
        if in_error:
            return  # #1671: no type for the arms to cover

        # --- ADT exhaustiveness ---
        if isinstance(raw_ty, AdtType):
            # #1513: a type this file does not import is judged by its own
            # declaration, as its constructors are resolved by it.  A tuple
            # type is its one constructor, `Tuple`, over its components.
            info = self._match_data_type(raw_ty.name)
            if raw_ty.name != "Tuple" and (
                    info is None or not self._takes_apart(info)):
                # An unknown data type, or one no pattern but a catch-all
                # matches: each arm that names a constructor or a literal
                # has its own error.
                return
            # #1697: every pattern is read to its full depth, so a case
            # missing inside a constructor's fields is missing as one at
            # the top is, and the message names it (`W(Green)`).
            scrutinee: Type = raw_ty
            missing = patterns.missing_cases(
                [self._coverage_pattern(arm.pattern) for arm in expr.arms],
                scrutinee,
                lambda ty: self._pattern_domain(ty, after_error=after_error))
            if missing:
                self._error(
                    expr,
                    f"Non-exhaustive match: missing patterns for "
                    f"{', '.join(missing)}.",
                    rationale="All constructors of the matched type "
                    "must be covered.",
                    fix="Add a wildcard '_' arm or cover all cases.",
                    spec_ref='Chapter 4, Section 4.9.2 "Exhaustiveness"',
                    error_code="E311",
                )
            return

        # --- Bool exhaustiveness ---
        if isinstance(raw_ty, PrimitiveType) and raw_ty.name == "Bool":
            covered_bools: set[bool] = set()
            for arm in expr.arms:
                pat = arm.pattern
                if isinstance(pat, ast.BoolPattern):
                    covered_bools.add(pat.value)
            missing_bools = []
            if True not in covered_bools:
                missing_bools.append("true")
            if False not in covered_bools:
                missing_bools.append("false")
            if missing_bools:
                self._error(
                    expr,
                    f"Non-exhaustive match: missing patterns for "
                    f"{', '.join(missing_bools)}.",
                    rationale="Bool matches must cover both true and false.",
                    fix="Add a wildcard '_' arm or cover all cases.",
                    spec_ref='Chapter 4, Section 4.9.2 "Exhaustiveness"',
                    error_code="E312",
                )
            return

        # --- Infinite types (Int, String, Float64, Nat, etc.) ---
        # No catch-all found and type has infinite domain → non-exhaustive
        self._error(
            expr,
            "Non-exhaustive match: type has infinite domain, "
            "a wildcard '_' or binding pattern is required.",
            rationale="Matches on types with infinite values cannot "
            "enumerate all cases.",
            fix="Add a wildcard '_' arm or a binding pattern.",
            spec_ref='Chapter 4, Section 4.9.2 "Exhaustiveness"',
            error_code="E313",
        )

    def _coverage_pattern(self, pat: ast.Pattern) -> ast.Pattern:
        """*pat* as the coverage reading takes it: a sub-pattern the check
        refused (E314, an unknown constructor) takes every value, so its arm
        draws no E311 beside that error, as a scrutinee in error draws none
        (#1671).  The pattern itself is read as written, so what it leaves
        at the scrutinee is named beside its error, as it always was."""
        if not isinstance(pat, ast.ConstructorPattern):
            return pat
        return dataclasses.replace(pat, sub_patterns=tuple(
            ast.WildcardPattern() if id(sub) in self._refused_patterns
            else self._coverage_pattern(sub) for sub in pat.sub_patterns))

    def _match_data_type(self, name: str) -> AdtInfo | None:
        """The data declaration a `match` over type *name* is judged by: the
        one in scope, or (#1513) the one a type this file does not import
        denotes."""
        return (self.env.data_types.get(name)
                or self._stranger_data_type(name))

    def _takes_apart(self, info: AdtInfo) -> bool:
        """Whether this file can name *info*'s constructors: a library type
        whose constructors are the library's own (`vera.prelude.is_opaque`)
        is taken apart in the library alone."""
        return self._prelude_namespace or not is_opaque(info.constructors)

    def _pattern_domain(
        self, ty: Type, *, after_error: bool,
    ) -> patterns.Domain[Type] | None:
        """What the values at a `match` position of type *ty* are, for the
        coverage reading (`vera.patterns.missing_cases`, #1697).

        A data type's are its declaration's constructors, each field at the
        type the scrutinee's type arguments give it, as a constructor
        pattern binds them; a tuple type's, its one constructor `Tuple` over
        its components; `Bool`'s, `true` and `false`.  Every other type has
        an open domain, which only a catch-all covers, as a scrutinee of it
        needs one (E313): every other primitive, a built-in with no
        constructors, a library type whose constructors no program names
        (`_takes_apart`), and a function type.  A position typed `Unknown` is
        not judged (``None``), as a scrutinee typed `Unknown` is not
        (#1671): a diagnostic stands behind every `Unknown` (#1862), so the
        arms draw no E311 beside it.  A type variable is open, unless an
        error has been reported by the time the scrutinee is typed
        (*after_error*): then the error is what left it unsettled, and it is
        not judged either.  One no inference bound (`T$1`, which `Some(e)`
        has where `e` is in error, and `None` with no type to take) takes
        any pattern; the function's own takes only a catch-all, a head there
        being refused (E314, #1896) and read as one, so its domain decides
        nothing.  Nor is a `Tuple` with no
        components, or a data type no declaration in reach says, as a
        scrutinee of one is not.
        """
        raw = base_type(ty)
        if isinstance(raw, PrimitiveType):
            return (patterns.Booleans() if raw.name == "Bool"
                    else patterns.Open())
        if isinstance(raw, AdtType):
            info = self._match_data_type(raw.name)
            if info is not None:
                return (self._declared_constructors(info, raw)
                        if self._takes_apart(info) else patterns.Open())
            if raw.name == "Tuple":
                if raw.type_args:
                    return patterns.Constructors(
                        (patterns.Constructor("Tuple", raw.type_args),))
            elif raw.name in _CONSTRUCTORLESS_BUILTIN_TYPES:
                return patterns.Open()
            return None
        if isinstance(raw, UnknownType) or (
                isinstance(raw, TypeVar) and after_error):
            return None
        return patterns.Open()

    def _declared_constructors(
        self, info: AdtInfo, ty: Type,
    ) -> patterns.Constructors[Type]:
        """*info*'s constructors in declaration order, each field at the
        type a value of *ty* gives it (`_constructor_fields`)."""
        return patterns.Constructors(tuple(
            patterns.Constructor(ci.name, self._constructor_fields(ci, ty))
            for ci in info.constructors.values()))

    @staticmethod
    def _constructor_fields(
        ci: ConstructorInfo, ty: Type | None,
    ) -> tuple[Type, ...]:
        """The types of *ci*'s fields in a value of type *ty*: the declared
        ones, each type parameter replaced by *ty*'s argument for it, a
        refinement of *ty* read as its base, since a refinement does not
        change which patterns match a value (§4.9.1).  The one reading of a
        constructor's fields, for the types a constructor pattern's
        sub-patterns are checked against and the values the coverage reading
        splits (#1697)."""
        fields = ci.field_types or ()
        ty = base_type(ty) if ty is not None else None
        if (isinstance(ty, AdtType) and ci.parent_type_params
                and ty.type_args):
            mapping = dict(zip(ci.parent_type_params, ty.type_args))
            fields = tuple(substitute(ft, mapping) for ft in fields)
        return fields

    # -----------------------------------------------------------------
    # Patterns
    # -----------------------------------------------------------------

    def _check_pattern(self, pat: ast.Pattern,
                       expected: Type | None) -> list[Binding]:
        """Check a pattern against an expected type, return bindings.

        The type the pattern matches, its scrutinee's or its field's, is
        recorded by the pattern's identity (#1525): code generation reads
        each sub-pattern's field at that type's width, a wildcard's and a
        literal's included, where it once read the field's width off the
        binder's spelling and had none for the others."""
        if (expected is not None and not isinstance(expected, UnknownType)
                and self.node_semantic_types is not None
                and pat.node_id is not None):
            self.node_semantic_types[pat.node_id] = expected
        # #1315/#1320: every form is first asked whether it can match the
        # scrutinee at all.  A binding pattern is the exception only in
        # WHERE the same rule runs: its type has to be resolved before it
        # can be compared, resolution reports its own diagnostics (E133,
        # …), and resolving twice would duplicate them — so
        # `_check_binding_pattern` applies the rule with the type it has
        # already resolved.
        if isinstance(pat, ast.BindingPattern):
            return self._check_binding_pattern(pat, expected)
        if self._check_pattern_scrutinee(pat, expected):
            # The head cannot match, so the scrutinee's type arguments say
            # nothing about this constructor's fields: check sub-patterns
            # without them rather than reporting a second mismatch derived
            # from a type this pattern never sees.
            expected = None
            self._refused_patterns[id(pat)] = pat
        if isinstance(pat, ast.ConstructorPattern):
            return self._check_ctor_pattern(pat, expected)
        if isinstance(pat, ast.NullaryPattern):
            return self._check_nullary_pattern(pat, expected)
        if isinstance(pat, ast.WildcardPattern):
            return []
        if isinstance(pat, ast.IntPattern):
            self._check_int_pattern_range(pat, expected)
            return []
        if isinstance(pat, ast.StringPattern):
            return []
        if isinstance(pat, ast.BoolPattern):
            return []
        return []  # pragma: no cover — exhaustive isinstance chain above

    def _check_int_pattern_range(
        self, pat: ast.IntPattern, expected: Type | None,
    ) -> None:
        """E149 for an integer literal pattern its scrutinee's type cannot
        hold: the range an integer literal has wherever it is written (spec
        §4.2), `@Byte`'s 0..255 over a `Byte` scrutinee and i64's over any
        other.  A pattern is written without a sign, so only the upper bound
        can be passed.  Past it, code generation compares the scrutinee with
        the literal's bits: `9223372036854775808` would match -2^63."""
        base = base_type(expected) if expected is not None else None
        if base == BYTE:
            if pat.value > _BYTE_MAX:
                self._literal_range_error(
                    pat,
                    f"Integer literal {pat.value} is out of range for "
                    f"@Byte; the range is 0..{_BYTE_MAX}.",
                    rationale=(
                        "A `@Byte` is an unsigned 8-bit integer, so no "
                        "value of the scrutinee equals a literal outside "
                        "0..255, and code generation compares at that "
                        "width."
                    ),
                    fix=("Use a pattern literal in 0..255, or match the "
                         "value at a wider type such as `@Int`."),
                    contextual=True,
                )
            return
        if pat.value > _I64_MAX:
            type_name = "@Nat" if base == NAT else "@Int"
            self._literal_range_error(
                pat,
                f"Integer literal {pat.value} is out of range for "
                f"{type_name} (i64); the maximum is {_I64_MAX}.",
                rationale=(
                    "`@Int` is a signed 64-bit integer and `@Nat` holds its "
                    "non-negative half, so no value of the scrutinee equals "
                    f"a literal above {_I64_MAX}, and code generation would "
                    "compare it with the literal's bits reinterpreted as a "
                    "negative i64."
                ),
                fix=(f"Use a pattern literal no greater than {_I64_MAX}, "
                     "or match the value with a binding pattern and a "
                     "comparison."),
                contextual=True,
            )

    # -----------------------------------------------------------------
    # Pattern / scrutinee agreement (#1315, #1320)
    # -----------------------------------------------------------------

    def _scrutinee_for_pattern(self, expected: Type | None) -> Type | None:
        """The type a pattern must be able to match, or None to skip.

        Skipped wherever the question is not decidable from what this
        checker knows:

        * no expected type — a sub-pattern of a `Tuple` whose arity the
          expected type does not supply;
        * an unresolved scrutinee (`UnknownType`), or a `Never` one;
        * a type variable a call left open, which the context fixes (the
          enclosing function's own is refused before this is asked,
          `_check_pattern_scrutinee`, #1896).  Only the HEAD has to be known:
          `Map<T, U>` from `map_new()` still decides every pattern whose
          answer depends on the head alone;
        * a named type the checker does not know — #1315's own
          distinction between "not registered" (an unresolved import's
          type: stay quiet, as the exhaustiveness pass does) and
          "registered as a constructor-less built-in" (`Array`, `Map`,
          `Set`, `Tuple`: rule on it).

        A refinement wrapper is stripped: `{ @Int | ... }` is matched by
        exactly the patterns `Int` is.
        """
        if expected is None:
            return None
        scrut = base_type(expected)  # refinements do not change matchability
        if isinstance(scrut, UnknownType) or yields_no_value(scrut):
            return None
        if isinstance(scrut, PrimitiveType):
            return scrut
        if isinstance(scrut, AdtType) and (
                scrut.name in self.env.data_types
                or scrut.name in _CONSTRUCTORLESS_BUILTIN_TYPES
                # #1513: a type this file does not import, whose own
                # declaration types the constructors a pattern names.
                or self._stranger_data_type(scrut.name) is not None):
            return scrut
        return None

    def _check_pattern_scrutinee(
        self, pat: ast.Pattern, expected: Type | None,
    ) -> bool:
        """Report E314 when *pat*, a constructor or a literal pattern,
        cannot match a value of *expected*.  A binding pattern matches every
        value: what it claims of the value is `_check_binding_pattern`'s.

        One rule over every pattern form (#1320), of which the
        constructor-over-a-container case (#1315) is the instance the
        containers make visible: `Array`, `Map` and `Set` are `AdtType`s
        with no entry in the constructor registry, so `Some(...)` over one
        cleared exhaustiveness ("unknown ADT, can't check") with nothing
        else to object.  A literal pattern had no comparison at all.

        A head over a value whose type is the enclosing function's own
        type variable is refused (#1896): the variable stands for every
        type its calls give it, so nothing says an `A` is an `Option`, and
        an instance at which the head matches reads the field at whatever
        type the instance gives it.

        Returns True when a mismatch was reported.
        """
        rigid = base_type(expected) if expected is not None else None
        if (isinstance(rigid, TypeVar)
                and not isinstance(pat, (ast.BindingPattern,
                                         ast.WildcardPattern))
                and self._rigid_variable(rigid) is not None):
            return self._rigid_head_mismatch(pat, rigid)
        scrut = self._scrutinee_for_pattern(expected)
        if scrut is None or isinstance(pat, ast.BindingPattern):
            return False

        if isinstance(pat, (ast.ConstructorPattern, ast.NullaryPattern)):
            got = (len(pat.sub_patterns)
                   if isinstance(pat, ast.ConstructorPattern) else None)
            misfit = self._head_misfit(pat.name, got, scrut)
            if misfit is None:
                return False
            if misfit.owner is not None:
                return self._pattern_mismatch(
                    pat, f"Pattern '{pat.name}'",
                    f"is a constructor of {misfit.owner}", scrut,
                )
            if misfit.components is not None:
                return self._pattern_mismatch(
                    pat, f"Pattern 'Tuple' with {got} sub-pattern(s)",
                    f"matches a tuple of {got} component(s)", scrut,
                    fix=f"Give the pattern one sub-pattern per component "
                        f"of the scrutinee's type ({misfit.components}), or "
                        f"match the scrutinee with a wildcard '_'.",
                )
            return self._pattern_mismatch(
                pat, "Pattern 'Tuple(...)'", "matches a tuple", scrut,
            )

        literal = _LITERAL_PATTERN_TYPES.get(type(pat))
        if literal is None:
            return False  # wildcard — matches every type
        lit_name, accepts = literal
        if any(types_equal(scrut, ok) for ok in accepts):
            return False
        return self._pattern_mismatch(
            pat, f"Pattern literal {_render_literal_pattern(pat)}",
            f"has type {lit_name}", scrut,
        )

    def _pattern_ctor_info(self, name: str) -> ConstructorInfo | None:
        """The constructor a pattern's head *name* denotes: the one in
        scope, or one of a type this file does not import, typed by its own
        declaration (#1513); None for a name that denotes none, and for a
        constructor of a declaration refused as E158, whose error is the
        one the program owes (#1497)."""
        ci = self.env.lookup_constructor(name)
        if ci is None and name not in self._refused_ctor_names:
            _candidates, ci = self._stranger_constructor(name)
        return ci

    def _head_misfit(
        self, name: str, positions: int | None, scrut: Type,
    ) -> _HeadMisfit | None:
        """Why the constructor head *name*, given *positions* sub-patterns
        (None for a nullary pattern), cannot take a value of *scrut*, a
        type `_scrutinee_for_pattern` decides; None where it can, and where
        the name denotes no constructor, which E320 and E322 report.

        The one rule a `match` arm's constructor pattern (#1315, #1320) and
        a destructuring `let`'s constructor (#1545) are held to.  `Tuple`
        takes a tuple of as many components as it has positions: the
        variadic Tuple carrier has no registry entry, so the E321
        field-count rule never sees it, and a head with another number
        bound the components it did name POSITIONALLY, whatever their
        types.  Any other constructor takes a value of its own data type,
        one of a type this file does not import included, so a constructor
        of another type cannot take this value here either."""
        if positions is not None and name == "Tuple":
            if isinstance(scrut, AdtType) and scrut.name == "Tuple":
                components = len(scrut.type_args)
                if not components or components == positions:
                    return None
                return _HeadMisfit(components=components)
            return _HeadMisfit()
        ci = self._pattern_ctor_info(name)
        if ci is None:
            return None
        if isinstance(scrut, AdtType) and scrut.name == ci.parent_type:
            return None
        owner = ci.parent_type
        if ci.parent_type_params:
            owner += f"<{', '.join(ci.parent_type_params)}>"
        return _HeadMisfit(owner=owner)

    def _rigid_head_mismatch(self, pat: ast.Pattern, scrut: TypeVar) -> bool:
        """E314 at a constructor or literal pattern over a value whose type
        is the enclosing function's own type variable *scrut* (#1896)."""
        matches = "matches a value of another type"
        if isinstance(pat, (ast.ConstructorPattern, ast.NullaryPattern)):
            subject = f"Pattern '{pat.name}'"
            if isinstance(pat, ast.ConstructorPattern) and pat.name == "Tuple":
                subject, matches = "Pattern 'Tuple(...)'", "matches a tuple"
            else:
                ci = self._pattern_ctor_info(pat.name)
                if ci is not None:
                    owner = ci.parent_type
                    if ci.parent_type_params:
                        owner += f"<{', '.join(ci.parent_type_params)}>"
                    matches = f"is a constructor of {owner}"
        else:
            subject = f"Pattern literal {_render_literal_pattern(pat)}"
            literal = _LITERAL_PATTERN_TYPES.get(type(pat))
            if literal is not None:
                matches = f"has type {literal[0]}"
        name = pretty_type(scrut)
        # The type parameter as the program writes it: its name (#1778).
        written = scrut.name
        return self._pattern_mismatch(
            pat, subject, matches, scrut,
            rationale=(
                f"{name} is a type parameter of the enclosing function, "
                f"which stands for every type its calls give it, so nothing "
                f"says a value of type {name} has this pattern's type; at an "
                f"instance where the pattern matched, the arm would read its "
                f"fields at whatever type that instance gives them."),
            fix=(f"Take the value at the type the pattern matches: give the "
                 f"function a parameter of that type in place of "
                 f"`@{written}`, or match the `{written}` value with a "
                 f"binding pattern `@{written}` or a wildcard '_'."),
        )

    def _pattern_mismatch(
        self, pat: ast.Pattern, subject: str, matches: str, scrut: Type,
        *, fix: str | None = None, rationale: str | None = None,
    ) -> bool:
        """Emit E314 for *pat* against the scrutinee type *scrut*."""
        # The fix writes the scrutinee's type as the program does (#1778).
        written = self._writes_as(scrut)
        alternatives = [f"a binding pattern '@{written}'" if written
                        else "a binding pattern of its type",
                        "a wildcard '_'"]
        if isinstance(scrut, AdtType):
            info = (self.env.data_types.get(scrut.name)
                    or self._stranger_data_type(scrut.name))
            if info is not None and self._takes_apart(info):
                ctors = ", ".join(sorted(info.constructors))
                alternatives.insert(0, f"a constructor of its type ({ctors})")
        shown = f"`{written}` scrutinee" if written else "scrutinee of this type"
        self._error(
            pat,
            f"{subject} {matches}, but the scrutinee has type "
            f"{pretty_inferred_type(scrut)}.",
            rationale=rationale or (
                "Every value reaching a match arm has the "
                "scrutinee's type, so a pattern of any other type "
                "can never be taken — the arm is dead code the "
                "backend has no way to lower."),
            fix=fix or (
                f"Match a {shown} with "
                f"{' or '.join(alternatives)}, or match a scrutinee this "
                f"pattern can take."
            ),
            spec_ref='Chapter 4, Section 4.9.1 "Patterns"',
            error_code="E314",
        )
        return True

    def _check_ctor_pattern(self, pat: ast.ConstructorPattern,
                            expected: Type | None) -> list[Binding]:
        """Check a constructor pattern."""
        # Tuple is variadic — derive field types from sub-pattern bindings
        if pat.name == "Tuple":
            return self._check_tuple_pattern(pat, expected)

        ci = self.env.lookup_constructor(pat.name)
        if ci is None and pat.name in self._refused_ctor_names:
            # #1497: a constructor of a declaration refused as E158.  Its
            # E158 is the one error the program owes, so the sub-patterns
            # bind quietly and nothing more is reported here.
            refused: list[Binding] = []
            for sub_pat in pat.sub_patterns:
                refused.extend(self._check_pattern(sub_pat, UnknownType()))
            return refused
        if ci is None:
            # #1513: a constructor of a type this file does not import is
            # resolved as a construction of it is — a warning naming the
            # import where the name denotes one declaration, which then
            # types the pattern's fields below.
            candidates, ci = self._stranger_constructor(pat.name)
            if ci is not None:
                message, fix = self._stranger_ctor_message(
                    pat.name, ci, candidates)
                self._error(
                    pat, message,
                    rationale=self._STRANGER_CTOR_RATIONALE,
                    fix=fix,
                    severity="warning",
                    spec_ref='Chapter 8, Section 8.5.4 '
                             '"Constructor Resolution"',
                    error_code="E320",
                )
        if ci is None:
            # An error (#1513): the arm names no constructor, so it has no
            # tag to test and cannot be compiled.
            self._error(
                pat,
                f"Unknown constructor '{pat.name}' in pattern.",
                rationale="A constructor pattern must name a constructor "
                          "declared by a data type in scope; no such "
                          "constructor is defined or imported, so the arm "
                          "cannot be compiled.",
                fix=self._unknown_ctor_fix(pat.name, candidates),
                spec_ref='Chapter 2, Section 2.4 '
                         '"Algebraic Data Types (ADTs)"',
                error_code="E320",
            )
            self._refused_patterns[id(pat)] = pat
            return []

        # Infer type args from expected type
        field_types = self._constructor_fields(ci, expected)
        if ci.parent_type_params and not (
                isinstance(base_type(expected), AdtType)
                if expected is not None else False):
            # No type of the value gives the constructor's own parameters
            # (an open variable, or a head already refused): its fields
            # hold no type of the enclosing function's, though a parameter
            # may share a name with one (#1896).
            unknown: dict[str, Type] = {
                p: UnknownType() for p in ci.parent_type_params}
            field_types = tuple(substitute(f, unknown) for f in field_types)

        if len(pat.sub_patterns) != len(field_types):
            self._error(
                pat,
                f"Constructor '{pat.name}' has {len(field_types)} field(s), "
                f"pattern has {len(pat.sub_patterns)} sub-pattern(s).",
                rationale="A constructor pattern must supply exactly one "
                          "sub-pattern per field of the constructor.",
                fix=f"Give '{pat.name}' exactly {len(field_types)} "
                    f"sub-pattern(s), one per field"
                    + (f": `{pat.name}({fields})`."
                       if (fields := self._field_patterns(field_types))
                       else "."),
                spec_ref='Chapter 4, Section 4.9.1 "Patterns"',
                error_code="E321",
            )
            return []

        bindings: list[Binding] = []
        for sub_pat, field_ty in zip(pat.sub_patterns, field_types):
            bindings.extend(self._check_pattern(sub_pat, field_ty))
        return bindings

    def _check_tuple_pattern(
        self, pat: ast.ConstructorPattern, expected: Type | None,
    ) -> list[Binding]:
        """Check a variadic Tuple constructor pattern."""
        if not pat.sub_patterns:  # pragma: no cover — parser rejects empty Tuple()
            self._error(
                pat,
                "Tuple pattern requires at least one field.",
                rationale="A tuple type has at least one component, so a "
                          "Tuple pattern must contain at least one "
                          "sub-pattern.",
                fix="Add one sub-pattern per tuple component, a binding "
                    "of its type or a wildcard '_'.",
                spec_ref='Chapter 2, Section 2.3.1 "Tuple Types"',
                error_code="E323",
            )
            return []
        # Derive field types from expected Tuple type if available, a
        # refinement of it read as its base (`_constructor_fields`).
        field_types: tuple[Type | None, ...] = (None,) * len(pat.sub_patterns)
        tuple_ty = base_type(expected) if expected is not None else None
        if (isinstance(tuple_ty, AdtType) and tuple_ty.name == "Tuple"
                and len(tuple_ty.type_args) == len(pat.sub_patterns)):
            field_types = tuple_ty.type_args
        bindings: list[Binding] = []
        for sub_pat, field_ty in zip(pat.sub_patterns, field_types):
            bindings.extend(self._check_pattern(sub_pat, field_ty))
        return bindings

    def _check_nullary_pattern(self, pat: ast.NullaryPattern,
                               expected: Type | None) -> list[Binding]:
        """Check a nullary constructor pattern."""
        ci = self.env.lookup_constructor(pat.name)
        if ci is None and pat.name in self._refused_ctor_names:
            return []  # #1497: see `_check_ctor_pattern`
        if ci is None:
            # #1513: see `_check_ctor_pattern`.
            candidates, ci = self._stranger_constructor(pat.name)
            if ci is not None:
                message, fix = self._stranger_ctor_message(
                    pat.name, ci, candidates)
                self._error(
                    pat, message,
                    rationale=self._STRANGER_CTOR_RATIONALE,
                    fix=fix,
                    severity="warning",
                    spec_ref='Chapter 8, Section 8.5.4 '
                             '"Constructor Resolution"',
                    error_code="E322",
                )
        if ci is None:
            # An error (#1513); see `_check_ctor_pattern`.
            self._error(
                pat,
                f"Unknown constructor '{pat.name}' in pattern.",
                rationale="A nullary pattern must name a no-field "
                          "constructor declared by a data type in scope; no "
                          "such constructor is defined or imported, so the "
                          "arm cannot be compiled.",
                fix=self._unknown_ctor_fix(pat.name, candidates),
                spec_ref='Chapter 2, Section 2.4 '
                         '"Algebraic Data Types (ADTs)"',
                error_code="E322",
            )
            self._refused_patterns[id(pat)] = pat
        return []

    def _check_binding_pattern(self, pat: ast.BindingPattern,
                               expected: Type | None) -> list[Binding]:
        """Check a binding pattern (@Type)."""
        self._check_refinement_predicates(pat.type_expr)  # #861
        resolved = self._resolve_type(pat.type_expr)
        # A binder matches every value, so the question a constructor's or
        # a literal's head is asked (can it match, #1315, #1320) is not its
        # question.  It binds the value at the type it writes, a claim the
        # value is held to as a `let`'s is (#1896): `is_subtype` from the
        # value's type to the written one, each variable a call left open
        # read as unknown and the function's own kept rigid.  A `@Nat` or a
        # refined binder over an `Int` holds (rules 3b and 7), the verifier
        # obligating it; a function type held inside is judged by rule 9,
        # its narrowing E190 and any other misfit E314.
        if (expected is not None and not is_unknown_like(expected)
                and not is_unknown_like(resolved)
                and not self._holds_at(expected, resolved)):
            if not self._refuse_unfit_function_value(
                    pat, self._read_open(expected), resolved,
                    "the binding pattern", "write the binding pattern at"):
                self._binder_mismatch(pat, resolved, expected)
        tname = self._type_expr_to_slot_name(pat.type_expr)
        return [Binding(tname, resolved, "match")]

    def _binder_mismatch(self, pat: ast.BindingPattern, bound: Type,
                         value: Type) -> None:
        """E314 at a binder whose written type the value's is not a subtype
        of (#1896), with the reason that holds of the pair."""
        rigid = self.env.type_params
        seen = self._read_open(value)
        if _holds_variable(bound, rigid) or _holds_variable(seen, rigid):
            why = ("A type parameter of the enclosing function stands for "
                   "every type its calls give it, so the arm's body must hold "
                   "for each: a binder claims the value has its type, and a "
                   "value of the scrutinee's type has it only at some of "
                   "them.")
        elif is_subtype(self._read_open(bound), seen, self.env.parts_at):
            why = ("A binder claims every value it binds has the type it "
                   "writes, and the body relies on that claim; a value of "
                   "the scrutinee's type need not have it, and no check at "
                   "run time can tell"
                   + (" (a function value may take other arguments, return "
                      "another type, or perform effects the binder's type "
                      "does not declare)." if holds_function(seen) else "."))
        else:
            why = None
        fix = None
        if _holds_open(seen, rigid):
            fix = self._open_variable_fix(seen, bound)
        elif holds_function(seen):
            # A slot names a function type through an alias, so the
            # scrutinee's type is given in prose.
            fix = ("Bind the value at the scrutinee's type, named by a type "
                   "alias, and declare the effects its functions perform "
                   "where they are applied; or match it with a wildcard '_'.")
        self._pattern_mismatch(
            pat, f"Binding pattern '@{pretty_type(bound)}'",
            f"binds a value of type {pretty_type(bound)}", seen,
            rationale=why, fix=fix)

    def _open_variable_fix(self, seen: Type, bound: Type) -> str:
        """E314's fix at a binder over a value whose type holds a variable
        the call left open where compiled behaviour depends on it, inside a
        function type or at a data type's behaviour position (#1896): no
        type a program writes names it, so the variable is fixed first, by
        a `let` at the type the binder needs, where the call is
        instantiated.  The alias is written as source (`written_type`),
        under a name nothing in the program declares; where the type has no
        written form, or no one type for each variable gives the binder's,
        the fix is prose."""
        prose = ("The scrutinee holds a function whose type variable the "
                 "call leaves open, which no binder can name: fix the "
                 "variable first, binding the scrutinee with a `let` at the "
                 "type this binder needs, named by a type alias, so the call "
                 "is instantiated at it, and match the `let`'s slot.")
        held = self._match_scrutinee
        found: dict[str, Type] = {}
        if (held is None or not _open_bindings(seen, bound, found)
                or not self._holds_at(substitute(seen, found), bound)):
            # No one type for each variable gives the binder's type: a
            # `let` at the instantiated type would leave the binder refused.
            return prose
        scrutinee, whole = held
        fixed = substitute(whole, found)
        # A variable left open has no written form, so it is prose too.
        written = written_type(fixed, self.env.type_params)
        if written is None:
            return prose
        taken = set(self.env.type_aliases) | set(self.env.data_types)
        name = next(n for n in ("Instance", *(f"Instance{i}" for i in range(
            2, 2 + len(taken)  # pragma: no mutate — equivalent: len(taken) + 1 names, so one is free before the bound
        ))) if n not in taken)
        # An alias names the enclosing function's own variables it holds
        # as its parameters, which the slot passes on.
        own = _rigid_named(fixed, self.env.type_params)
        if own:
            name += f"<{', '.join(own)}>"
        return ("The scrutinee holds a function whose type variable the "
                "call leaves open, which no binder can name: fix the "
                "variable first, so the call is instantiated at the type "
                f"this binder needs.  Declare "
                f"`type {name} = {written};`, bind the "
                f"scrutinee before the `match` with "
                f"`let @{name} = {format_expr_canonical(scrutinee)};`, "
                f"and match `@{name}.0`.")

    # -----------------------------------------------------------------
    # A destructuring let, held to its constructor pattern (#1545)
    # -----------------------------------------------------------------

    def _check_destructure(
        self, stmt: ast.LetDestruct, value_ty: Type | None,
        bindings: list[Type], *, after_error: bool,
    ) -> None:
        """Hold `let C<@T1, …, @Tn> = e;` to the rules its one-arm pattern
        `match e { C(@T1, …, @Tn) -> … }` is held to, read by the functions
        that decide them for the arm, and each binding to the rule a `let`
        binding is held to (#1545, spec §4.7.1).

        *value_ty* is the type `e` synthesizes without an expected type,
        and *bindings* the types the destructure writes: what it claims of
        the value, never the type the value is read at, so an `if` whose
        branches build `Tuple(1, 2)` is a `Tuple<Int, Int>` whatever the
        bindings say.

        The head names the value's shape by a constructor (`let MkBox<…>`)
        or by the value's type (`let Wrap<…>` over a `Wrap<Int>`, whose
        constructor is `W`; `let Tuple<…>`), by its name or a type alias of
        it, as the verifier reads it (`_destructure_ctor_name`); a type's
        name is read as the type where it is the value's, even where
        another type has a constructor of that name.  The first rule broken
        is the one reported:

        - the head names a constructor or a data type (E320);
        - where the value's type decides it (`_scrutinee_for_pattern`), the
          head is that type's: `Tuple` a tuple of as many components as
          there are bindings, a constructor one of the type's own
          (`_head_misfit`, E314), a type's name or alias the type itself
          (E314);
        - a data constructor has one binding per field, the fields read at
          the value's type arguments (`_constructor_fields`, E321);
        - the one arm covers the value's type (the coverage reading a
          `match` is given, `vera.patterns.missing_cases` over
          `_pattern_domain`): a type with another constructor is refused,
          a destructure having no arm for it (E311), and so is a type no
          constructor builds, a type parameter's among them (E313);
        - each component fits its binding by the judgement a call argument
          is held to its parameter by (`_fits`), on concrete types the
          plain `let`'s `is_subtype`, so a `@Nat` component widens into an
          `@Int` binding and an `@Int` one narrows into an `@Nat` or a
          refined binding, which the verifier obligates (E170, at the
          binding).

        A value typed `Unknown` is not judged, as a `match` over one is not
        (#1671): a diagnostic stands behind every `Unknown` (#1862)."""
        ty = value_ty if value_ty is not None else UnknownType()  # pragma: no mutate — equivalent: `_synth_expr` types an expression it refuses `Unknown` and returns no None (`_check_match` says the same of its scrutinee), so the fallback never runs
        base = base_type(ty)
        if isinstance(base, UnknownType):
            return
        name = stmt.constructor
        count = len(stmt.type_bindings)
        scrut = self._scrutinee_for_pattern(ty)
        # A type alias names the type it stands for (`type P = Pair;` and
        # `let P<…>`), so the rules read that type's name, `Tuple` for an
        # alias of a tuple type.  An alias that fixes type arguments is the
        # value's type only where the value fits it, as a `let @P` value
        # must; a generic alias, whose head supplies none, names its type
        # by the type's name.
        alias = self.env.type_aliases.get(name)
        if alias is not None and isinstance(scrut, AdtType):
            # A constructor of the value's type is read as that
            # constructor though an alias of another type has its name,
            # the mirror of a type's name beside another type's
            # constructor, as a `match` arm and the verifier read it.
            own_ctor = self._pattern_ctor_info(name)
            if own_ctor is not None and own_ctor.parent_type == scrut.name:
                alias = None
        target = (base_type(alias.resolved_type) if alias is not None
                  else None)
        # A data type's name is read as the type it denotes here, which is
        # typed by its identity (#1694); a constructor's name stays a name.
        declared = self.env.lookup_type(name)
        identity = declared.name if declared is not None else name
        head = target.name if isinstance(target, AdtType) else identity
        ci: ConstructorInfo | None = None
        # The data type the head names by its type name, the value's own
        # where `own` (its constructors then decide), another otherwise.
        named: AdtInfo | None = None
        own = False
        if alias is not None and scrut is not None:
            own = ((scrut.name == head
                    if isinstance(target, AdtType)
                    and isinstance(scrut, AdtType)
                    else target is not None and types_equal(target, scrut))
                   and (bool(alias.type_params)
                        or self._fits(ty, alias.resolved_type)))
        if head != "Tuple":
            if alias is None:
                ci = self._pattern_ctor_info(name)
                own = (isinstance(scrut, AdtType) and scrut.name == identity
                       and (ci is None or ci.parent_type != identity))
            if own:
                named = self._match_data_type(head)
            elif ci is None:
                named = self._match_data_type(head)
                if named is None and alias is None:
                    if name in self._refused_ctor_names:
                        return  # #1497: the declaration's E158 is it
                    candidates, _stranger = self._stranger_constructor(name)
                    self._error(
                        stmt,
                        f"Unknown constructor '{name}' in a destructuring "
                        f"let.",
                        rationale=(
                            "A destructuring let takes its value apart by "
                            "the constructor or the data type it names, "
                            "which must be the value's; no constructor or "
                            "data type of that name is defined or "
                            "imported."),
                        fix=(self._destructure_fix(ty)
                             or self._unknown_ctor_fix(name, candidates)),
                        spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                        error_code="E320",
                    )
                    return
            if named is not None:
                ctors = (list(named.constructors.values())
                         if self._takes_apart(named) else [])
                ci = ctors[0] if len(ctors) == 1 else None
        components: tuple[Type, ...] | None = None
        if scrut is not None:
            misfit: _HeadMisfit | None = None
            if not own and (alias is not None
                            or (named is not None and head != "Tuple")):
                misfit = _HeadMisfit(owner=head)
            elif head == "Tuple" or not own:
                misfit = self._head_misfit(head, count, scrut)
            if misfit is not None:
                shown = pretty_type(scrut)
                if alias is not None and not own:
                    message = (f"Destructuring let names the type alias "
                               f"'{name}', which stands for "
                               f"{pretty_type(alias.resolved_type)}, but the "
                               f"value has type {shown}.")
                elif named is not None and not own:
                    message = (f"Destructuring let names the type '{name}', "
                               f"but the value has type {shown}.")
                elif misfit.owner is not None:
                    message = (f"Destructuring let names '{name}', a "
                               f"constructor of {misfit.owner}, but the "
                               f"value has type {shown}.")
                elif misfit.components is not None:
                    message = (f"Destructuring let names a tuple of {count} "
                               f"component(s), but the value has type "
                               f"{shown}, a tuple of {misfit.components}.")
                else:
                    message = (f"Destructuring let names a tuple, but the "
                               f"value has type {shown}.")
                whole = (f"Bind the value whole with "
                         f"`let @{self._writes_as(scrut)} = …;`, "
                         f"or match it." if self._fix_writes(scrut)
                         else "Match the value, or destructure a value of "
                              "the type the head names.")
                self._error(
                    stmt, message,
                    rationale=(
                        "A destructuring let takes its value apart by the "
                        "constructor or the data type it names, so the head "
                        "must be the value's: `Tuple` for a tuple with one "
                        "component per binding, and otherwise the value's "
                        "data type or a constructor of it."),
                    fix=self._destructure_fix(ty) or whole,
                    spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                    error_code="E314",
                )
                return
            if isinstance(scrut, AdtType) and head == "Tuple":
                components = scrut.type_args
        if ci is not None:
            fields = self._constructor_fields(ci, ty)
            if len(fields) != count:
                who = (f"Constructor '{ci.name}'" if ci.name == name
                       else f"Constructor '{ci.name}' of '{name}'")
                self._error(
                    stmt,
                    f"{who} has {len(fields)} field(s), the destructuring "
                    f"let has {count} binding(s).",
                    rationale=(
                        "A destructuring let binds each field of the "
                        "constructor it takes its value apart by, so it "
                        "writes one binding per field."),
                    fix=(f"Write one binding per field of '{ci.name}': "
                         f"`{self._bindings_form(name, fields)}`."
                         if fields and self._fix_writes(*fields)
                         else f"Write one binding per field of "
                              f"'{ci.name}', {len(fields)} in all." if fields
                         else f"'{ci.name}' has no field to bind: bind the "
                              f"value whole with `let @{self._writes_as(ty)} = "
                              f"…;`." if self._fix_writes(ty)
                         else f"'{ci.name}' has no field to bind: bind the "
                              f"value whole with a plain `let`."),
                    spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                    error_code="E321",
                )
                return
            if scrut is not None:
                components = fields
        missing = patterns.missing_cases(
            [ast.ConstructorPattern(
                name=ci.name if ci is not None else head,
                sub_patterns=(ast.WildcardPattern(),) * count)],
            base, lambda t: self._pattern_domain(t, after_error=after_error))
        if missing:
            shown = pretty_inferred_type(ty)
            if missing == ("_",):
                built = ("a tuple" if head == "Tuple"
                         else f"a value of {ci.parent_type}, the type "
                              f"'{name}' builds" if ci is not None
                         else f"a value of '{name}'")
                # An index into an empty literal is typed `Unknown`: no
                # type to name.
                value = ("the value's type is not known"
                         if isinstance(base, UnknownType)
                         else f"the value has type {shown}")
                if not self._fix_writes(ty):
                    fix = (f"Bind the value whole with a plain `let`: "
                           f"'{name}' has no constructor to take it apart "
                           f"by." if own else f"Destructure {built}.")
                else:
                    whole_ty = self._writes_as(ty)
                    fix = (f"Bind the value whole with `let @{whole_ty} = "
                           f"…;`: '{name}' has no constructor to take it "
                           f"apart by." if own
                           else f"Destructure {built}, or bind this value "
                                f"whole with `let @{whole_ty} = …;`.")
                self._error(
                    stmt,
                    f"Destructuring let names '{name}', but {value}, which "
                    f"no constructor is known to build.",
                    rationale=(
                        "A destructuring let binds the fields of the "
                        "constructor that builds its value, so the value's "
                        "type must be a data type or a tuple type built by "
                        "that constructor: a value of a type parameter may "
                        "be of any type, and a type with no constructors "
                        "has no fields to bind."),
                    fix=fix,
                    spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                    error_code="E313",
                )
                return
            cases = ", ".join(missing)
            arms = [f"{self._uncovered_arm(m, base)} -> …" for m in missing]
            if ci is not None:
                written = ", ".join(
                    f"@{self._writes_as(b)}" if self._fix_writes(b) else "_"
                    for b in bindings)
                arms.insert(0, f"{ci.name}({written}) -> …")
                message = (f"Destructuring let names '{name}', but a value "
                           f"of type {shown} may also be {cases}.")
            else:
                message = (f"Destructuring let names the type '{name}', "
                           f"which has more than one constructor: {cases}.")
            self._error(
                stmt, message,
                rationale=(
                    "A destructuring let has one arm: it binds the fields "
                    "of one constructor and has none for another, so its "
                    "value's type must have that constructor alone.  A "
                    "value of a type with several constructors is taken "
                    "apart by a match, with an arm for each."),
                fix=(f"Match the value instead, with an arm for each "
                     f"constructor: `match … {{ {', '.join(arms)} }}`."),
                spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                error_code="E311",
            )
            return
        if components is None:
            return
        refused = False
        for index, (te, binding, component) in enumerate(
                zip(stmt.type_bindings, bindings, components)):
            if self._fits(component, binding):
                continue
            refused = True
            position = index + 1
            if self._refuse_unfit_function_value(
                    stmt.value, component, binding,
                    f"binding {position} of the destructuring let",
                    f"write binding {position} at", value_node=False):
                continue
            bind_text = self._writes_as(binding)
            wanted = (f"type {bind_text}" if bind_text is not None
                      else "the binding's type")
            self._error(
                te,
                f"Let binding expects {pretty_type(binding)}, component "
                f"{position} of the destructured value has type "
                f"{pretty_inferred_type(component)}.",
                rationale=(
                    "A destructuring let binds each component of its value "
                    "at the type written for it, so each component must be "
                    "a subtype of its binding's type, as a let binding's "
                    "value must be."),
                fix=(f"Write the binding as "
                     f"`@{self._writes_as(component)}`, the type of "
                     f"component {position}, or give the value a component "
                     f"of {wanted} there."
                     if self._fix_writes(component)
                     else f"Give the value a component of {wanted} there, "
                          f"or write the binding at the type of component "
                          f"{position}."),
                spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                error_code="E170",
            )
        if not refused:
            self._fit_destructured_whole(stmt, bindings, components)

    def _fit_destructured_whole(self, stmt: ast.LetDestruct,
                                bindings: Sequence[Type],
                                components: Sequence[Type]) -> None:
        """Hold the destructured value to its bindings once, whole (#1684).

        Each component fits its binding on its own (`_check_destructure`),
        but a type variable the value's type leaves open in two components
        takes one type, as at a call's argument: the bindings are fitted
        together, as the tuple of them, so `let Tuple<@Option<Int>,
        @Option<String>> = dup(None)` is refused where `dup`'s one `T`
        would be read as `Int` in one component and `String` in the other.
        The refusal is E170 at the binding where the variable meets its
        second type."""
        value = AdtType("Tuple", tuple(components))
        target = AdtType("Tuple", tuple(bindings))
        if self._fits(value, target):
            return
        failure = self._join_parts(value, target).failure
        if failure is None or failure.first is None or not failure.conflict:
            index = len(bindings) - 1
            self._error(
                stmt.type_bindings[index],
                f"Let binding expects {pretty_type(bindings[index])}, and "
                f"the destructured value does not have the bindings' types "
                f"together.",
                rationale=(
                    "A destructuring let binds every component of one value, "
                    "so the value's type must give the bindings their types "
                    "at once, each of its type variables one type."),
                fix="Write the bindings at the types the value's components "
                    "have together.",
                spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
                error_code="E170",
            )
            return
        first_path, first_given = failure.first
        path, given = failure.second
        first_at, at = first_path[0][2], path[0][2]
        name = _variable_name(failure.variable)
        literal = name == "?"
        subject = ("the element type of an empty literal" if literal
                   else f"the type variable {name}")
        def where(p: TypePath, component: int) -> str:
            inside = (f"{describe_position(p[1:])} in " if p[1:] else "")
            return f"{inside}component {component + 1}"

        wanted = substitute(components[at], {failure.variable: first_given})
        # The binding the fix writes is code the reader pastes, so its type
        # is written as the program writes it (#1778): a refinement with
        # its predicate, never the message form's `{@Int | ...}`.
        shown = (self._writes_as(wanted) if not contains_typevar(wanted)
                 else None)
        # An empty literal's element type is no variable a reader can name
        # (`?`): the fix says what it is in words.
        named = "the empty literal's element type" if literal else name
        self._error(
            stmt.type_bindings[at],
            f"Let binding expects {pretty_type(bindings[at])}, component "
            f"{at + 1} of the destructured value has type "
            f"{pretty_inferred_type(components[at])}: {subject} stands at "
            f"{where(first_path, first_at)} and at {where(path, at)}, where "
            f"the bindings give it {pretty_type(first_given)} and "
            f"{pretty_type(given)}, and a type variable takes one type.",
            rationale=(
                "A destructuring let binds every component of one value, and "
                "a type variable the value's type leaves open stands for one "
                "type, so the bindings must give it the same type at every "
                "position it holds."),
            fix=(f"Write binding {at + 1} as `@{shown}`, the "
                 f"type binding {first_at + 1} gives {named}."
                 if shown is not None
                 else f"Write binding {at + 1} so that it gives {named} "
                      + (f"`{given_shown}`, the type"
                         if (given_shown := self._writes_as(first_given))
                         else "the type")
                      + f" binding {first_at + 1} gives it, at "
                        f"{where(path, at)}."),
            spec_ref='Chapter 4, Section 4.7.1 "Tuple Destructuring"',
            error_code="E170",
        )

    def _handler_arity_fix(self, given: Sequence[ast.TypeExpr],
                           state: ast.HandlerState | None,
                           effect: str) -> str:
        """E337's fix: one type argument, the first one *given*, or the
        declared *state*'s type for a State handler written with none; with
        no type to take from the site, the sentence names none (#1763).

        The example is offered only for an argument E340 lowers as written
        (a type name, `cell_type_spelling_lowerable`): a type written inline
        draws E340 once the arity is right (PR 1859 review), so it gets the
        sentence, with the alias that names it, unless it names one of this
        function's type parameters, which an alias at the top of the file
        cannot."""
        te = (given[0] if given else
              state.type_expr if effect == "State" and state else None)
        sentence = (f"Write handle[{effect}<T>] with a single concrete type "
                    f"argument for T")
        if te is None:
            return sentence + "."
        if not cell_type_spelling_lowerable(te):
            if _names_any(te, self.env.type_params):
                return sentence + ", a type name."
            return (sentence + ", a type name: a type written inline is "
                    "named by a type alias first.")
        return (f"Write the handler with a single concrete type argument: "
                f"`handle[{effect}<{ast.format_type(te)}>]`.")

    def _field_patterns(self, field_types: Sequence[Type]) -> str | None:
        """One binding pattern per field, each at its field's type as the
        program writes it (#1763); ``None`` where a type is not one the
        program writes, or there is no field."""
        written = [self._writes_as(t) for t in field_types]
        if not written or any(w is None for w in written):
            return None
        return ", ".join(f"@{w}" for w in written)

    def _fresh_type_name(self, stem: str) -> str:
        """*stem*, or *stem* with the first number that makes it, a type
        name nothing in scope declares: a fix's new alias (#1763).  A type
        parameter in scope is taken too: inside its `forall` the name is
        the parameter, not the alias (PR 1859 review)."""
        taken = (set(self.env.data_types) | set(self.env.type_aliases)
                 | set(self.env.type_params))
        name, n = stem, 1
        while name in taken:
            n += 1
            name = f"{stem}{n}"
        return name

    def _condition_fix(self, cond: ast.Expr, ty: Type) -> str:
        """E300's fix: the condition compared with zero where it is
        numeric (:meth:`_nonzero_test`), computed from the site (#1763),
        or the instruction with no example."""
        test = self._nonzero_test(cond, ty)
        if test is None:
            return ("Replace the condition with a Bool-typed expression, "
                    "such as a comparison of the value with a bound.")
        return (f"Replace the condition with a Bool-typed expression, such "
                f"as a comparison with zero: `{format_expr_canonical(test)}`.")

    def _branch_fix(self, then_ty: Type, else_ty: Type) -> str:
        """E301's fix: one branch converted to the other's type, the else
        branch's or, where that one has a position no program writes
        (``fn(? -> ?)``, #1763), the then branch's; each written as the
        program writes it, and named in prose where neither can be."""
        shown = self._writes_as(else_ty) or self._writes_as(then_ty)
        target = (f"`{shown}`" if shown is not None
                  else "the other branch's type")
        return (f"Make both branches produce the same type: convert one "
                f"branch to {target} (or both to a common type), so then "
                f"and else agree.")

    def _arm_fix(self, result_type: Type) -> str:
        """E302's fix, as :meth:`_branch_fix` writes E301's."""
        shown = self._writes_as(result_type)
        target = (f"`{shown}`" if shown is not None
                  else "the previous arms' type")
        return (f"Make this arm produce {target} to match the other arms "
                f"(or change every arm to a common type).")

    def _fix_writes(self, *types: Type) -> bool:
        """Whether a fix may write each of *types* as code
        (:meth:`_writes_as`).  An inference variable left open (`T$1`,
        shown as `?`) and another function's type variable are in no
        program as written, so code that wrote one would not apply (PR
        #1721 review); the fix says it in prose.  A refinement is written
        with its predicate (#1778)."""
        return all(self._writes_as(ty) is not None for ty in types)

    def _bindings_form(self, name: str, types: tuple[Type, ...]) -> str:
        """A destructure's head binding *types* by constructor *name*, as
        written: `Pair<@Int, @String>`.  Each of *types* is one
        :meth:`_fix_writes` writes."""
        return (f"{name}<"
                f"{', '.join(f'@{self._writes_as(t)}' for t in types)}>")

    def _destructure_fix(self, ty: Type) -> str | None:
        """The fix that destructures a value of *ty* by its own
        constructor: a tuple's `Tuple` over its components, or the one
        constructor of a data type that has one with a field, written out
        where `_fix_writes` can write its types and named otherwise; None
        for any other type."""
        base = base_type(ty)
        if not isinstance(base, AdtType):
            return None
        if base.name == "Tuple":
            if not base.type_args:
                return None
            ctor, fields = "Tuple", base.type_args
        else:
            info = self._match_data_type(base.name)
            if (info is None or len(info.constructors) != 1
                    or not self._takes_apart(info)):
                return None
            (ci,) = info.constructors.values()
            ctor, fields = ci.name, self._constructor_fields(ci, ty)
            if not fields:
                return None
        if self._fix_writes(*fields):
            return (f"Destructure the value by its type's constructor: "
                    f"`{self._bindings_form(ctor, fields)}`.")
        return (f"Destructure the value by its type's constructor, "
                f"'{ctor}', with one binding per component.")

    def _uncovered_arm(self, case: str, ty: Type) -> str:
        """The pattern an arm for the uncovered constructor *case* of *ty*
        is written with: its name, and a wildcard for each field."""
        info = (self._match_data_type(ty.name)
                if isinstance(ty, AdtType) else None)
        ci = info.constructors.get(case) if info is not None else None
        if ci is None or not ci.field_types:
            return case
        return f"{case}({', '.join('_' for _ in ci.field_types)})"

    # -----------------------------------------------------------------
    # Handlers
    # -----------------------------------------------------------------

    def _refuse_clause_param(self, clause: ast.HandlerClause,
                             param_te: ast.TypeExpr, op_ty: Type,
                             written: Type) -> None:
        """A handler clause's parameter written at a type the operation's
        value is not a subtype of (#1896): E190 where it fits only by a
        narrowing inside a function type, else E342.  The reporter is
        handed the parameter's type expression, which is no value: it
        prints no rewrite of it and no wrapper around it, so *value_node*
        is left at its default."""
        if self._refuse_unfit_function_value(
                param_te, op_ty, written,
                f"the parameter of the '{clause.op_name}' clause",
                f"write the parameter at the type '{clause.op_name}' takes"):
            return
        # A slot names a function type through an alias, so its type is
        # given in prose.
        shown = (None if isinstance(base_type(op_ty), FunctionType)
                 else self._writes_as(op_ty))
        self._error(
            param_te,
            f"Handler clause '{clause.op_name}' binds its parameter at type "
            f"{pretty_type(written)}, but the operation is performed with a "
            f"value of type {pretty_inferred_type(op_ty)}.",
            rationale=(
                "A clause parameter binds the value the operation is "
                "performed with, at the type the clause writes, so that "
                "value's type must be a subtype of it, as a let binding's "
                "value must be.  A narrower `@Nat` or refined parameter over "
                "an `Int` is checked where it binds; no other type holds a "
                "value of the operation's."),
            fix=(f"Write the parameter as `@{shown}`, the type "
                 f"'{clause.op_name}' takes, and bind the value at another "
                 f"type with a `let` in the clause body where it fits there."
                 if shown is not None else
                 f"Write the parameter at the type '{clause.op_name}' takes, "
                 f"and bind the value at another type with a `let` in the "
                 f"clause body where it fits there."),
            spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
            error_code="E342",
        )

    def _check_handle(self, expr: ast.HandleExpr, *,
                      expected: Type | None = None) -> Type | None:
        """Type-check a handler expression.  An `Exn` handler's value is
        its handled body's or a clause's, so each is checked against the
        type the handler is expected at, as an `if`'s branches are
        (#1812)."""
        # Resolve the handled effect
        effect_inst = self._resolve_effect_ref(expr.effect)
        if effect_inst is None:  # pragma: no cover — parser always produces EffectRef
            return UnknownType()

        eff_info = self.env.lookup_effect(effect_inst.name)
        if (eff_info is None
                and effect_inst.name in self._refused_import_names):
            return UnknownType()  # the import's E192 is it (#2050)
        if eff_info is None:
            self._error(
                expr.effect,
                f"Unknown effect '{effect_inst.name}' in handler.",
                rationale="A handler must name an effect that has been "
                          "declared with an 'effect' declaration.",
                fix=f"Declare '{effect_inst.name}' with an effect "
                    f"declaration (effect {effect_inst.name} {{ op ...; }}) "
                    f"or handle an effect that is in scope.",
                spec_ref='Chapter 7, Section 7.5 "Effect Handlers"',
                error_code="E330",
            )
            return UnknownType()

        # #1202 adversarial round (F4): the parameterized BUILTIN effects
        # take exactly one type argument — `handle[State<Int, Nat>]` and
        # bare `handle[State]` previously sailed through check (the zip
        # below truncates; a missing arg leaked an unresolved TypeVar into
        # downstream diagnostics) and died at codegen with E602/E121.
        # Check-green ⇒ compilable: reject the arity here.  User-declared
        # effects are untouched (their arity is their declaration's).
        if (effect_inst.name in ("State", "Exn")
                and isinstance(expr.effect, ast.EffectRef)
                and len(expr.effect.type_args or []) != 1):
            got = len(expr.effect.type_args or [])
            self._error(
                expr.effect,
                f"handle[{effect_inst.name}] requires exactly one type "
                f"argument (got {got}).",
                rationale=f"The builtin {effect_inst.name} effect is "
                          f"parameterized by exactly one type — "
                          f"{effect_inst.name}<T> — which types its "
                          f"operations and, for State, the handler's "
                          f"state cell.",
                fix=self._handler_arity_fix(
                    expr.effect.type_args or (), expr.state,
                    effect_inst.name),
                spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
                error_code="E337",
            )
            return UnknownType()

        # `vera.lowering` rules 1 and 2: a handler code generation lowers is
        # for State or Exn (#1597), over a cell or payload it can hold
        # (#1512).  Refused here, where the handler is written; the handler
        # is still checked, so its other diagnostics are reported too.
        if not handler_lowerable(effect_inst.name):
            self._refuse_handler_effect(expr, effect_inst.name)
        elif (isinstance(expr.effect, ast.EffectRef)
              and expr.effect.type_args and effect_inst.type_args):
            # State and Exn take exactly one type argument (E337 above).
            self._check_cell_lowerable(
                expr.effect.type_args[0], effect_inst.name,
                effect_inst.type_args[0], handler=True)

        # Build type mapping for effect type params
        mapping: dict[str, Type] = {}
        if eff_info.type_params and effect_inst.type_args:
            mapping = dict(zip(eff_info.type_params, effect_inst.type_args))

        # The refinements the handled effect's type arguments carry (#861).
        self._check_effect_refinements(expr.effect)

        # #2112: a State cell has no default, so its handler writes the
        # first value.  No other effect a handler lowers for holds a cell.
        if (effect_inst.name == "State" and expr.state is None
                and isinstance(expr.effect, ast.EffectRef)
                and expr.effect.type_args):
            cell = ast.format_type(expr.effect.type_args[0])
            self._error(
                expr.effect,
                f"handle[State<{cell}>] gives its cell no first value.",
                rationale="A State<T> cell has no default value, for any T: "
                          "the handler writes its first one, before the "
                          "handled body reads the cell.",
                fix=f"Give the first value after the effect:\n\n"
                    f"  {ast.state_handler_head(expr.effect.type_args[0])}"
                    f" {{ ... }} in {{ ... }}\n\n"
                    f"The state is then in scope in the clauses as "
                    f"`@{cell}.0`, so an index of a clause's own parameter, "
                    f"or of an outer binding, of that type goes up by one.",
                spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
                error_code="E343",
            )

        # Check handler state
        state_type: Type | None = None
        # The state's type as the handler writes it, for a fix (#1778).
        state_written = ""
        if expr.state:
            self._check_refinement_predicates(expr.state.type_expr)  # #861
            state_type = self._resolve_type(expr.state.type_expr)
            state_written = ast.format_type(expr.state.type_expr)
            # #993: synth WITH the declared state type as expected — a bare
            # nullary constructor init (`@Option<Int> = None`) mints a fresh
            # ctor var without it, and the #971 bidirectional fill needs the
            # expected type to adopt the declared type arguments.
            init_type = self._synth_expr(
                expr.state.init_expr, expected=state_type)
            if init_type and not isinstance(init_type, UnknownType):  # pragma: no mutate — equivalent: `_synth_expr` returns a type, never None, and an `UnknownType` init is a subtype of every state type, so `or` enters a branch that reports nothing; with `or` here every cell of the instrument passes
                if (not is_subtype(init_type, state_type, self.env.parts_at)
                        and not self._refuse_unfit_function_value(
                            expr.state.init_expr, init_type, state_type,
                            "the handler's state type",
                            "declare the handler's state at")):
                    self._error(
                        expr.state.init_expr,
                        f"Handler state initial value has type "
                        f"{pretty_inferred_type(init_type)}, expected "
                        f"{pretty_type(state_type)}.",
                        rationale="A handler's initial state value must have "
                                  "the declared handler state type.",
                        fix=f"Provide an initial value of the declared "
                            f"state type, "
                            f"`{state_written}`.",
                        spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
                        error_code="E331",
                    )

            # #1206: for the builtin State effect the declared state IS the
            # State<T> cell — obligations and codegen guards key off T
            # (#1203), so a divergent declared type is documentation that
            # lies about what the cell holds.  Structural equality of the
            # RESOLVED types is the test (`is_subtype` is deliberately
            # blind here: Int <: Nat both ways by rule 3b, and refinements
            # erase to their bases by rules 5–7): aliases of T are equal
            # after resolution and stay accepted; Int-for-Nat and
            # refinement-decorated declarations are rejected.  TypeVar
            # anywhere on either side defers to instantiation (the E128
            # lesson: a generic shape whose instantiations are fine must
            # not die at the generic site).
            if (effect_inst.name == "State"
                    and isinstance(expr.effect, ast.EffectRef)
                    and expr.effect.type_args
                    and len(expr.effect.type_args) == 1
                    and state_type is not None
                    and not isinstance(state_type, UnknownType)):
                cell_type = self._resolve_type(expr.effect.type_args[0])
                if (not isinstance(cell_type, UnknownType)
                        and not contains_typevar(cell_type)
                        and not contains_typevar(state_type)
                        and not state_cell_decl_equal(
                            cell_type, state_type)):
                    self._error(
                        expr.state.type_expr,
                        f"Handler state is declared "
                        f"@{pretty_type(state_type)} but the handled "
                        f"effect's cell type is "
                        f"State<{pretty_type(cell_type)}>.",
                        rationale="For the builtin State effect the "
                                  "handler state declaration IS the "
                                  "State<T> cell: verification "
                                  "obligations and runtime guards key "
                                  "off T, so a divergent declared type "
                                  "is documentation that lies about "
                                  "what the cell holds.",
                        # The cell's type as the handler writes it, so an
                        # alias stays the name it is (#1778).
                        fix=f"Declare the state as "
                            f"`{ast.format_type_expr(expr.effect.type_args[0])}`"
                            f", the type the State<T> argument names (an "
                            f"alias that resolves to it is fine).  A "
                            f"refinement belongs in that argument, named "
                            f"by a type alias: an inline refinement "
                            f"literal there is not compilable.",
                        spec_ref='Chapter 7, Section 7.5.1 '
                                 '"Handler Syntax"',
                        error_code="E336",
                    )

        # #1679: the handler's cell as resolved here, by the handler's
        # identity, which `vera.typed.judge` reads at each instance of the
        # generic a cell typed by a type parameter is written in.
        if (self.handler_cells is not None and expr.node_id is not None
                and effect_inst.name in ("State", "Exn")
                and len(effect_inst.type_args) == 1):
            from vera.typed import HandlerCell
            self.handler_cells[expr.node_id] = HandlerCell(
                effect_inst.name, effect_inst.type_args[0],
                state_type if effect_inst.name == "State" else None)

        # Compute handler state canonical type name (for with-clause checks)
        state_tname_outer: str | None = None
        if state_type and expr.state:
            state_tname_outer = self._type_expr_to_slot_name(
                expr.state.type_expr)

        # #973 hint hygiene: while checking CLAUSES, no enclosing handled
        # body's state-type hint may apply — clauses legitimately bind state
        # as a slot, so a failed resolution there is an ordinary E130 (bad
        # index), not a "use get(())" case.  A nested handle expression is
        # checked mid-body-walk, so the outer body's hint is masked here and
        # restored before this handler's own body check below.
        saved_body_hints = self._handler_body_state_tnames
        self._handler_body_state_tnames = []

        # Check handler clauses.  An `Exn` clause's value is a value of the
        # handler (the clause runs in place of the rest of the body), so its
        # type joins the body's below (#1794); a `State` clause resumes, and
        # its body's type is `resume`'s `Unit`.
        first_clauses: dict[str, ast.HandlerClause] = {}
        clause_types: list[tuple[ast.HandlerClause, Type]] = []
        for clause in expr.clauses:
            # #1433: a handler is a namespace of clauses, one per operation.
            # Two clauses for one operation compiled to a handler that ran
            # the LATER one whenever the body performed it — a choice made by
            # clause order, which the program does not state.  The surplus
            # is refused, and its body not checked.
            first_clause = first_clauses.setdefault(clause.op_name, clause)
            if first_clause is not clause:
                self._report_duplicate_name(
                    clause, noun="handler clause", name=clause.op_name,
                    scope="this handler", first=first_clause,
                    fix=(
                        f"Delete this clause, or merge the two into the one "
                        f"clause for '{clause.op_name}': each operation has "
                        f"exactly one clause in a handler."
                    ),
                )
                # Refused like a surplus declaration, so the call graph
                # reads none of its calls either (#1492).
                self._refused_decl_ids.add(id(clause))
                continue
            # #1731: a clause naming an operation in the library's reserved
            # namespace, which no effect a program declares can hold.
            if self._refuse_library_name(clause, clause.op_name, "operation",
                                         declared=False):
                self._refused_decl_ids.add(id(clause))
                continue
            op_info = eff_info.operations.get(clause.op_name)
            if op_info is None:
                self._error(
                    clause if hasattr(clause, 'span') else expr,
                    f"Effect '{eff_info.name}' has no operation "
                    f"'{clause.op_name}'.",
                    rationale="Each handler clause must implement an "
                              "operation declared by the handled effect.",
                    fix=f"Rename the clause to one of '{eff_info.name}'s "
                        f"declared operations "
                        f"({', '.join(sorted(eff_info.operations)) or 'none'})"
                        f", or add 'op {clause.op_name}(...)' to the effect "
                        f"declaration.",
                    spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
                    error_code="E332",
                )
                continue

            self.env.push_scope()
            # Bind operation parameters
            op_param_types = tuple(
                substitute(p, mapping) for p in op_info.param_types)
            for param_te, param_ty in zip(clause.params, op_param_types):
                self._check_refinement_predicates(param_te)  # #861
                # A clause parameter is a binder (#1896): the slot takes the
                # type the clause writes, and the value the operation is
                # performed with is held to it as a `let`'s value is.  A
                # `@Nat` or a refined parameter over an `Int` holds, guarded
                # where it binds (spec §11.2.1); a type no value of the
                # operation's has is refused.
                written = self._resolve_type(param_te)
                bound_ty = param_ty
                if not is_unknown_like(written):
                    bound_ty = written
                    if (not is_unknown_like(param_ty)
                            and not self._holds_at(param_ty, written)):
                        self._refuse_clause_param(
                            clause, param_te, param_ty, written)
                tname = self._type_expr_to_slot_name(param_te)
                self.env.bind(tname, bound_ty, "handler")

            # Bind handler state if present
            if state_type:
                state_tname = self._type_expr_to_slot_name(
                    expr.state.type_expr) if expr.state else "?"
                self.env.bind(state_tname, state_type, "handler")

            # Bind resume — takes the operation's return type, returns Unit.
            # resume is only available inside handler clause bodies.
            op_return_type = substitute(op_info.return_type, mapping)
            saved_resume = self.env.functions.get("resume")
            self.env.functions["resume"] = FunctionInfo(
                name="resume",
                forall_vars=None,
                param_types=(op_return_type,),
                return_type=UNIT,
                effect=PureEffectRow(),
            )

            # #1812: an `Exn` clause's value is the handler's, so it is
            # checked against the type the handler is expected at, as an
            # `if`'s branches are.
            clause_type = self._synth_expr(
                clause.body,
                expected=expected if effect_inst.name == "Exn" else None,  # pragma: no mutate (equivalent: a State clause's body ends in `resume(..)` (E340), typed `Unit` by its non-generic signature above, so an expected type reaches no argument and records nothing; measured, #1812)
            )
            if effect_inst.name == "Exn" and clause_type is not None:
                clause_types.append((clause, clause_type))
            if effect_inst.name == "State":
                self._check_state_clause_lowerable(clause)

            # Type-check with clause (state update) if present
            if clause.state_update is not None:
                upd_te, upd_expr = clause.state_update
                self._check_refinement_predicates(upd_te)  # #861
                if state_type is None:
                    self._error(
                        clause,
                        "Handler clause has 'with' state update but "
                        "handler has no state declaration.",
                        rationale="A 'with' state update may only appear in a "
                                  "handler that declares state to update.",
                        fix="Declare the handler's state, its type and "
                            "initial value in parentheses after the "
                            "handled effect, or remove the 'with' clause "
                            "from this operation.",
                        spec_ref='Chapter 7, Section 7.5.2 '
                                 '"Handler Semantics"',
                        error_code="E333",
                    )
                else:
                    # #1489: resolved for its diagnostics, as the clause
                    # parameters above are — only rendered, an unknown name
                    # drew nothing but the E334 mismatch below.
                    self._resolve_type(upd_te)
                    upd_slot = self._type_expr_to_slot_name(upd_te)
                    if upd_slot != state_tname_outer:
                        self._error(
                            clause,
                            f"State update type '{upd_slot}' does not "
                            f"match handler state type "
                            f"'{state_tname_outer}'.",
                            rationale="A 'with' state update must target the "
                                      "handler's declared state type.",
                            fix=f"Update the declared state type instead: "
                                f"with `"
                                f"@{state_written}"
                                f"` = <expr>.",
                            spec_ref='Chapter 7, Section 7.5.2 '
                                     '"Handler Semantics"',
                            error_code="E334",
                        )
                    # Synth WITH the declared state type as expected —
                    # the same #993 bidirectional threading the state
                    # INIT got: without it a byte-width literal
                    # (`with @Byte = 77`) synthesized as Nat and E335'd
                    # while the identical literal was accepted at init,
                    # put arguments, and resume values (round-3 review:
                    # the coercion inconsistency made codegen's
                    # with-update Byte arm unreachable from check-green
                    # source).
                    upd_type = self._synth_expr(
                        upd_expr, expected=state_type)
                    if (upd_type and state_type
                            and not isinstance(upd_type, UnknownType)
                            and not is_subtype(upd_type, state_type, self.env.parts_at)
                            and not self._refuse_unfit_function_value(
                                upd_expr, upd_type, state_type,
                                "the handler's state type",
                                "declare the handler's state at")):
                        self._error(
                            upd_expr,
                            f"State update expression has type "
                            f"{pretty_inferred_type(upd_type)}, expected "
                            f"{pretty_type(state_type)}.",
                            rationale="The value assigned by a 'with' state "
                                      "update must have the handler's declared "
                                      "state type.",
                            fix=f"Make the update expression evaluate to "
                                f"the declared state type, `"
                                f"{state_written}`: "
                                f"convert it, or use a value of that type.",
                            spec_ref='Chapter 7, Section 7.5.2 '
                                     '"Handler Semantics"',
                            error_code="E335",
                        )

            # Restore previous resume binding (if any)
            if saved_resume is not None:
                self.env.functions["resume"] = saved_resume
            else:
                del self.env.functions["resume"]

            self.env.pop_scope()

        self._handler_body_state_tnames = saved_body_hints

        # Check handler body — temporarily add handled effect to context
        # so effect operations resolve correctly inside the body
        saved_effect = self.env.current_effect_row
        saved_effect_order = self.env.current_effect_order
        saved_ops = self._effect_ops_used

        # Add the handled effect to the current effect row
        handler_effects = frozenset({effect_inst})
        if isinstance(self.env.current_effect_row, ConcreteEffectRow):
            handler_effects = handler_effects | self.env.current_effect_row.effects
            self.env.current_effect_row = ConcreteEffectRow(
                handler_effects, self.env.current_effect_row.row_var)
        else:
            self.env.current_effect_row = ConcreteEffectRow(handler_effects)
        # #1215: this handler goes to the FRONT of the resolution order, so a
        # bare op name declared both by this effect and by something already
        # in the row binds THIS one inside the body — the innermost handler
        # governs, exactly as `_effect_type_mapping` resolves an op's type
        # arguments against the innermost enclosing handler (§7.5.2).  The
        # rest of the order is preserved, so the enclosing handlers and then
        # the function's declared row follow in their own order.  Note the
        # CLAUSE bodies are checked above, outside this scope: a bare op in a
        # clause body resolves against the ENCLOSING context, not this
        # handler (§7.5.2, the rule codegen mirrors for #1211).
        self.env.current_effect_order = (
            effect_inst,
            *(e for e in saved_effect_order if e != effect_inst),
        )

        # Track ops used inside handler body separately (they're discharged)
        self._effect_ops_used = set()

        # #973: the handled body does NOT get a state slot.  State is reached
        # only through the typed get(())/put(...) operations — spec §7.5 scopes
        # state to handler CLAUSES, and both backends agree (codegen routes
        # state through the cell's global and gives the body no local; the
        # verifier consumes no body-scope state ref).  Binding state here
        # implied a scope the backends never provide, so a body @T.n slot read
        # passed check + verify then crashed compile with a dangling-slot E699.
        # Instead of binding, record the state's type name so a failed slot
        # resolution of that type inside the body carries a get(()) hint.
        pushed_state_hint = False
        if state_type and expr.state and state_tname_outer is not None:
            self._handler_body_state_tnames.append(state_tname_outer)
            pushed_state_hint = True

        # #1148: mark this effect handled while the body is checked, so a bare
        # op call to it in the body is accepted (codegen rewrites it to the
        # handler clause).  A bare op call to a non-State/Exn effect NOT in this
        # stack is E217 (the bare-call path in calls.py), because codegen cannot
        # route it to the host.
        self._handled_effects.append(effect_inst.name)
        self._handled_effect_insts.append(effect_inst)
        body_type = self._synth_expr(expr.body, expected=expected)
        self._handled_effect_insts.pop()
        self._handled_effects.pop()

        if pushed_state_hint:
            self._handler_body_state_tnames.pop()

        # Restore — the handler discharges its effect
        self.env.current_effect_row = saved_effect
        self.env.current_effect_order = saved_effect_order
        self._effect_ops_used = saved_ops

        return self._join_exn_clauses(
            expr, body_type, clause_types, expected)

    def _join_exn_clauses(
        self, expr: ast.HandleExpr, body_type: Type | None,
        clause_types: list[tuple[ast.HandlerClause, Type]],
        expected: Type | None,
    ) -> Type | None:
        """The type of an `Exn` handler: the join of its handled body's type
        and each `throw` clause body's, as an `if` joins its branches
        (#1794).  A body that always throws is `Never`, so the handler has
        its clause's type; a clause that re-throws is `Never`, so it has the
        body's.  A clause whose value no position of the body's type
        reconciles is refused at the clause (E341): read at the body's type,
        a clause's `Some(5)` became a `Result`'s `Err(5)`."""
        joined = body_type
        # The arms the handler's value is one of, each at its own type: the
        # judgement of what they share reads them all.
        arms: list[tuple[ast.Expr | None, Type]] = []
        if body_type is not None:
            arms.append((expr.body, body_type))
        for clause, clause_type in clause_types:
            arms.append((clause.body, clause_type))
            # The structure (each open position's filling) is the join's;
            # the facts are what the arms share (`_value_join`).  A clause
            # that re-throws (`Never`) or that the check refused states
            # nothing, and the join leaves the body's type; a body that
            # always throws gives the clause's.
            if joined is None or yields_no_value(joined):
                joined = clause_type
            elif (merged := self._join_either(clause_type, joined)) is not None:
                joined = self._value_join(merged, arms, expected=expected)
            else:
                self._error(
                    clause.body,
                    f"The '{clause.op_name}' clause's value has type "
                    f"{pretty_inferred_type(clause_type)}, but the handler's "
                    f"value is {pretty_inferred_type(joined)}.",
                    rationale=("An Exn handler's value is its handled body's, "
                               "or, when the body throws, the clause's: the two "
                               "are one value, so they have one type, as the "
                               "branches of an if do."),
                    fix=self._exn_clause_fix(clause, joined),
                    spec_ref='Chapter 7, Section 7.5.2 "Handler Semantics"',
                    error_code="E341",
                )
        return joined

    def _exn_clause_fix(self, clause: ast.HandlerClause, ty: Type) -> str:
        """E341's fix: the clause's value replaced by a value of the
        handler's type *ty*, where one can be written without context."""
        shown = self._writes_as(ty)
        # The type as written, in apposition; none where it is not one a
        # program writes (an open `?`).
        wanted = f", `{shown}`" if shown is not None else ""
        written = span_text(self.source, clause.body.span)
        example = self._example_value(ty)
        if written is None or example is None:
            return (f"Make the clause's value the handled body's "
                    f"type{wanted}, or give the handled body the clause's "
                    f"type.")
        if written.lstrip().startswith("{"):
            example = "{ " + example + " }"
        return (f"Make the clause's value the handled body's type{wanted}: "
                f"replace '{written}' with '{example}', or give the handled "
                f"body the clause's type.")

    def _example_value(self, ty: Type) -> str | None:
        """A value of *ty* written with no context, or None: a primitive's
        zero, `None`, `Ok` of an example, `[]`, a `Tuple` of examples, a
        data type's nullary constructor.  None for a refined type, at any
        depth a `Result` or `Tuple` example reaches: its base's example need
        not satisfy the predicate (`0` is no `{ @Int | @Int.0 > 0 }`; PR
        1859 review)."""
        if isinstance(ty, RefinedType):
            return None
        if isinstance(ty, PrimitiveType):
            return {"Int": "0", "Nat": "0", "Bool": "false", "String": '""',
                    "Float64": "0.0", "Unit": "()"}.get(ty.name)
        if not isinstance(ty, AdtType):
            return None
        if ty.name == "Option":
            return "None"
        if ty.name == "Array":
            return "[]"
        if ty.name == "Result" and ty.type_args:
            inner = self._example_value(ty.type_args[0])
            return None if inner is None else f"Ok({inner})"
        if ty.name == "Tuple" and ty.type_args:
            parts = [self._example_value(a) for a in ty.type_args]
            if any(part is None for part in parts):
                return None
            return f"Tuple({', '.join(part for part in parts if part)})"
        info = self.env.data_types.get(ty.name)
        if info is not None:
            for name, ctor in info.constructors.items():
                if not ctor.field_types:
                    return name
        return None

    # -----------------------------------------------------------------
    # `vera.lowering` rules 1, 2 and 2b at a handler (E340)
    # -----------------------------------------------------------------

    def _refuse_handler_effect(
        self, expr: ast.HandleExpr, effect: str,
    ) -> None:
        """E340: a handler for an effect code generation does not lower
        (rule 1, #1597)."""
        if effect in builtin_effect_names():
            why = (f"{effect}'s operations are implemented by the host, "
                   f"which a handler cannot stand in for")
            fix = (
                f"Remove the handler and perform the {effect} operations "
                f"directly, where the host implements them.  To substitute "
                f"for one, write the substitute as a function and call it "
                f"in place of the operation — for a mock of Http.get, a "
                f"function that returns Ok(\"mock\").  Only "
                f"handle[State<T>] and handle[Exn<E>] are lowered."
            )
        else:
            why = (f"'{effect}' is a user-declared effect, and nothing "
                   f"implements its operations")
            fix = (
                "Keep the state the handler would hold in a "
                "handle[State<T>], or its failure in a handle[Exn<E>], or "
                "pass each operation in as a function value — "
                "type Op = fn(Unit -> Int) effects(pure); then a parameter "
                "@Op, called as apply_fn(@Op.0, ()).  Only "
                "handle[State<T>] and handle[Exn<E>] are lowered."
            )
        self._error(
            expr,
            f"Code generation cannot lower a handler for {effect}: only "
            f"handle[State<T>] and handle[Exn<E>] are lowered.",
            rationale=(
                "A handler resumes the handled body from its clauses, which "
                "needs each operation's continuation.  Code generation builds "
                "that for State<T>, through a global of the module, and for "
                "Exn<E>, through WebAssembly exception handling, and for no "
                f"other effect: {why}."
            ),
            fix=fix,
            spec_ref='Chapter 7, Section 7.5 "Effect Handlers"',
            error_code="E340",
        )

    def _check_row_cells(
        self, row: ast.EffectRow, order: tuple[EffectInstance, ...],
    ) -> None:
        """Rule 2 over a declared row: each ``State<T>`` / ``Exn<E>`` entry,
        whose cell code generation registers from the row (E607 / E612
        before #1512).  *order* is the row's resolved instances in source
        order, effect row variables left out, as
        ``_resolve_effect_row_ordered`` builds them."""
        if not isinstance(row, ast.EffectSet):
            return
        instances = iter(order)
        for ref in row.effects:
            if (isinstance(ref, ast.EffectRef)
                    and ref.name in self.env.type_params):
                continue  # an effect row variable resolves to no instance
            inst = next(instances, None)
            if inst is None:
                return
            if (isinstance(ref, ast.EffectRef) and ref.name in ("State", "Exn")
                    and ref.type_args and len(ref.type_args) == 1
                    and len(inst.type_args) == 1):
                self._check_cell_lowerable(
                    ref.type_args[0], ref.name, inst.type_args[0],
                    handler=False)

    def _check_cell_lowerable(
        self, te: ast.TypeExpr, effect: str, cell: Type, *, handler: bool,
    ) -> None:
        """E340: a State cell or Exn payload code generation does not lower
        (rule 2, #1512) — a pair-represented cell, a type with no
        representation, and in a handler an inline refinement — where *te*
        writes it, in a handler or a declared row.

        The type is shown as written, so the fix's wrapper is code to paste:
        a resolved refinement renders with its predicate elided."""
        shown = format_type_canonical(te)
        if handler and not cell_type_spelling_lowerable(te):
            # The description names the shape written, and the fix aliases
            # the site's own type argument (#1763).
            shape = ("an inline refinement"
                     if isinstance(te, ast.RefinementType)
                     else "an inline function type"
                     if isinstance(te, ast.FnType) else "not a type name")
            alias = self._fresh_type_name("Cell" if effect == "State"
                                          else "Thrown")
            state = (f", with the state declared `@{alias}`"
                     if effect == "State" else "")
            self._error(
                te,
                f"Code generation cannot lower a handler whose {effect} "
                f"type argument is {shape}: a handler's cell is keyed by a "
                f"type name.",
                rationale=(
                    "A handle[State<T>] cell, or a handle[Exn<E>] tag, is "
                    "named after the type its argument names, and a type "
                    "written inline names none.  The same type under a "
                    "type alias is a name, and is lowered."
                ),
                # An alias is declared at the top of the file, where the
                # enclosing function's type parameters are not in scope: a
                # type argument that names one gets the sentence alone.
                fix=(
                    f"Name the type with an alias and handle that: "
                    f"`type {alias} = {shown};`, then "
                    f"`handle[{effect}<{alias}>]`{state}."
                    if not _names_any(te, self.env.type_params) else
                    "Name the type with a type alias and handle that; the "
                    "alias is declared at the top of the file, so a type "
                    "parameter of this function is not in scope there."
                ),
                spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
                error_code="E340",
            )
            return
        if effect == "State" and not state_cell_type_lowerable(cell):
            if is_pair_represented(cell):
                what = ("its value is a (ptr, len) pair, and a cell holds "
                        "one word")
                box, ctor = (("Text", "T") if shown == "String"
                             else ("Wrapped", "W"))
                fix = (
                    f"Wrap the value in a one-constructor data type and use "
                    f"that as the cell: private data {box} "
                    f"{{ {ctor}({shown}) }} and State<{box}>, writing "
                    f"{ctor}(...) into the cell and matching {ctor}(@{shown}) "
                    f"to read the value back."
                )
            else:
                what = f"{shown} has no runtime representation to store"
                fix = (
                    f"Remove the State<{shown}> cell, or keep a value in it: "
                    f"State<Bool>, or a one-constructor data type such as "
                    f"private data Mark {{ Marked }}."
                )
            self._error(
                te,
                f"Code generation cannot lower a State<{shown}> cell: "
                f"{what}.",
                rationale=(
                    "A State<T> cell is one global of the module, which holds "
                    "one word, so a cell whose value is a (ptr, len) pair — "
                    "String, Array<T> — or has no representation — Unit, "
                    "Never — cannot be stored.  "
                    "Scalar, compound, data and Map cells are lowered."
                ),
                fix=fix,
                spec_ref=('Chapter 7, Section 7.3 "Effect Rows" and '
                          'Chapter 7, Section 7.5.1 "Handler Syntax"'),
                error_code="E340",
            )
        elif effect == "Exn" and not exn_payload_type_lowerable(cell):
            self._error(
                te,
                f"Code generation cannot lower an Exn<{shown}> payload: "
                f"{shown} has no runtime representation to throw.",
                rationale=(
                    "An Exn<E> payload is thrown as a WebAssembly tag's "
                    "parameters, so a payload type with no representation — "
                    "Unit, Never — has nothing to throw."
                ),
                fix=(
                    "Throw a value: Exn<Bool>, or a one-constructor data "
                    "type such as private data Failure { Failed }, thrown "
                    "as throw(Failed)."
                ),
                spec_ref=('Chapter 7, Section 7.3 "Effect Rows" and '
                          'Chapter 7, Section 7.5.1 "Handler Syntax"'),
                error_code="E340",
            )

    def _check_state_clause_lowerable(
        self, clause: ast.HandlerClause,
    ) -> None:
        """E340: a State handler clause code generation cannot inline
        (rule 2b): its body must end in exactly one resume, and its 'with'
        update hold none."""
        refusal = state_clause_refusal(clause)
        if refusal is None:
            return
        if refusal == CLAUSE_RESUME_IN_WITH:
            description = (
                f"Code generation cannot lower this '{clause.op_name}' "
                f"clause: its 'with' update contains resume(...), which has "
                f"no effect there.")
            fix = (
                "Keep the 'with' expression free of resume(...): the clause "
                "body's tail resume(...) is the one continuation.")
        else:
            description = (
                f"Code generation cannot lower this '{clause.op_name}' "
                f"clause: a State clause's body ends in exactly one "
                f"resume(...), and contains no other.")
            fix = (
                "End the body in a single resume(...), and branch inside "
                "its argument rather than around it: "
                "resume(if @Int.0 > 0 then { 1 } else { 2 }).")
        self._error(
            clause,
            description,
            rationale=(
                "Code generation inlines a State clause at each operation "
                "that reaches it, and the clause's resume(v) becomes that "
                "operation's result there, so a clause resumes exactly once, "
                "as its last step.  A resume in each arm of an if or a match "
                "puts a value on a branch typed Unit, and a missing or "
                "repeated one leaves the operation's result wrong."
            ),
            fix=fix,
            spec_ref='Chapter 7, Section 7.5.2 "Handler Semantics"',
            error_code="E340",
        )

    # -----------------------------------------------------------------
    # #1233: a clause-body State operation code generation cannot lower
    # -----------------------------------------------------------------

    def _check_clause_op_addressing(self, decl: ast.FnDecl) -> None:
        """Refuse a handler-clause State operation codegen cannot lower (E339).

        A bare ``get``/``put`` — or ``State.get``/``State.put`` — written in
        a handler clause body is an operation of the ENCLOSING context
        (spec §7.5.2), and code generation lowers it by inlining the
        clause at each operation that reaches it.  Two shapes cannot be
        lowered, and each used to pass check and verify and then skip the
        function at compile (E602, and its callers after it, E620):

        * **The cell is shadowed** (#1233).  A family's global holds only
          its INNERMOST cell, so when a handler of the
          operation's own family was entered between its cell and the point
          where the clause is inlined — ``handle[State<Int>]`` nested in
          ``handle[State<Int>]``, a ``handle[State<Int>]`` in a function
          declaring ``effects(<State<Int>>)``, or deeper, through another
          clause's inlining — the operation would read or write the wrong
          cell.
        * **The re-entry is too deep.**  Each outward re-entry inlines one
          more clause, so the emitted code is exponential in the depth;
          code generation stops at ``STATE_CLAUSE_INLINE_DEPTH_CAP``.

        The walk here decides EXACTLY what code generation's gate decides
        (``_reject_unaddressable_clause_op`` and the depth check in
        ``_translate_state_clause_op``, vera/wasm/calls_handlers.py), over
        the same state: the families of the cells pushed so far, the index
        from which they shadow the scope an operation resolves in, and the
        declaration-time scope a clause is inlined under.  It walks what
        code generation walks — a clause body only where an operation
        inlines it, a lambda body with no cells (a lifted closure has
        none).  The gate stays in code generation as the backstop, and the
        two are held together by a differential
        (``tests/test_check_implies_compile.py``).

        A generic template's cells are named by their type parameters, and
        the shadowing judgement is `vera.lowering.shadowing_cell` (rule 5):
        a cell whose type mentions a type parameter may be the family of any
        cell its type unifies with (#1522), so an operation that some
        instantiation would shadow is refused here, conservatively, at the
        template.  The contracts are walked as well as the body: code
        generation lowers a runtime-checked contract like the body.
        """
        roots: list[object] = [decl.body]
        roots.extend(contract_exprs(decl.contracts))
        if not any(isinstance(node, ast.HandleExpr)
                   for root_node in roots
                   for node in _descendants(root_node)):
            return
        walk = _ClauseWalk([], {})
        root = self._row_op_scope(decl.effect)
        for root_node in roots:
            self._clause_op_walk(root_node, root, (), 0, walk)
        seen: set[int] = set()
        for node, why, cell, shadow in walk.refused:
            if id(node) in seen:
                continue
            seen.add(id(node))
            name = getattr(node, "name", "get")
            # About the call, after the checking: a piped operation's is
            # placed at its stage (`_placement`).
            with self._about_the_call(node):
                if why == "shadowed" and shadow is not None and (
                        shadow.family != cell.family):
                    shadow_base = (pretty_type(shadow.type)
                                   if shadow.type is not None
                                   else shadow.family)
                    at = instantiation_text(cell.type, shadow.type)
                    self._error(
                        node,
                        f"This '{name}' in a handler clause body cannot reach "
                        f"its State<{cell.base}> cell at an instantiation "
                        f"that makes the enclosing State<{shadow_base}> "
                        f"handler's cell the same family: at {at}, that "
                        f"handler shadows it.",
                        rationale=(
                            "An operation written in a handler clause body is "
                            "the ENCLOSING context's (spec §7.5.2), so it "
                            "reaches a State<" + cell.base + "> cell outside "
                            "this handler.  Code generation lowers it where "
                            "the clause is inlined, where get and put reach "
                            "only the innermost cell of one State type.  A "
                            "cell named by a type parameter is that "
                            "family at the instantiations that bind it so — "
                            "here " + at + " — and the checker does not hold "
                            "the instantiations a program makes, so the "
                            "operation is refused for all of them."
                        ),
                        fix=(
                            "Nest handlers whose cells cannot coincide (a "
                            "concrete State type, distinct from every cell "
                            "around it), or move the operation out of this "
                            "clause " + _where_the_cell_is_reached(cell) + "."
                        ),
                        spec_ref='Chapter 7, Section 7.5.2 "Handler Semantics"',
                        error_code="E339",
                    )
                elif why == "shadowed":
                    self._error(
                        node,
                        f"This '{name}' in a handler clause body cannot reach "
                        f"its State<{cell.base}> cell: an enclosing "
                        f"State<{cell.base}> handler shadows it.",
                        rationale=(
                            "An operation written in a handler clause body is "
                            "the ENCLOSING context's (spec §7.5.2), so it reaches "
                            "a State<" + cell.base + "> cell outside this "
                            "handler.  Code generation lowers it where the "
                            "clause is inlined, where get and put reach only "
                            "the innermost cell of one State type — here a "
                            "State<" + cell.base + "> cell nested inside the "
                            "one the operation means.  Outward cell addressing "
                            "is not implemented yet (#1233)."
                        ),
                        fix=(
                            "Nest handlers over different State types, move "
                            "the operation into the handled body, or override "
                            "this handler's own state with 'with @T = ...' on "
                            "the clause instead of performing the operation."
                        ),
                        spec_ref='Chapter 7, Section 7.5.2 "Handler Semantics"',
                        error_code="E339",
                    )
                else:
                    self._error(
                        node,
                        f"This '{name}' re-enters enclosing handler clauses "
                        f"more than {STATE_CLAUSE_INLINE_DEPTH_CAP} levels "
                        f"deep.",
                        rationale=(
                            "A State operation in a clause body is the "
                            "enclosing handler's (spec §7.5.2), so lowering it "
                            "inlines that handler's clause, whose own "
                            "operations inline the next one out.  The emitted "
                            "code grows exponentially with that depth, and "
                            "code generation stops at "
                            f"{STATE_CLAUSE_INLINE_DEPTH_CAP} levels."
                        ),
                        fix=(
                            "Reduce the handler nesting, or move the clause-body "
                            "operations into the handled bodies."
                        ),
                        spec_ref='Chapter 7, Section 7.5.2 "Handler Semantics"',
                        error_code="E339",
                    )

    def _clause_cell(
        self, te: ast.TypeExpr,
        clauses: Mapping[str, ast.HandlerClause], scope: _OpScope | None,
    ) -> _ClauseCell:
        """The cell ``State<te>`` names, as code generation keys it."""
        env = self._naming_env()
        fallback = family_fallback_name(te)
        return _ClauseCell(
            family=naming.family_name(te, env, fallback),
            base=naming.family_base_name(te, env, fallback),
            clauses=clauses,
            scope=scope,
            # Resolved again for the type: `_check_handle` reported whatever
            # resolving it reports, and an exact repeat collapses (`_error`).
            type=self._resolve_type(te),
            written=type_expr_slot_name(te) or fallback,
        )

    def _row_op_scope(self, row: ast.EffectRow) -> _OpScope:
        """The cells a declared row gives ``get``/``put``: its first
        ``State<T>`` in SOURCE order (spec §7.4), which is how code
        generation seeds its registries (vera/codegen/functions.py)."""
        cells: dict[str, _ClauseCell] = {}
        if isinstance(row, ast.EffectSet):
            for eff in row.effects:
                if (isinstance(eff, ast.EffectRef) and eff.name == "State"
                        and eff.type_args and len(eff.type_args) == 1
                        and type_expr_slot_name(eff.type_args[0])):
                    cell = self._clause_cell(eff.type_args[0], {}, None)
                    for op in _STATE_OPS:
                        cells.setdefault(op, cell)
        return _OpScope(cells, 0)

    def _clause_op_walk(
        self, node: object, scope: _OpScope, pushed: tuple[Cell, ...],
        depth: int, walk: _ClauseWalk,
    ) -> None:
        """Walk *node* as code generation emits it (see
        :meth:`_check_clause_op_addressing`)."""
        if isinstance(node, (ast.TypeExpr, ast.AssumeExpr)):
            # A type is not emitted, and neither is an `assume`: it is the
            # verifier's axiom and a no-op at run time, so an operation
            # inside one is never lowered.
            return
        if isinstance(node, ast.AnonFn):
            # A lifted closure is compiled with no State cells at all.
            self._clause_op_walk(node.body, _OpScope({}, 0), (), 0, walk)
            return
        if isinstance(node, ast.HandleExpr):
            self._clause_op_walk_handle(node, scope, pushed, depth, walk)
            return
        op = (self._state_op_name(node)
              if isinstance(node, (ast.FnCall, ast.QualifiedCall)) else None)
        if op is not None and isinstance(node, (ast.FnCall,
                                                 ast.QualifiedCall)):
            for arg in node.args:
                self._clause_op_walk(arg, scope, pushed, depth, walk)
            cell = scope.cells.get(op)
            if cell is None:
                return
            shadow = shadowing_cell(
                cell.identity, pushed[scope.addressable_from:])
            if shadow is not None:
                walk.refused.append((node, "shadowed", cell, shadow))
                return
            clause = cell.clauses.get(op)
            if clause is None or cell.scope is None:
                return
            if depth >= STATE_CLAUSE_INLINE_DEPTH_CAP:
                walk.refused.append((node, "depth", cell, None))
                return
            key = (id(clause), id(cell.scope), pushed, depth + 1)
            if key in walk.inlined:
                return
            walk.inlined[key] = (clause, cell.scope)
            # The clause is inlined HERE: its body resolves in the handler's
            # declaration scope, under the cells pushed at this point.
            self._clause_op_walk(clause.body, cell.scope, pushed, depth + 1,
                                 walk)
            if clause.state_update is not None:
                self._clause_op_walk(clause.state_update[1], cell.scope,
                                     pushed, depth + 1, walk)
            return
        if isinstance(node, ast.Node):
            for f in dataclasses.fields(node):
                self._clause_op_walk(getattr(node, f.name), scope, pushed,
                                     depth, walk)
        elif isinstance(node, (tuple, list)):
            for item in node:
                self._clause_op_walk(item, scope, pushed, depth, walk)

    def _clause_op_walk_handle(
        self, node: ast.HandleExpr, scope: _OpScope, pushed: tuple[Cell, ...],
        depth: int, walk: _ClauseWalk,
    ) -> None:
        """A ``handle`` expression, as code generation lowers it."""
        eff = node.effect
        if node.state is not None:
            # The init belongs to the ENCLOSING scope: evaluated before the
            # cell is pushed.
            self._clause_op_walk(node.state.init_expr, scope, pushed, depth,
                                 walk)
        if (isinstance(eff, ast.EffectRef) and eff.name == "State"
                and eff.type_args and len(eff.type_args) == 1):
            te = eff.type_args[0]
            if not isinstance(te, ast.NamedType):
                # Code generation refuses this handle outright (an inline
                # refinement as the cell type, spec §7.5.1).
                return
            cell = self._clause_cell(
                te, {c.op_name: c for c in node.clauses}, scope)
            body_scope = _OpScope(
                {**scope.cells, **{op: cell for op in _STATE_OPS}},
                len(pushed) + 1,
            )
            # Clause bodies are NOT walked here: code generation emits one
            # only where an operation inlines it.
            self._clause_op_walk(node.body, body_scope,
                                 (*pushed, cell.identity), depth, walk)
            return
        if isinstance(eff, ast.EffectRef) and eff.name == "Exn":
            # An Exn clause is compiled once, at the handle, in the scope the
            # handle is written in; `throw` reaches no State cell.
            for clause in node.clauses:
                self._clause_op_walk(clause.body, scope, pushed, depth, walk)
            self._clause_op_walk(node.body, scope, pushed, depth, walk)
        # Any other handler is refused at check (E340, `vera.lowering` rule
        # 1), so code generation never lowers it.

    def _state_op_name(
        self, node: ast.FnCall | ast.QualifiedCall,
    ) -> str | None:
        """``get``/``put`` when *node* performs that State operation."""
        if (isinstance(node, ast.QualifiedCall) and node.qualifier == "State"
                and node.name in _STATE_OPS):
            return node.name
        if (isinstance(node, ast.FnCall) and node.name in _STATE_OPS
                and self._bound_function(node) is None):
            return node.name
        return None


def _where_the_cell_is_reached(cell: _ClauseCell) -> str:
    """Where an operation reaches *cell* with no handler between, for E339's
    type-parameter fix: the handled body of the handler that pushes the
    cell, outside the handlers nested in it, or, for a cell the declared row
    gives, the function body outside every handler.  Named, because "the
    handled body" reads as the inner handler's too, where the operation
    reaches the inner cell (PR #1687 review)."""
    if cell.scope is None:
        return (f"into the function body, outside every handler, where it "
                f"reaches the State<{cell.written}> cell the function's "
                f"effects declare")
    return (f"into the handled body of the handle[State<{cell.written}>] "
            f"whose cell it reaches, outside the handlers nested in it")


def _descendants(node: object) -> list[object]:
    """Every AST node under *node* (iterative, types excluded)."""
    out: list[object] = []
    stack: list[object] = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, ast.TypeExpr):
            continue
        if isinstance(cur, ast.Node):
            out.append(cur)
            stack.extend(getattr(cur, f.name)
                         for f in dataclasses.fields(cur))
        elif isinstance(cur, (tuple, list)):
            stack.extend(cur)
    return out
