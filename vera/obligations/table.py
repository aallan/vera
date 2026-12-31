"""The obligation table (#1695, ROADMAP Stage 27): every obligation site of a
typed program, listed once, which the verifier discharges and code
generation guards.

Built by :func:`build` after :func:`vera.typed.build` and before
:func:`vera.verifier.verify` and :func:`vera.codegen.compile`, with neither
Z3 nor WASM.  A row is one obligation at one node of the typed program:
its kind (:data:`vera.obligations.core.ObligationKind`), the place
inside the value it is about (``path``), the function it belongs to, the
type it holds the value to, whether a runtime check can be emitted for it
and, where none can, why (``guard``), and where the check is evaluated
(``evaluation``): in the body, at the callee's entry, at the measure's entry
evaluation, at one self tail call's re-evaluation, or inside one guard's
lowering of a refinement predicate.

What lists a row is read from the typed program alone (the Stage 27 design
note, § 2):

* **contracts**: each ``requires``, ``ensures`` and ``decreases`` clause, a
  ``call_pre`` at each call of a user function with a non-trivial
  ``requires`` (one per clause) and at each call of a built-in with a
  declared domain, and an ``assert``;
* **partial operations**: ``/`` and ``%``, a signed ``/`` whose quotient
  can leave the range (``INT_MIN / -1``, #1598), a ``@Nat`` subtraction,
  ``Int`` and ``Nat`` ``+ - *``, ``abs``, an index, the float conversions
  and renderings;
* **narrowings**, from the requirement each node is held to: the component
  an enclosing construction handed it, else the target the checker
  recorded, at the head and at every component path;
* **binders**: a match binder, a sub-pattern binder, a destructure
  component, a handler clause binder, the ``State`` writes, a closure's
  parameters and return;
* **boundaries**: a refined parameter's entry check as a row of the callee,
  the same for a closure's parameters and for a return.

Nothing inside an ``assume`` is a row (#1582).

Whether a row can be guarded is decided here once, from lowering's facts,
and the reason is the row's (design note § 3); code generation emits a
check for every row whose guard is :data:`CHECK` and for no other node
(:meth:`vera.wasm.context.WasmContext._record_check` takes the row).  A
row whose check is another row's — a ``call_pre`` answered by the callee's
``requires`` check, a call argument's narrowing answered by the callee's
entry check, a composite walk's further positions answered by the walk's
first — names that row in ``answered_by`` and emits no check of its own.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Any, TYPE_CHECKING

from vera import ast, binding, carriers, fold, naming, narrowing
from vera.builtin_domains import (
    builtin_domain_names,
    call_name,
    operation_domains,
)
from vera.lowering import quantifier_predicate_refusals, tail_resume_arg
from vera.obligations.core import ObligationKind, expr_text_for
from vera.prelude import library_operations
from vera.tail_position import compute_tail_call_sites, self_tail_calls
from vera.types import (
    FLOAT64,
    INT,
    NAT,
    AdtType,
    FunctionType,
    PrimitiveType,
    RefinedType,
    Type,
    base_type,
    contains_typevar,
    pretty_type,
    yields_no_value,
)

if TYPE_CHECKING:
    from collections.abc import Callable, Iterator

    from vera.typed import TypedProgram


@dataclass(frozen=True)
class Guard:
    """Whether code generation emits a runtime check for a row, and why not
    when it does not."""

    check: bool
    reason: str = ""


CHECK = Guard(True)
TRIVIAL = Guard(False, "the clause is trivially true")


def unguarded(reason: str) -> Guard:
    """A row no check can be emitted for, and why."""
    return Guard(False, reason)


# The reasons, each the fact of lowering it is read from (design note § 3).
REASON_PAIR_ENSURES = (
    "an ensures over a String or Array result is not lowered")
REASON_QUANTIFIER = (
    "a quantified predicate the lowering refuses: only one parameter of "
    "Int or Nat to Bool is lowered")
REASON_EXN_DECREASES = (
    "a decreases on an Exn row has no chain guard: a throw unwinds past "
    "the restore")
REASON_MEASURE_NOT_SLOT = (
    "a measure component that is not a slot of a concrete data type cannot "
    "be ranked")
REASON_MEASURE_NOT_RANKABLE = (
    "a measure component of a parameterised or non-rankable data type "
    "cannot be ranked")
REASON_NESTED_REFINEMENT = "a refinement over a refinement has no guard"
REASON_ERASED_BASE = "a refinement over an erased base has no value to check"
REASON_FUNCTION_BASE = "a refinement over a function type has no binder to check"
REASON_TUPLE_UNDECOMPOSED = (
    "a tuple component is decomposed only at a function's or a closure's "
    "entry, a return and an apply_fn argument")
REASON_BELOW_BINDER = (
    "a binder checks its component's head, not a refinement below it")
REASON_UNWRITTEN = (
    "the check has no written type to bind: the refinement is written over "
    "a generic declaration's type parameter, or nowhere")
REASON_NON_SCALAR_STORE = (
    "a construction store guards only a scalar-based refinement")
REASON_INSIDE_PAYLOAD = (
    "a refinement inside a constructor payload or below a carrier element "
    "is decomposed by no boundary")
REASON_ELEMENT_BELOW_TUPLE = (
    "an element below a tuple component is decomposed by no boundary")
REASON_COMPOSITE_ELEMENT = (
    "a pair-shaped or composite element refinement is not checked by the "
    "element loop")
REASON_NOT_REFINED = "the type is no refinement"
REASON_STRING_SLICE = "string_slice clamps its @Nat argument"
REASON_UNEVALUATED = "inside a clause no check evaluates"
REASON_CLAUSE_NOT_INLINED = (
    "the handler clause is inlined at no operation call, so it never runs")

#: The built-ins whose call is a float conversion with a domain (one
#: ``float_to_int_domain`` row at the call).
FLOAT_CONVERSIONS = frozenset({"float_to_int", "floor", "ceil", "round"})
#: The built-ins whose ``@Nat`` formal takes no guard (#475: `string_slice`
#: clamps).
NAT_ARG_UNGUARDED_BUILTINS = frozenset({"string_slice"})
#: The scalar bases an element loop checks a refinement over.
_ELEMENT_LOOP_BASES = frozenset({"Int", "Nat", "Float64", "Bool", "Byte"})
_RANKABLE_SCALARS = frozenset(
    {"Int", "Nat", "Bool", "Float64", "Byte", "String", "Unit"})
_UNRANKABLE_HEADS = frozenset(
    {"Tuple", "Array", "Map", "Set", "Option", "Result", "Future"})

#: The argument of each store whose check binds the refinement as written
#: (`CallsContainersMixin._emit_written_store_guard`).
WRITTEN_STORES = {"set_add": 1, "map_insert": 1, "async": 0}

Evaluation = tuple[object, ...]
#: The row is evaluated in the body, where its node is.
BODY: Evaluation = ("body",)
#: A parameter's entry check, evaluated at the callee's entry.
ENTRY: Evaluation = ("entry",)
#: A return's check, evaluated at the boundary the value leaves through.
RETURN: Evaluation = ("return",)
#: A measure's operations, evaluated at the function's entry.
MEASURE: Evaluation = ("measure",)


@dataclass(frozen=True)
class Source:
    """What a binder row takes apart: the value, and the constructor steps
    ``(constructor, field)`` down to the component the binder binds (the
    verifier's term for the row)."""

    value: ast.Expr
    steps: tuple[tuple[str, int], ...] = ()


@dataclass(frozen=True)
class Row:
    """One obligation site of the typed program."""

    id: int
    node: ast.Node
    kind: ObligationKind
    fn: str
    target: Type | None
    guard: Guard
    path: tuple[str, ...] = ()
    #: For a component's row at a value: the type the value is held to,
    #: which *path* starts from (*target* is what it states at the end).
    whole: Type | None = None
    evaluation: Evaluation = BODY
    #: For a binder row: the value the binder takes apart.
    source: Source | None = None
    #: The row whose check answers this one, where this row emits none of
    #: its own (a ``call_pre`` names the callee's ``requires`` row; a call
    #: argument's narrowing names the callee's entry row; a composite
    #: walk's further positions name the walk's first).
    answered_by: int | None = None
    #: For a ``nat_bind`` row at a construction's component: whether the
    #: requirement reached the node from the construction alone, the
    #: checker having recorded no `Nat` target at it (#1542's shape); such
    #: a check is the composite-coercion emitter's, every other narrowing's
    #: the sign guard's.
    handed: bool = False
    #: For the first row of a composite walk (an opaque value, a binder):
    #: the differing tree the walk reads (:func:`vera.narrowing.differing_tree`),
    #: less the tuple positions a boundary's entry rows answer.  The walk's
    #: one check answers this row and, through ``answered_by``, the rows of
    #: the tree's other positions.
    tree: narrowing.Coercion | None = None
    #: The identity fields the warm session keys on
    #: (:meth:`vera.obligations.core.ProofObligation.content_key`): the
    #: function, the kind, the expression text, the span's line and
    #: column.  The file is the function's module, which the session adds.
    content_key: tuple[str, str, str, int, int] = ("", "", "", 0, 0)

    @property
    def emits(self) -> bool:
        """Whether code generation emits a check for this row: one of its
        own, not one another row's check answers."""
        return self.guard.check and self.answered_by is None


@dataclass
class ObligationTable:
    """Every row of one typed program, in the order they were listed."""

    rows: list[Row] = field(default_factory=list)
    #: The rows each function lists, by the identity of the function's body
    #: (a clone's own body; the verifier verifies a clone renamed to its
    #: generic, which keeps the body): what the verifier discharges when it
    #: has verified that function.
    by_body: dict[int, list[int]] = field(default_factory=dict)
    #: The function each call of a declared function calls, by the call's
    #: key: the one whose `requires` its ``call_pre`` rows name.
    callees: dict[object, ast.FnDecl] = field(default_factory=dict)
    #: The bodies, by the key the rows are indexed by (a node's id in the
    #: program, which the copy of a function code generation lowers keeps),
    #: of the functions whose return runs a check after the body: a
    #: non-trivial ``ensures``, a guarded refined return, a guarded tuple
    #: component or carrier element of the return.
    epilogue: set[object] = field(default_factory=set)
    #: Those of them that call themselves in tail position
    #: (:func:`vera.tail_position.self_tail_calls`), each compiled as an
    #: entry and a body (#1851): the entry calls the body and runs the
    #: check once, at the arguments its caller passed; the body keeps its
    #: tail calls, a self call transferring to the body.
    split: set[object] = field(default_factory=set)
    _at: dict[object, list[Row]] = field(default_factory=dict, repr=False)
    _refinement_guard: Callable[[RefinedType], Guard] | None = field(
        default=None, repr=False)
    #: Each refinement the program writes, by its predicate's identity,
    #: with the type parameters in scope where it is written
    #: (:meth:`_Builder.written`).
    written: dict[int, tuple[ast.RefinementType, frozenset[str]]] = field(
        default_factory=dict, repr=False)

    def guard_type_expr(self, ty: Type | None) -> ast.TypeExpr | None:
        """The type expression the check of a value held to *ty* at an
        ``apply_fn`` argument binds (:func:`guard_type_expr`)."""
        return guard_type_expr(ty, self.written)

    def refinement_guard(self, ty: Type | None) -> Guard:
        """Whether a check guards a value held to the refinement *ty* (the
        table's rule, which every narrowing row into *ty* carries): what
        makes a binder's predicate a fact for the rest of its scope."""
        if not isinstance(ty, RefinedType) or self._refinement_guard is None:
            return unguarded(REASON_NOT_REFINED)
        return self._refinement_guard(ty)

    def checks_parameter(self, te: ast.TypeExpr) -> bool:
        """Whether the module checks a parameter written *te* against the
        refinement it is declared at, on entry (#2158): the row code
        generation emits that check by."""
        row = self.row(te, "refine_bind", evaluation=ENTRY)
        return row is not None and row.emits

    def checks_result(self, call: ast.Node) -> bool:
        """Whether the module checks the result of *call* against the
        refinement its callee returns, in the callee (#2158): the row code
        generation emits that check by.  A callee whose body yields no value
        has none, whatever its return type."""
        callee = self.callees.get(self._key(call))
        if callee is None or callee.body is None:
            return False
        row = self.row(callee.body, "refine_bind", evaluation=RETURN)
        return row is not None and row.emits

    @staticmethod
    def _key(node: ast.Node) -> object:
        return (node.node_id if node.node_id is not None
                else ("object", id(node)))

    def index(self) -> None:
        """Index the rows by node, after the rows are listed."""
        self._at = {}
        for row in self.rows:
            self._at.setdefault(self._key(row.node), []).append(row)

    def rows_at(self, node: ast.Node) -> list[Row]:
        """The rows standing at *node*."""
        return list(self._at.get(self._key(node), ()))

    def rows_of(
        self, node: ast.Node, kind: str, path: tuple[str, ...] | None = (),
        evaluation: Evaluation | None = BODY,
    ) -> list[Row]:
        """The rows of *kind* at *node*, at *path* (any when ``None``) and
        *evaluation* (any when ``None``)."""
        return [row for row in self._at.get(self._key(node), ())
                if row.kind == kind
                and (path is None or row.path == path)
                and (evaluation is None or row.evaluation == evaluation)]

    def row(
        self, node: ast.Node, kind: str, path: tuple[str, ...] | None = (),
        evaluation: Evaluation | None = BODY,
    ) -> Row | None:
        """The first row :meth:`rows_of` lists, or ``None``."""
        rows = self.rows_of(node, kind, path, evaluation)
        return rows[0] if rows else None

    def by_id(self, row_id: int) -> Row:
        return self.rows[row_id]

    def rows_of_function(self, decl: ast.FnDecl) -> list[Row] | None:
        """The rows *decl*'s body lists, or ``None`` for a function the
        table does not list (nothing of *decl* is a row)."""
        if decl.body is None:
            return None
        ids = self.by_body.get(id(decl.body))
        return None if ids is None else [self.rows[i] for i in ids]

    def tail_calls(self, decl: ast.FnDecl) -> set[int]:
        """The ``id()`` of each call of *decl*'s body that may leave by
        ``return_call`` (#517, #1849): a call in tail position
        (:func:`vera.tail_position.compute_tail_call_sites`) after which no
        check runs.  A ``return_call`` hands the callee's result straight
        to the caller, so a check of that result emitted after the call
        never runs.  Two things put one there, both read from the rows: a
        row with a check of its own standing at the call (any kind, at any
        path: a ``@Nat`` return leaf's sign guard, a composite coercion's
        walk), and a function whose return runs a check after the body
        (:attr:`epilogue`), where no call transfers unless the function is
        :meth:`split`: then the check runs in the entry, and the body's
        calls transfer as any function's do (#1851).  Every other tail
        call keeps its ``return_call``, a non-narrowing recursive one
        (`drain`) included, which is what lets the iteration idiom run at
        constant stack depth."""
        body = decl.body
        if body is None or (self._key(body) in self.epilogue
                            and not self.is_split(decl)):
            return set()
        sites = compute_tail_call_sites(decl)
        if not sites:
            return set()
        return {
            id(node) for node in fold.walk(body)
            if id(node) in sites and not any(
                row.emits
                for row in self.rows_at(node))}

    def is_split(self, decl: ast.FnDecl) -> bool:
        """Whether *decl* compiles as an entry and a body (:attr:`split`)."""
        return decl.body is not None and self._key(decl.body) in self.split

    def answered(self, row: Row) -> Row:
        """The row whose check answers *row*: *row* itself when it has its
        own, else the end of its ``answered_by`` chain."""
        seen: set[int] = set()
        while row.answered_by is not None and row.id not in seen:
            seen.add(row.id)  # pragma: no mutate — equivalent: an answered_by chain ends at a row with a check of its own, which answers nothing, so no chain cycles and the guard never stops one
            row = self.rows[row.answered_by]
        return row


def build(typed: TypedProgram) -> ObligationTable:
    """The obligation table of *typed*."""
    builder = _Builder(typed)
    builder.build()
    table = ObligationTable(builder.finished(), by_body=builder.by_body,
                            callees=builder.callees,
                            epilogue=builder.epilogue, split=builder.split,
                            _refinement_guard=builder._refinement_guardable,
                            written=builder.written())
    table.index()
    return table


# =====================================================================
# The type a check at an `apply_fn` argument binds
# =====================================================================


def guard_type_expr(
    ty: Type | None,
    written: dict[int, tuple[ast.RefinementType, frozenset[str]]],
) -> ast.TypeExpr | None:
    """The type expression a check binds when a value held to the
    refinement *ty* at an ``apply_fn`` argument is checked at the call
    (#1861): the refinement as the program writes it, found by its
    predicate's identity.  The guard binds the value under the key
    :func:`vera.naming.slot_name` gives the written base, the base's head
    as written (an alias of a primitive or a data type keeps its name:
    `{ @Count | @Count.0 > 0 }`) with its type arguments resolved, and
    that is the key the predicate's `@Base.0` resolves to; a base minted
    from the resolved type names `Int` where the predicate reads
    `@Count.0`.  ``None``, so the row is disclosed, for a refinement over a
    refinement, one in a template (its type holds a type variable), one
    written in a generic declaration whose base names a type parameter of
    it (`{ @Array<T> | ... }`, whose `T` no check can bind), and one the
    program writes nowhere.  The table holds such a row guardable exactly
    where this is not ``None``, and code generation binds what it returns:
    one decision for both."""
    if (not isinstance(ty, RefinedType)  # pragma: no mutate — unreachable: the table reads this for a row it would otherwise check (`_guard_at`) and code generation for a checked row, each a refinement whose base `_refinement_guardable` holds is not itself one
            or isinstance(ty.base, RefinedType)  # pragma: no mutate — unreachable: as the line above
            or contains_typevar(ty)  # pragma: no mutate — equivalent: a type variable in the refinement is a parameter of the declaration it is written in, which the parameter rule below answers None for
    ):
        return None
    found = written.get(id(ty.predicate))
    if found is None:
        return None
    node, params = found
    if params & _type_names(node.base_type):
        return None
    return node


def _type_names(te: object) -> set[str]:
    """Every type name *te* writes, at any depth."""
    names: set[str] = set()
    stack = [te]
    while stack:
        node = stack.pop()
        if isinstance(node, ast.NamedType):
            names.add(node.name)
        if isinstance(node, (ast.NamedType, ast.FnType, ast.RefinementType)):
            for name in node.__dataclass_fields__:
                value = getattr(node, name)
                if isinstance(value, (tuple, list)):
                    stack.extend(value)
                elif isinstance(value, ast.TypeExpr):
                    stack.append(value)
    return names


# =====================================================================
# Type readers
# =====================================================================


def _is_nat(ty: Type | None) -> bool:
    return ty == NAT or (isinstance(ty, RefinedType) and ty.base == NAT)


def _is_int(ty: Type | None) -> bool:
    return ty == INT or (isinstance(ty, RefinedType) and ty.base == INT)


def _strip(ty: Type | None) -> Type | None:
    while isinstance(ty, RefinedType):
        ty = ty.base
    return ty


def negation_obligated(e: ast.UnaryExpr, operand_ty: Type | None) -> bool:
    """Whether the negation *e* has the `int_overflow` row: it is `0 - x`,
    whose result for `x = -2^63` is `2^63`, past the range (#1875).  A
    negated literal is that literal's value (spec §4.2), the negation of a
    `Nat` cannot leave the range, and a `Float64` negation is `f64.neg`.
    An operand of no known type reads as an `Int`, as an arithmetic
    operand does (#1417)."""
    if e.op != ast.UnaryOp.NEG or isinstance(e.operand, ast.IntLit):
        return False
    base = _strip(operand_ty)
    return base not in (NAT, FLOAT64)


def _same_refinement(a: Type | None, b: Type) -> bool:
    """Whether the source type *a* already carries the target refinement
    *b* exactly."""
    if not isinstance(a, RefinedType) or not isinstance(b, RefinedType):
        return False
    return a.predicate == b.predicate and base_type(a) == base_type(b)


def pattern_nodes(pat: ast.Pattern) -> Iterator[ast.Pattern]:
    yield pat
    if isinstance(pat, ast.ConstructorPattern):
        for sub in pat.sub_patterns:
            yield from pattern_nodes(sub)


def _written_component(source: Source) -> ast.Expr | None:
    """The expression *source* names where it is written in place: its
    value taken apart along the steps through constructor applications;
    ``None`` where a step takes apart a value not built there."""
    node = source.value
    for _ctor, i in source.steps:
        if not (isinstance(node, ast.ConstructorCall) and i < len(node.args)):
            return None
        node = node.args[i]
    return node


def _pattern_steps(
    pat: ast.ConstructorPattern, steps: tuple[tuple[str, int], ...] = (),
) -> Iterator[tuple[ast.BindingPattern, tuple[tuple[str, int], ...]]]:
    """Every binding pattern under *pat* with the constructor steps down to
    the field it binds."""
    for i, sub in enumerate(pat.sub_patterns):
        here = steps + ((pat.name, i),)
        if isinstance(sub, ast.BindingPattern):
            yield sub, here
        elif isinstance(sub, ast.ConstructorPattern):
            yield from _pattern_steps(sub, here)


def return_leaves(body: ast.Expr) -> tuple[ast.Expr, ...]:
    """The leaves of *body* code generation lowers a return guard at
    separately: through a block's tail, both branches of an ``if`` (none
    for an ``if`` without ``else``) and every arm of a ``match``; any other
    form, a ``handle`` included, is one leaf.  The table lists a ``@Nat``
    return's narrowing rows one per leaf, and code generation guards each
    leaf by its row."""
    if isinstance(body, ast.Block):
        return () if body.expr is None else return_leaves(body.expr)
    if isinstance(body, ast.IfExpr):
        if body.else_branch is None:
            return ()
        return (return_leaves(body.then_branch)
                + return_leaves(body.else_branch))
    if isinstance(body, ast.MatchExpr):
        out: tuple[ast.Expr, ...] = ()
        for arm in body.arms:
            out += return_leaves(arm.body)
        return out
    return (body,)


def _reads_hand_down(expr: ast.Expr) -> bool:
    """Whether a construction with no recorded target reads the component
    type an enclosing `Tuple` argument, array-literal element or
    ``map_insert`` value handed it (code generation's hand-down, #1606): a
    `Tuple`, an array literal, a ``map_insert``."""
    return ((isinstance(expr, ast.ConstructorCall) and expr.name == "Tuple")
            or isinstance(expr, ast.ArrayLit)
            or (isinstance(expr, ast.FnCall) and expr.name == "map_insert"))


def _expr_text(node: ast.Node) -> str:
    if isinstance(node, (ast.Expr, ast.Contract)):
        return expr_text_for(node)
    if isinstance(node, ast.TypeExpr):
        return ast.format_type_expr(node)
    if isinstance(node, ast.BindingPattern):
        return ast.format_type_expr(node.type_expr)
    return type(node).__name__


# =====================================================================
# The builder
# =====================================================================


class _Builder:
    """Lists the rows of one typed program (:func:`build`)."""

    def __init__(self, typed: TypedProgram) -> None:
        self.typed = typed
        self.rows: list[Row] = []
        self.by_body: dict[int, list[int]] = {}
        self.callees: dict[object, ast.FnDecl] = {}
        #: The bodies of the functions that run a check after the body.
        self.epilogue: set[object] = set()
        #: Those of them compiled as an entry and a body (#1851).
        self.split: set[object] = set()
        #: The nodes (by key) a checked ``refine_bind`` row of a return
        #: stands at, which `_has_epilogue` reads.
        self._return_refinements: set[object] = set()
        self._body: list[int] = []
        self.fn_decls: dict[str, ast.FnDecl] = {}
        self.fn_requires: dict[str, list[ast.Requires]] = {}
        self.prelude: set[str] = set()
        #: Nodes whose narrowing rows are listed, with the evaluation they
        #: are listed in (a join's leaves are reached once through the join
        #: and once as children).
        self.done: set[object] = set()
        #: ``id(arg)`` of a call argument or a return leaf to the boundary
        #: type expression whose entry rows answer its rows.
        self._boundary: dict[int, ast.TypeExpr] = {}
        #: ``id`` of each value whose check binds the refinement as written
        #: (:func:`guard_type_expr`, #1861), and of its value leaves: an
        #: argument applied to a function value that is no closure literal,
        #: a `set_add` element, a `map_insert` key.
        self._written_args: set[int] = set()
        #: ``id`` of each argument applied to a function value that is no
        #: closure literal, and of its value leaves: the one position
        #: besides a boundary where code generation checks a refined tuple
        #: component (rule 2, spec §2.6.5).
        self._apply_args: set[int] = set()
        #: ``(id(node), path)`` of an answering row to its id: a
        #: ``requires`` clause's row, a boundary's entry rows.
        self._answerers: dict[tuple[int, tuple[str, ...]], int] = {}
        #: ``(row index, answering node, path)`` resolved at the end.
        self._pending: list[tuple[int, ast.Node, tuple[str, ...]]] = []
        #: ``id(expr)`` of a `throw` payload and its value leaves: a refined
        #: payload's predicate guard is its only one (#1268), the sign guard
        #: standing only where the payload is no refinement.
        self._predicate_only: set[int] = set()
        #: ``id(arg)`` of a built-in's argument no guard checks, to why.
        self._arg_reason: dict[int, str] = {}
        #: ``id(expr)`` of a value the walk hands a requirement to from
        #: outside its parent (a `get` clause's tail ``resume`` argument,
        #: held to the cell).
        self._handed_override: dict[int, Type] = {}
        #: The `State` handlers whose bodies the walk is inside, innermost
        #: last: a `get` or `put` written there is the innermost's.
        self._handler_stack: list[ast.HandleExpr] = []
        #: ``id(handle)`` of a `State` handler to the operation calls it
        #: handles, each with the evaluation it was met in: the sites its
        #: clauses are inlined at.
        self._handled: dict[int, list[tuple[ast.Expr, Evaluation]]] = {}
        #: A pair of types, a target's and its source's, to whether a
        #: refinement differs below it (`_differs_below`).
        self._differing: dict[tuple[str, str], bool] = {}
        self._unevaluated: list[str] = []
        self._evaluation: list[Evaluation] = [BODY]
        #: ``id`` of a written refinement's predicate to the refinement and
        #: the type parameters in scope where it is written, built on first
        #: need (:meth:`written`).
        self._refinement_bases: dict[
            int, tuple[ast.RefinementType, frozenset[str]]] | None = None
        #: ``id`` of a quantifier's predicate, a closure lowered inline.
        self._inline_closures: set[int] = set()
        #: The closures whose rows are listed (:meth:`walk`).
        self._closures_listed: set[object] = set()
        #: The refinement predicates whose rows are being listed, innermost
        #: last (:meth:`_predicate_rows`).
        self._predicate_chain: list[object] = []
        self.fn = ""

    # -- type readers ---------------------------------------------------

    def sem(self, node: ast.Node) -> Type | None:
        return self.typed.semantic_type(node)

    def target(self, node: ast.Node) -> Type | None:
        return self.typed.target_type(node)

    def effective(self, e: ast.Expr) -> Type | None:
        t = self.target(e)
        return t if t is not None else self.sem(e)

    def is_nat_expr(self, e: ast.Expr) -> bool:
        """The reading of a ``@Nat`` under the post-fact rule: a slot
        declared ``@Nat`` is one (its binder's row guards it), else the
        checker's type decides."""
        if isinstance(e, ast.SlotRef) and e.type_name == "Nat":
            return True
        return _is_nat(self.sem(e))

    def narrows_nat(self, e: ast.Expr) -> bool:
        return narrowing.nat_narrowing(e, self.is_nat_expr)

    def narrows_component(self, e: ast.Expr) -> bool:
        """Whether a constructor's argument *e*, the source of a component
        a binder takes apart, narrows into a `@Nat` binder: as
        :meth:`narrows_nat`, bar an argument the construction narrows into
        a `Nat` field under a check of its own (a type parameter's field
        that a sibling argument fixed at `Nat`, #1605).  That field holds a
        `Nat`, checked where it is built, so the binder reads a `Nat` and
        no second check stands at it that no obligation accounts for
        (W004; W203 find 2)."""
        if not self.narrows_nat(e):
            return False
        if not _is_nat(self.target(e)):
            return True
        evaluation = self._evaluation[-1]
        return not any(
            row.node is e and row.kind == "nat_bind" and not row.path
            and row.guard.check and row.evaluation == evaluation
            for row in self.rows)

    def _yields_nothing(self, e: ast.Expr) -> bool:
        """Whether the checker's type for *e* says it yields no value
        (`types.yields_no_value`); an expression with no type is taken to
        yield one, so its rows are kept."""
        ty = self.sem(e)
        return ty is not None and yields_no_value(ty)

    def narrows_nat_join(self, e: ast.Expr) -> bool:
        """A join narrows where any value leaf does: the checker types the
        join at the expected type and masks a narrowing arm.  A leaf the
        checker types `Never` (a `throw`, a join of such leaves) yields no
        value, so it narrows nothing, and a join whose every leaf is
        `Never` narrows nothing either: there is no value to prove a fact
        of or to guard."""
        return any(self.narrows_nat(leaf) for leaf in narrowing.value_leaves(e)
                   if not self._yields_nothing(leaf))

    def ftypes(self, ctor: str, ty: Type | None) -> tuple[Type, ...] | None:
        return self.typed.field_types_at(ctor, ty)

    def ctors(self, name: str) -> tuple[str, ...]:
        return self.typed.constructors_of(name)

    def chain(self, ty: Type | None) -> narrowing.RefinementChain | None:
        if ty is None:
            return None
        chain = naming.refined_type_chain(ty)
        if chain is None:
            return (pretty_type(ty), frozenset())
        base, predicates = chain
        return (pretty_type(base),
                frozenset(ast.format_expr(p) for p in predicates))

    def _contains_refinement(self, ty: Type | None,
                             seen: frozenset[str] = frozenset()) -> bool:
        """Whether a `RefinedType` is reachable from *ty* through type
        arguments and constructor fields, without passing a type in *seen*.

        Each type is visited once per call, as the verifier's twin
        (`ContractVerifier._contains_refinement`) is (#1911): an argument
        that is also the field holding it (`Some` of an `Option<T>`) was
        walked twice through a path-local *seen*, doubling the work at each
        level of nesting.  A shared *visited* set answers the same
        reachability question, and nothing is remembered past the call."""
        return self._refinement_reachable(ty, set(seen))

    def _refinement_reachable(self, ty: Type | None, visited: set[str]) -> bool:
        """One step of `_contains_refinement`'s walk, *visited* shared by
        every step of the call (#1911)."""
        if isinstance(ty, RefinedType):
            return True
        if not isinstance(ty, AdtType):
            return False
        key = repr(ty)
        if key in visited:
            return False
        visited.add(key)
        if any(self._refinement_reachable(a, visited) for a in ty.type_args):
            return True
        for ctor in self.ctors(ty.name):
            fs = self.ftypes(ctor, ty)
            if fs and any(self._refinement_reachable(f, visited) for f in fs):
                return True
        return False

    # -- rows -----------------------------------------------------------

    def add(
        self, kind: ObligationKind, node: ast.Node, *,
        target: Type | None = None, guard: Guard = CHECK,
        path: tuple[str, ...] = (), evaluation: Evaluation | None = None,
        source: Source | None = None, answer: ast.Node | None = None,
        answer_path: tuple[str, ...] = (),
        answer_row: int | None = None, handed: bool = False,
        whole: Type | None = None,
    ) -> int:
        """List one row; returns its id.  *answer* names the node whose
        row at *answer_path* answers this one (resolved once every row is
        listed); *answer_row* names the row itself."""
        if guard.check and self._unevaluated:
            guard = unguarded(self._unevaluated[-1])
        # A piped call's row stands at its stage, where it is written (#1641).
        span = ast.report_span(node, about_the_call=True)
        row = Row(
            id=len(self.rows), node=node, kind=kind, fn=self.fn,
            target=target, guard=guard, path=path, whole=whole,
            evaluation=self._evaluation[-1] if evaluation is None else evaluation,
            source=source, answered_by=answer_row, handed=handed,
            content_key=(self.fn, kind, _expr_text(node),
                         span.line if span is not None else 0,
                         span.column if span is not None else 0),
        )
        self.rows.append(row)
        if (row.evaluation == RETURN and guard.check
                and kind == "refine_bind"):
            self._return_refinements.add(ObligationTable._key(node))
        if self._body:
            self.by_body[self._body[-1]].append(row.id)
        if answer is not None:
            self._pending.append((row.id, answer, answer_path))
        if (guard.check and answer is None and answer_row is None
                and isinstance(target, RefinedType)):
            self._predicate_rows(row.id, target)
        return row.id

    def _predicate_rows(self, guard_row: int, target: RefinedType) -> None:
        """The operations of *target*'s predicate, evaluated once by the
        guard of row *guard_row*: a row each, keyed by that evaluation."""
        if isinstance(target.base, RefinedType):
            return
        # A predicate whose closure's signature holds the refinement again
        # (#1234) would list its own rows for ever; code generation refuses
        # the cycle (E602), and its chain lists them once.
        key = ObligationTable._key(target.predicate)
        if key in self._predicate_chain:
            return
        self._predicate_chain.append(key)
        self._evaluation.append(("predicate", guard_row))
        try:
            self.walk(target.predicate, None, in_contract=True)
        finally:
            self._evaluation.pop()
            self._predicate_chain.pop()

    def _quantifier_layer_rows(
        self, expr: ast.ForallExpr | ast.ExistsExpr,
    ) -> None:
        """The operations of each refinement layer of a quantifier's index
        type, which the lowering evaluates at every index to test the range
        (#1506): a row each, keyed by the quantifier's evaluation."""
        ty = self.sem(expr.binding_type)
        self._evaluation.append(("quantifier", expr.node_id))
        try:
            while isinstance(ty, RefinedType):
                self.walk(ty.predicate, None, in_contract=True)
                ty = ty.base
        finally:
            self._evaluation.pop()

    def finished(self) -> list[Row]:
        """The rows with every pending answer resolved."""
        rows = self.rows
        for index, node, path in self._pending:
            answerer = self._answerers.get((id(node), path))
            if answerer is not None and rows[index].answered_by is None:
                rows[index] = replace(rows[index], answered_by=answerer)
        return rows

    def _answers(self, node: ast.Node, path: tuple[str, ...],
                 row_id: int) -> None:
        self._answerers.setdefault((id(node), path), row_id)

    # -- the program ----------------------------------------------------

    def build(self) -> None:
        typed = self.typed
        linked = typed.linked
        decls = [tld.decl for tld in linked.program.declarations
                 if isinstance(tld.decl, ast.FnDecl)]
        for mod in linked.modules:
            decls.extend(tld.decl for tld in mod.program.declarations
                         if isinstance(tld.decl, ast.FnDecl))
        # The library functions the module holds compile into it like the
        # user's (`TypedProgram.prelude`), so their checks name rows too;
        # `prelude` tells them apart.
        prelude_decls = [tld.decl for tld in typed.prelude
                         if isinstance(tld.decl, ast.FnDecl)]
        for d in prelude_decls:
            self.prelude.add(d.name)
        for d in (*decls, *prelude_decls):
            self._index_fn(d)
        for inst in typed.instances:
            if inst.clone is not None:
                self._index_fn(inst.clone)
        # A generic's template compiles too (its checks reach the module
        # where its body lowers at the erased types), so it has rows of its
        # own beside each clone's.
        for d in (*decls, *prelude_decls):
            self.function(d)
        for inst in typed.instances:
            if inst.clone is not None:
                self.function(inst.clone, name=inst.name)

    def _index_fn(self, d: ast.FnDecl) -> None:
        self.fn_decls[d.name] = d
        self.fn_requires[d.name] = [
            c for c in d.contracts
            if isinstance(c, ast.Requires) and not self._trivial(c)]
        for h in d.where_fns or ():
            self._index_fn(h)

    # -- one function ---------------------------------------------------

    def function(self, d: ast.FnDecl, name: str | None = None) -> None:
        saved = self.fn
        self.fn = d.name if name is None else name
        if d.body is not None:
            self._body.append(id(d.body))
            self.by_body.setdefault(id(d.body), [])
        try:
            self._function(d)
        finally:
            self.fn = saved
            if d.body is not None:
                self._body.pop()

    def _function(self, d: ast.FnDecl) -> None:
        ret_ty = self.sem(d.return_type)
        measure: tuple[ast.Decreases, Guard] | None = None
        #: Whether an `ensures` of *d* has a check of its own, which runs
        #: after the body.
        ensures_checked = False
        for c in d.contracts:
            if isinstance(c, ast.Requires):
                guard = TRIVIAL if self._trivial(c) else CHECK
                row_id = self.add("requires", c, guard=guard)
                self._answers(c, (), row_id)
                self._walk_clause(c.expr, d, guard)
            elif isinstance(c, ast.Ensures):
                guard = CHECK
                if self._trivial(c):
                    guard = TRIVIAL
                elif self._pair(ret_ty):
                    guard = unguarded(REASON_PAIR_ENSURES)
                elif self._has_quantifier(c.expr) and self._quantifier_refused(c.expr):
                    guard = unguarded(REASON_QUANTIFIER)
                ensures_checked = ensures_checked or guard.check
                self.add("ensures", c, guard=guard)
                self._walk_clause(c.expr, d, guard)
            elif isinstance(c, ast.Decreases) and c.exprs:
                guard = self._decreases_guard(d, c)
                self.add("decreases", c, guard=guard)
                measure = (c, guard)
        for p in d.params:
            self._entry_rows(p, self.sem(p))
        if d.body is not None:
            self._boundary_rows(d.body, d.return_type)
            self.walk(d.body, d, handed=ret_ty, under_join=True)
            self._return_rows(d.return_type, ret_ty, d.body)
        epilogue = self._has_epilogue(d, ensures_checked)
        if epilogue and d.body is not None:
            self.epilogue.add(ObligationTable._key(d.body))
            if self_tail_calls(d, self.typed):
                self.split.add(ObligationTable._key(d.body))
        if measure is not None:
            self._measure_rows(d, *measure)
        # A generic helper's template compiles too, as a top-level
        # generic's does (its clones are the instances'), so it has rows.
        for h in d.where_fns or ():
            self.function(h)

    def _has_epilogue(self, d: ast.FnDecl, ensures_checked: bool) -> bool:
        """Whether *d*'s return runs a check after the body: an ``ensures``
        row with a check of its own (*ensures_checked*; one over a
        ``String`` or ``Array`` result, or a quantifier the lowering
        refuses, has none), or a guarded refinement of the return (#1849).
        Such a function that calls itself in tail position is split into an
        entry, which runs the check, and a body, whose self tail calls
        transfer (#1851); one that does not keeps no tail call."""
        # The function's own return boundary: its head row at the body, its
        # component and element rows at the return type; a closure's
        # return rows inside the body are the closure's epilogue.
        own = {ObligationTable._key(d.return_type)}
        if d.body is not None:
            own.add(ObligationTable._key(d.body))
        return ensures_checked or not own.isdisjoint(self._return_refinements)

    def _walk_clause(self, expr: ast.Expr, d: ast.FnDecl, guard: Guard) -> None:
        """The operations inside a clause: rows evaluated where the clause
        is; none evaluated where no check of the clause runs."""
        if guard.check:
            self.walk(expr, d, in_contract=True)
            return
        self._unevaluated.append(
            guard.reason if guard is not TRIVIAL else REASON_UNEVALUATED)
        try:
            self.walk(expr, d, in_contract=True)
        finally:
            self._unevaluated.pop()

    @staticmethod
    def _trivial(c: ast.Contract) -> bool:
        return (isinstance(c, (ast.Requires, ast.Ensures))
                and isinstance(c.expr, ast.BoolLit) and c.expr.value)

    def _measure_rows(
        self, d: ast.FnDecl, c: ast.Decreases, guard: Guard,
    ) -> None:
        """The measure's operations at the entry evaluation, and the
        clause and its operations again at each self tail call, which the
        function transfers to (the spliced prefix).  A function with a
        check after its body that calls itself in tail position is split,
        and its self tail calls transfer to its body (#1851), so the hop is
        checked at the call; one that is not split has no self tail call,
        so every hop re-enters through the entry check."""
        if not guard.check:
            self._unevaluated.append(guard.reason)
        try:
            self._evaluation.append(MEASURE)
            try:
                for e in c.exprs:
                    self.walk(e, d, in_contract=True)
            finally:
                self._evaluation.pop()
            for n in self_tail_calls(d, self.typed):
                self._evaluation.append(("measure_call", n.node_id))
                try:
                    self.add("decreases", c, guard=guard)
                    for e in c.exprs:
                        self.walk(e, d, in_contract=True)
                finally:
                    self._evaluation.pop()
        finally:
            if not guard.check:
                self._unevaluated.pop()

    def _pair(self, ty: Type | None) -> bool:
        b = _strip(ty)
        return (isinstance(b, PrimitiveType) and b.name == "String") or (
            isinstance(b, AdtType) and b.name == "Array")

    def _has_quantifier(self, e: ast.Expr) -> bool:
        return any(isinstance(n, (ast.ForallExpr, ast.ExistsExpr))
                   for n in fold.walk(e))

    def _quantifier_refused(self, e: ast.Expr) -> bool:
        for n in fold.walk(e):
            if isinstance(n, (ast.ForallExpr, ast.ExistsExpr)):
                pred = n.predicate
                if not isinstance(pred, ast.AnonFn):
                    return True
                param = self.sem(pred.params[0]) if pred.params else None
                result = self.sem(pred.return_type)
                if quantifier_predicate_refusals(len(pred.params), param, result):
                    return True
        return False

    def _rankable(self, ty: Type | None, seen: frozenset[str] = frozenset()) -> bool:
        b = _strip(ty)
        if isinstance(b, PrimitiveType):
            return b.name in ("Int", "Nat")
        if not isinstance(b, AdtType) or b.type_args:
            return False
        if b.name in seen:
            return True
        for ctor in self.ctors(b.name):
            for f in self.ftypes(ctor, b) or ():
                fb = _strip(f)
                if isinstance(fb, PrimitiveType) and fb.name in _RANKABLE_SCALARS:
                    continue
                if (isinstance(fb, AdtType) and not fb.type_args
                        and fb.name not in _UNRANKABLE_HEADS):
                    if not self._rankable(fb, seen | {b.name}):
                        return False
                    continue
                return False
        return bool(self.ctors(b.name))

    def _decreases_guard(self, d: ast.FnDecl, c: ast.Decreases) -> Guard:
        if isinstance(d.effect, ast.EffectSet) and any(
                isinstance(e, ast.EffectRef) and e.name == "Exn"
                for e in d.effect.effects):
            return unguarded(REASON_EXN_DECREASES)
        for e in c.exprs:
            ty = self.sem(e)
            b = _strip(ty)
            if isinstance(b, PrimitiveType) and b.name in ("Int", "Nat"):
                continue
            if ty is None:
                continue
            if not isinstance(e, ast.SlotRef):
                return unguarded(REASON_MEASURE_NOT_SLOT)
            if not self._rankable(ty):
                return unguarded(REASON_MEASURE_NOT_RANKABLE)
        return CHECK

    # -- boundaries -----------------------------------------------------

    def _entry_rows(self, te: ast.TypeExpr, ty: Type | None) -> None:
        """A refined parameter's entry check: head, tuple components,
        carrier elements (the boundary decomposition code generation
        makes), rows of the callee."""
        if ty is None:
            return
        if isinstance(ty, RefinedType):
            row_id = self.add("refine_bind", te, target=ty,
                              guard=self._refinement_guardable(ty),
                              evaluation=ENTRY)
            self._answers(te, (), row_id)
        self._component_entry_rows(te, _strip(ty), ())

    def _component_entry_rows(
        self, te: ast.TypeExpr, b: Type | None, path: tuple[str, ...],
        depth: int = 0, evaluation: Evaluation = ENTRY,
    ) -> None:
        if depth > 16:
            return
        if isinstance(b, AdtType) and b.name == "Tuple":
            for i, comp in enumerate(b.type_args):
                p = path + (f"Tuple.{i}",)
                if isinstance(comp, RefinedType):
                    row_id = self.add("refine_bind", te, target=comp, path=p,
                                      guard=self._refinement_guardable(comp),
                                      evaluation=evaluation)
                    self._answers(te, p, row_id)
                elif comp == NAT:
                    row_id = self.add("refine_bind", te, target=NAT, path=p,
                                      evaluation=evaluation)
                    self._answers(te, p, row_id)
                self._component_entry_rows(te, _strip(comp), p, depth + 1,
                                           evaluation)
        elif isinstance(b, AdtType) and b.name in carriers.CARRIER_POSITIONS:
            for carrier in carriers.element_carriers(b):
                el = carrier.element_type
                if not self._contains_refinement(el):
                    continue
                p = path + (carrier.kind,)
                if path:
                    guard = unguarded(REASON_ELEMENT_BELOW_TUPLE)
                elif (isinstance(el, RefinedType)
                        and getattr(_strip(el), "name", None) in _ELEMENT_LOOP_BASES):
                    guard = self._refinement_guardable(el)
                else:
                    guard = unguarded(REASON_COMPOSITE_ELEMENT)
                row_id = self.add("refine_bind", te,
                                  target=el if isinstance(el, RefinedType) else None,
                                  path=p, guard=guard, evaluation=evaluation)
                self._answers(te, p, row_id)

    def _boundary_rows(self, body: ast.Expr, te: ast.TypeExpr) -> None:
        """Mark the body's return leaves as answered by the return
        boundary's entry rows (their tuple components and elements)."""
        for leaf in narrowing.value_leaves(body):
            self._boundary.setdefault(id(leaf), te)

    def _return_rows(self, te: ast.TypeExpr, ret_ty: Type | None,
                     body: ast.Expr) -> None:
        """The return boundary: a refined return's head row at the body,
        its component rows at the return type, and a ``@Nat`` return's
        narrowing rows, one per leaf code generation guards."""
        if ret_ty is None:
            return
        # A leaf of type `Never` (a `throw`) yields no value, so it is no
        # row; a body that yields none has no return row at all.
        if isinstance(ret_ty, RefinedType):
            if not self._yields_nothing(body):
                self.add("refine_bind", body, target=ret_ty,
                         guard=self._refinement_guardable(ret_ty),
                         evaluation=RETURN)
        elif _is_nat(ret_ty):
            for leaf in return_leaves(body):
                if (not self._yields_nothing(leaf)
                        and self.narrows_nat(leaf)):
                    self.add("nat_bind", leaf, target=NAT, evaluation=RETURN)
        self._component_entry_rows(te, _strip(ret_ty), (), evaluation=RETURN)

    def _refinement_guardable(
        self, ty: RefinedType, construction: bool = False,
    ) -> Guard:
        if isinstance(ty.base, RefinedType):
            return unguarded(REASON_NESTED_REFINEMENT)
        b = _strip(ty)
        if isinstance(b, PrimitiveType) and b.name == "Unit":
            return unguarded(REASON_ERASED_BASE)
        if isinstance(b, FunctionType) and self._inline_base(ty):
            # `naming.refinement_binder_parts` names no binder for a base
            # written inline (`{ @fn(A -> B) … | P }`), so the guard's
            # lowering has nothing to bind the predicate to; an alias base
            # (`{ @F | P }`) names one, and is guarded.
            return unguarded(REASON_FUNCTION_BASE)
        if (isinstance(b, AdtType) and b.name == "Future" and b.type_args
                and _strip(b.type_args[0]) == PrimitiveType("Unit")):
            return unguarded(REASON_ERASED_BASE)
        if construction and not (
                isinstance(b, PrimitiveType)
                and b.name in narrowing.REFINED_CONSTRUCTION_SCALAR_BASES):
            return unguarded(REASON_NON_SCALAR_STORE)
        return CHECK

    def _written(self, arg: ast.Expr) -> None:
        """Mark *arg*, and its value leaves, as checked against the
        refinement as written (:meth:`_guard_at`)."""
        self._written_args.add(id(arg))
        self._written_args.update(
            id(leaf) for leaf in narrowing.value_leaves(arg))

    def _guard_at(
        self, e: ast.Node, ty: RefinedType, construction: bool = False,
    ) -> Guard:
        """:meth:`_refinement_guardable` for a value held to *ty* at *e*,
        where a value whose check binds the refinement as written (a closure
        argument, a `set_add` element, a `map_insert` key) is checked only
        against a type :func:`guard_type_expr` writes (#1861)."""
        guard = self._refinement_guardable(ty, construction=construction)
        if (guard.check and id(e) in self._written_args
                and guard_type_expr(ty, self.written()) is None):
            return unguarded(REASON_UNWRITTEN)
        return guard

    def _inline_base(self, ty: RefinedType) -> bool:
        """Whether *ty*'s refinement is written over a base that is no
        type name, by the written refinement whose predicate it carries."""
        found = self.written().get(id(ty.predicate))
        return (found is not None
                and not isinstance(found[0].base_type, ast.NamedType))

    def written(self) -> dict[int, tuple[ast.RefinementType, frozenset[str]]]:
        """Every refinement the program writes, by its predicate's
        identity, with the type parameters of the declarations it is
        written in (:func:`guard_type_expr`)."""
        if self._refinement_bases is None:
            found: dict[int, tuple[ast.RefinementType, frozenset[str]]] = {}
            seen: set[int] = set()

            def visit(node: object, params: frozenset[str]) -> None:
                if isinstance(node, ast.RefinementType):
                    found[id(node.predicate)] = (node, params)
                if isinstance(node, ast.Node):
                    if id(node) in seen:
                        return
                    seen.add(id(node))
                    params = params | frozenset(
                        getattr(node, "type_params", None)
                        or getattr(node, "forall_vars", None) or ())
                    for name in node.__dataclass_fields__:
                        visit(getattr(node, name), params)
                elif isinstance(node, (tuple, list)):
                    for item in node:
                        visit(item, params)

            linked = self.typed.linked
            none: frozenset[str] = frozenset()
            visit(linked.program, none)
            for mod in linked.modules:
                visit(mod.program, none)
            visit(self.typed.prelude, none)
            for inst in self.typed.instances:
                visit(inst.clone, none)
            # A checker type holds its predicate as the program writes it,
            # and the link step rebuilds a predicate that names a
            # constructor or a function (`match @Pt.0 { MkPt(@Int) -> … }`):
            # such a predicate is found by its written node too, and answers
            # with the linked refinement code generation compiles (#1861).
            twins = binding.linked_twins(self.typed.program, linked.program)
            for mod, lmod in zip(self.typed.modules, linked.modules):
                binding.linked_twins(mod.program, lmod.program, twins)
            for written_id, twin in twins.items():
                if id(twin) in found:
                    found.setdefault(written_id, found[id(twin)])
            self._refinement_bases = found
        return self._refinement_bases

    # -- the walk -------------------------------------------------------

    def walk(
        self, expr: object, d: ast.FnDecl | None, handed: Type | None = None,
        in_contract: bool = False, in_closure: bool = False,
        under_join: bool = False, store: bool = False,
        inplace: Type | None = None, fallback: bool = False,
        nat_handed: Type | None = None,
    ) -> None:
        """List the rows under *expr*.

        Two requirements reach a node from above.  *handed* is the one a
        refinement row reads: the component an enclosing construction or
        join holds *expr* to, of the construction's recorded target or,
        with *fallback*, of its own type (it recorded no target), which a
        target the checker recorded at *expr* itself overrides.
        *nat_handed* is the one a `Nat` row reads, code generation's
        (:mod:`vera.wasm.coercion`): handed down only along the differing
        tree of the enclosing requirement, so a node below no position of
        it reads its own recorded target.  *store* marks a construction's
        component.  *inplace* is the component type the store of *expr*
        reads for itself: its construction's own target's, or the one a
        `Tuple` argument, an array-literal element or a ``map_insert``
        value hands through the joins to the `Tuple`, literal or
        ``map_insert`` it reaches (code generation's hand-down, #1606); a
        component the requirement makes a `Nat` that its store does not
        read as one is a composite coercion's (`Row.handed`)."""
        if not isinstance(expr, ast.Node):
            return
        if isinstance(expr, (ast.AssumeExpr, ast.TypeExpr, ast.Pattern)):
            return
        if (fallback and isinstance(expr, ast.Expr)
                and self.target(expr) is not None):
            handed, fallback = None, False
        if isinstance(expr, ast.Expr):
            self.expr_rows(expr, handed, nat_handed, in_closure, under_join,
                           store, store and not _is_nat(inplace))
        if isinstance(expr, ast.LetStmt):
            # The checker synthesises a `let`'s value against the declared
            # type and records it as the value's target
            # (`vera/checker/expressions.py`, `_check_let`), and `expr_rows`
            # reads that target where nothing is handed: the hand-down is
            # the target (838 lets of the corpus and the instruments).
            let_ty = self.sem(expr.type_expr)  # pragma: no mutate — equivalent, as above
            self.walk(
                expr.value, d,
                handed=self.target(expr.value) or let_ty,  # pragma: no mutate — equivalent, as above
                in_closure=in_closure,
            )
            return
        if isinstance(expr, ast.LetDestruct):
            self.walk(expr.value, d, in_closure=in_closure)
            self.destructure_rows(expr)
            return
        if (isinstance(expr, (ast.MatchExpr, ast.IfExpr, ast.Block, ast.HandleExpr))
                and handed is None):
            handed = self.target(expr)
        # A join hands the requirement, and the store's own component type,
        # to its value leaves; the `Nat` requirement only where a position
        # of its differing tree lies below the join.
        joined = handed is not None
        nat_join: Type | None = None
        if isinstance(expr, ast.Expr):
            nat_req = self._nat_requirement(expr, nat_handed, handed)
            if nat_req is not None and not self._coerces_nothing(expr, nat_req):
                nat_join = nat_req
        if isinstance(expr, ast.MatchExpr):
            self.walk(expr.scrutinee, d, in_closure=in_closure)
            for arm in expr.arms:
                self.pattern_rows(expr.scrutinee, arm.pattern)
                self.walk(arm.body, d, handed=handed, in_closure=in_closure,
                          under_join=joined, store=store, inplace=inplace,
                          fallback=fallback, nat_handed=nat_join)
            return
        if isinstance(expr, ast.IfExpr):
            self.walk(expr.condition, d, in_closure=in_closure)
            self.walk(expr.then_branch, d, handed=handed, in_closure=in_closure,
                      under_join=joined, store=store, inplace=inplace,
                      fallback=fallback, nat_handed=nat_join)
            if expr.else_branch is not None:
                self.walk(expr.else_branch, d, handed=handed,
                          in_closure=in_closure, under_join=joined,
                          store=store, inplace=inplace, fallback=fallback,
                          nat_handed=nat_join)
            return
        if isinstance(expr, ast.Block):
            for s in expr.statements:
                self.walk(s, d, in_closure=in_closure)
            if expr.expr is not None:
                self.walk(expr.expr, d, handed=handed, in_closure=in_closure,
                          under_join=joined, store=store, inplace=inplace,
                          fallback=fallback, nat_handed=nat_join)
            return
        if isinstance(expr, ast.HandleExpr):
            # A `handle` yields its body's value, or a non-resuming clause's
            # (`narrowing.handle_value_exprs`), the fourth join: the
            # requirement is handed there as through the other three, and
            # its rows are checks as theirs are: code generation checks a
            # construction by its own row (#1834) and an `apply_fn`
            # argument at its leaves (#1889), inside a handle as outside.
            self.handle_rows(expr, d, in_closure,
                             handed=handed if joined else None,
                             under_join=joined, store=store,
                             # A construction's own component type and its
                             # target-less fallback: a handle's value is a
                             # leaf whose target the checker records, which
                             # overrides both (measured, the #1542 hunt).
                             inplace=inplace,  # pragma: no mutate
                             fallback=fallback,  # pragma: no mutate
                             nat_handed=nat_join)
            return
        if isinstance(expr, ast.AnonFn):
            # A closure is lifted and compiled once, as a function of its
            # own whose body is evaluated as a body is, wherever it is
            # written: inside a measure or a predicate lowered at several
            # sites, its rows are listed once, in the body's evaluation.
            # A quantifier's predicate is the exception: its body is
            # lowered inline, in the quantifier's own evaluation.
            inline = id(expr) in self._inline_closures
            key = ObligationTable._key(expr)
            if not inline:
                if key in self._closures_listed:
                    return
                self._closures_listed.add(key)
            self._evaluation.append(self._evaluation[-1] if inline else BODY)
            try:
                rty = self.sem(expr.return_type)
                for p in expr.params:
                    self._entry_rows(p, self.sem(p))
                self._boundary_rows(expr.body, expr.return_type)
                self.walk(expr.body, d, handed=rty, in_closure=True,
                          under_join=True)
                self._return_rows(expr.return_type, rty, expr.body)
            finally:
                self._evaluation.pop()
            return
        if isinstance(expr, (ast.ForallExpr, ast.ExistsExpr)):
            self._quantifier_layer_rows(expr)
            self._inline_closures.add(id(expr.predicate))
        req_here = handed
        from_own_type = fallback
        if req_here is None and isinstance(expr, ast.Expr):
            req_here = self.target(expr)
            if req_here is None:
                # A construction with no recorded target hands its children
                # its own declared component types; a child's own recorded
                # target overrides that (`fallback`).
                req_here = self.sem(expr)
                from_own_type = True
        comps = (self._construction_components(expr, req_here)
                 if req_here is not None and isinstance(expr, ast.Expr) else None)
        # The `Nat` requirement is handed down along its differing tree
        # alone (code generation's descent): a child below no position of
        # it reads its own recorded target.
        nat_comps: dict[int, Type] | None = None
        if isinstance(expr, ast.Expr):
            nat_req = self._nat_requirement(expr, nat_handed, handed)
            if nat_req is not None and not self._coerces_nothing(expr, nat_req):
                nat_comps = self._construction_components(expr, nat_req)
        # The component types the construction's own store reads (#1606's
        # hand-down): its recorded target, else what a `Tuple` argument, an
        # array-literal element or a `map_insert` value handed a `Tuple`, a
        # literal or a `map_insert` through the joins; a user constructor
        # reads its own target or declaration alone.
        in_comps: dict[int, Type] | None = None
        if comps is not None and isinstance(expr, ast.Expr):
            own = self.target(expr)
            if own is None:
                if _reads_hand_down(expr):
                    own = inplace
                elif not isinstance(expr, ast.ArrayLit):
                    own = self.sem(expr)
            in_comps = (self._construction_components(expr, own)
                        if own is not None else None)
        for child in fold.children(expr):
            h = comps.get(id(child)) if comps is not None else None
            if h is None:
                # A `get` clause's tail `resume(x)` (`_clause_rows`): the
                # checker types `x` at the cell and records it as its
                # target, which `expr_rows` reads where nothing is handed
                # (391 resumes of the corpus and the instruments).
                h = self._handed_override.get(id(child))  # pragma: no mutate — equivalent, as above
            child_store = (comps is not None and h is not None
                           and not self._is_receiver(expr, child))
            self.walk(
                child, d, handed=h, in_contract=in_contract,
                in_closure=in_closure, under_join=False, store=child_store,
                inplace=(in_comps.get(id(child)) if in_comps is not None
                         and child_store else None),
                fallback=from_own_type and h is not None
                and id(child) not in self._handed_override,
                nat_handed=(
                    nat_comps.get(id(child)) if nat_comps is not None
                    else self._handed_override.get(id(child))  # pragma: no mutate — equivalent: the override is the recorded target `expr_rows` reads (above)
                ))

    def _nat_requirement(
        self, expr: ast.Expr, nat_handed: Type | None, handed: Type | None,
    ) -> Type | None:
        """The type *expr*'s `Nat` rows are read from: the one its own
        channel hands it, else its recorded target, else the component the
        refinement channel hands it.  A node's rows and what the walk hands
        its children read this one answer: where the walk stopped at the
        target, a construction with none (an `async` in an insert below a
        refined alias) had a requirement its children were not held to."""
        if nat_handed is not None:
            return nat_handed
        target = self.target(expr)
        return target if target is not None else handed

    def _coerces_nothing(self, expr: ast.Expr, req: Type) -> bool:
        """Whether holding *expr* to *req* coerces no component below it: the
        requirement is its own type, or no position of the differing tree
        lies below the node (a refinement holds no position)."""
        sem = self.sem(expr)
        if sem is None or req == sem:
            return True
        required = _strip(req)
        if required is None:  # pragma: no cover — a type strips to a type
            return True
        tree = narrowing.differing_tree(base_type(sem), required,
                                        self.ftypes, self.ctors)
        return tree is None or tree.kind == "nat"

    def _construction_components(
        self, expr: ast.Expr, req: Type,
    ) -> dict[int, Type] | None:
        """The component of *req* each child of a construction is stored
        at; ``None`` for a node that is no construction."""
        b = _strip(req)
        out: dict[int, Type] = {}
        if isinstance(expr, ast.ConstructorCall):
            fs = self.ftypes(expr.name, b)
            if fs is None:
                return None
            for arg, f in zip(expr.args, fs):
                out[id(arg)] = f
            return out
        if isinstance(expr, ast.ArrayLit):
            if isinstance(b, AdtType) and b.name == "Array" and b.type_args:
                for e in expr.elements:
                    out[id(e)] = b.type_args[0]
                return out
            return None
        call = carriers.constructing_call(expr)
        if (call is not None and isinstance(expr, ast.FnCall)
                and isinstance(b, AdtType) and b.name == call.type_name):
            if call.receiver is not None:
                # The receiver holds the type's components and not its
                # head predicate: a non-empty map is built from an empty
                # one.
                out[id(expr.args[call.receiver])] = b
            for stored, index, _site in call.stores:
                out[id(expr.args[stored])] = b.type_args[index]
            return out
        return None

    @staticmethod
    def _is_receiver(expr: ast.Node, child: ast.Node) -> bool:
        """Whether *child* is the value the constructing call *expr* adds
        to, which it does not store."""
        call = (carriers.constructing_call(expr)
                if isinstance(expr, ast.Expr) else None)
        return (call is not None and call.receiver is not None
                and isinstance(expr, ast.FnCall)
                and child is expr.args[call.receiver])

    # -- rows at one expression -----------------------------------------

    def expr_rows(
        self, e: ast.Expr, handed: Type | None, nat_handed: Type | None,
        in_closure: bool, under_join: bool, store: bool,
        handed_only: bool = False,
    ) -> None:
        if isinstance(e, ast.BinaryExpr):
            self._binary_rows(e)
        elif isinstance(e, ast.UnaryExpr):
            if negation_obligated(e, self.sem(e.operand)):
                self.add("int_overflow", e)
        elif isinstance(e, ast.IndexExpr):
            self.add("index_bounds", e)
        elif isinstance(e, ast.AssertExpr):
            self.add("assert", e)
        elif isinstance(e, (ast.FnCall, ast.ModuleCall)):
            self.call_rows(e)
        elif isinstance(e, ast.QualifiedCall) and (
                definition := library_operations().get((e.qualifier, e.name))):
            # An operation the library defines is a call of the function
            # that defines it (spec §9.1.2).
            self._callee_rows(e, self.fn_decls.get(definition))
        elif (isinstance(e, ast.QualifiedCall)
                and call_name(e) in operation_domains()):
            self.add("call_pre", e)
        elif (isinstance(e, ast.QualifiedCall) and e.qualifier == "State"
                and e.name in ("get", "put")):
            self._register_op_call(e)
        # narrowings: the requirement is the handed component, else the
        # target; the `Nat` requirement its own channel's, else the target,
        # else the handed component
        req = handed if handed is not None else self.target(e)
        req_nat = self._nat_requirement(e, nat_handed, handed)
        sem = self.sem(e)
        # Once per evaluation: a measure re-evaluated at each tail call and
        # a predicate lowered by each guard hold the node's rows again.
        key = (ObligationTable._key(e), self._evaluation[-1])
        if req is None or sem is None or key in self.done:
            return
        self.done.add(key)
        if yields_no_value(sem):
            # A `throw` (or a join of them) yields no value: nothing to
            # prove a fact of, nothing to guard.
            return
        # A refined head is checked once, where the value reaches its
        # position (a `let`, an argument, a store, a return), whatever the
        # value's form (#1861): at the outermost join, never at a leaf
        # under one.
        if narrowing.flow_arms(e) is not None:
            # The head row stands at the join when some leaf differs; the
            # component rows stand at the leaves (the walk hands req down).
            if under_join:
                return
            leaves = [leaf for leaf in narrowing.value_leaves(e)
                      if not self._yields_nothing(leaf)]
            if isinstance(req, RefinedType):
                if any(not _same_refinement(self.sem(leaf), req)
                       for leaf in leaves):
                    self.add("refine_bind", e, target=req,
                             guard=self._guard_at(
                                 e, req, construction=store),
                             answer=self._boundary.get(id(e)))
            # A refinement over `Nat` takes the sign row beside its
            # predicate's, as a bare `Nat` does.
            # The sign is checked where the value narrows, a refined
            # formal's entry checking its predicate alone.
            if (_is_nat(req_nat) and self.narrows_nat_join(e)
                    and not (isinstance(req, RefinedType)
                             and id(e) in self._predicate_only)):
                # A join passed where no check is planted (`string_slice`
                # clamps, #475) is unguarded as a single value there is.
                reason = self._arg_reason.get(id(e))
                self.add("nat_bind", e, target=NAT, handed=handed_only,
                         guard=CHECK if reason is None else unguarded(reason))
            return
        if self._construction_components(e, req) is not None:
            # a construction: its components carry the requirement; the
            # head may still be refined over the construction's type
            if (isinstance(req, RefinedType) and not under_join
                    and not _same_refinement(sem, req)):
                self.add("refine_bind", e, target=req,
                         guard=self._guard_at(e, req, construction=store),
                         answer=self._boundary.get(id(e)))
            return
        if narrowing.holds_no_component(e):
            # A value with no component (`set_new()`, `map_new()`) meets
            # every requirement on a component, and not the head's own
            # predicate: binding it at a refinement is the narrowing it is
            # (#1684, where a context first types such a call).
            if (isinstance(req, RefinedType) and not under_join
                    and not _same_refinement(sem, req)):
                self.add("refine_bind", e, target=req,
                         guard=self._guard_at(
                             e, req, construction=store),
                         answer=self._boundary.get(id(e)))
            return
        assert req_nat is not None  # noqa: S101 — `req` stands in above
        self.narrowing_rows(e, sem, req, req_nat, head=not under_join,
                            store=store, handed_only=handed_only)

    def _binary_rows(self, e: ast.BinaryExpr) -> None:
        lt, rt = self.sem(e.left), self.sem(e.right)
        if e.op in (ast.BinOp.DIV, ast.BinOp.MOD):
            if (rt is not None and _strip(rt) == FLOAT64) or (
                    lt is not None and _strip(lt) == FLOAT64):
                return
            self.add("div_zero", e)
            if e.op == ast.BinOp.DIV and self._quotient_can_overflow(e, lt, rt):
                self.add("int_overflow", e)
        elif e.op in (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL):
            if e.op == ast.BinOp.SUB and narrowing.is_guarded_nat_subtraction(
                    e, self.is_nat_expr):
                self.add("nat_sub", e)
                return
            kinds: list[str | None] = []
            for s in (lt, rt):
                if s is None:
                    kinds.append("Int")
                elif _is_nat(s):
                    kinds.append("Nat")
                elif _is_int(s):
                    kinds.append("Int")
                else:
                    kinds.append(None)
            if None not in kinds and not (
                    e.op == ast.BinOp.SUB and kinds == ["Nat", "Nat"]):
                self.add("int_overflow", e)

    def _quotient_can_overflow(
        self, e: ast.BinaryExpr, lt: Type | None, rt: Type | None,
    ) -> bool:
        if _is_nat(lt) or _is_nat(rt):
            return False
        if isinstance(e.right, ast.IntLit):
            return False
        if (isinstance(e.right, ast.UnaryExpr) and e.right.op == ast.UnaryOp.NEG
                and isinstance(e.right.operand, ast.IntLit)
                and e.right.operand.value != 1):
            return False
        return True

    def _boundary_formal(self, pty: Type | None) -> bool:
        """Whether a formal of type *pty* has entry rows an argument's rows
        are answered by: a refinement at its head or inside it, or a
        `Tuple` (whose `Nat` components the entry decomposes)."""
        if isinstance(pty, RefinedType) or self._contains_refinement(pty):
            return True
        base = _strip(pty)
        return isinstance(base, AdtType) and base.name == "Tuple"

    def _register_op_call(self, e: ast.Expr) -> None:
        """A `get` or `put` written in a `State` handler's body is the
        innermost such handler's operation, and the site its clause for
        the operation is inlined at."""
        if self._handler_stack:
            self._handled.setdefault(id(self._handler_stack[-1]), []).append(
                (e, self._evaluation[-1]))

    def _callee_rows(
        self, e: ast.FnCall | ast.ModuleCall | ast.QualifiedCall,
        callee: ast.FnDecl | None,
    ) -> None:
        """The rows of a call of the declared function *callee*: a
        ``call_pre`` for each `requires` it writes, answered by the check in
        its prologue.  None for a function the module does not hold (a call
        inside an `assume`, which is never lowered)."""
        if callee is None:
            return
        self.callees[ObligationTable._key(e)] = callee
        # a refined formal's check is the callee's entry guard
        for arg, p in zip(e.args, callee.params):
            if self._boundary_formal(self.sem(p)):
                self._boundary.setdefault(id(arg), p)
                for leaf in narrowing.value_leaves(arg):
                    self._boundary.setdefault(id(leaf), p)
        for c in callee.contracts:
            if isinstance(c, ast.Requires) and not self._trivial(c):
                self.add("call_pre", e, answer=c)

    def call_rows(self, e: ast.FnCall | ast.ModuleCall) -> None:
        name = e.name
        is_builtin = name not in self.fn_decls
        if isinstance(e, ast.FnCall) and is_builtin and name in ("get", "put"):
            self._register_op_call(e)
        if isinstance(e, ast.FnCall) and is_builtin and name == "throw":
            for arg in e.args:
                self._predicate_only.add(id(arg))
                for leaf in narrowing.value_leaves(arg):
                    self._predicate_only.add(id(leaf))
        if isinstance(e, ast.FnCall) and is_builtin and len(e.args) == 1:
            if name in FLOAT_CONVERSIONS:
                self.add("float_to_int_domain", e)
            elif name == "abs":
                self.add("int_overflow", e)
        decl = self.fn_decls.get(name)
        callee: ast.FnDecl | None = decl
        inst = self.typed.call_target(e)
        if inst is not None and inst.clone is not None:
            callee = inst.clone
        if callee is not None:
            self._callee_rows(e, callee)
            return
        if isinstance(e, ast.FnCall) and name == "apply_fn" and e.args:
            closure = e.args[0]
            if isinstance(closure, ast.AnonFn):
                for arg, p in zip(e.args[1:], closure.params):
                    if self._boundary_formal(self.sem(p)):
                        self._boundary.setdefault(id(arg), p)
                        for leaf in narrowing.value_leaves(arg):
                            self._boundary.setdefault(id(leaf), p)
            # Any other operand (a slot, a call's result, a join, an index)
            # is a function value whose closure can be wider than its type
            # (spec §2.8 rule 5), so its entry need not check the type's
            # parameter: an argument's rows are the call's own, checked at
            # the call against the function type's parameter (spec §6.7;
            # #1861, #1885).
            for arg in e.args[1:]:
                if id(arg) not in self._boundary:
                    self._written(arg)
                    self._apply_args.add(id(arg))
                    self._apply_args.update(
                        id(leaf) for leaf in narrowing.value_leaves(arg))
        if isinstance(e, ast.FnCall) and name in WRITTEN_STORES:
            self._written(e.args[WRITTEN_STORES[name]])
        if isinstance(e, ast.FnCall) and name in NAT_ARG_UNGUARDED_BUILTINS:
            for arg in e.args:
                self._arg_reason.setdefault(id(arg), REASON_STRING_SLICE)
        if isinstance(e, ast.FnCall) and name in builtin_domain_names():
            self.add("call_pre", e)

    def narrowing_rows(
        self, e: ast.Expr, sem: Type, req: Type, req_nat: Type, head: bool,
        store: bool, handed_only: bool = False,
    ) -> None:
        """The rows of a value held to *req* (its refinement rows) and to
        *req_nat* (its `Nat` rows: the head's sign, the positions of the
        differing tree below it)."""
        boundary = self._boundary.get(id(e))
        if head:
            if isinstance(req, RefinedType):
                if not _same_refinement(sem, req):
                    self.add("refine_bind", e, target=req,
                             guard=self._guard_at(e, req, construction=store),
                             answer=boundary)
            # A refinement over `Nat` takes the sign row beside its
            # predicate's, as a bare `Nat` does.
            if (_is_nat(req_nat) and self.narrows_nat(e)
                    and not (isinstance(req, RefinedType)
                             and id(e) in self._predicate_only)):
                reason = self._arg_reason.get(id(e))
                # The sign is checked where the value narrows, a refined
                # formal's entry checking its predicate alone.
                self.add("nat_bind", e, target=NAT,
                         guard=CHECK if reason is None else unguarded(reason),
                         handed=handed_only)
        # components
        required = _strip(req_nat)
        tree = (narrowing.differing_tree(base_type(sem), required,
                                         self.ftypes, self.ctors)
                if required is not None else None)
        if tree is not None and tree.kind != "nat":
            self._tree_rows(tree, e, boundary=boundary)
        for p, rty in self._refined_paths(_strip(req), _strip(sem), ()):
            tuple_path = all(s.startswith("Tuple.") for s in p)
            # Rule 2 (spec §2.6.5): code generation checks a tuple
            # component only where it takes the tuple apart, at a boundary
            # (an entry, a return) and an `apply_fn` argument; at every
            # other position (a `let`, a join, a store, a `put`, a
            # `throw`) the row is disclosed (#1861, #1897).  A recursive
            # position's row (its target a data type, #1930) has a
            # constructor step on its path, so it is never a tuple's.
            decomposed = boundary is not None or id(e) in self._apply_args
            guard = (unguarded(REASON_INSIDE_PAYLOAD)
                     if not tuple_path or not isinstance(rty, RefinedType)
                     else self._guard_at(e, rty) if decomposed and not store
                     else unguarded(REASON_TUPLE_UNDECOMPOSED))
            self.add("refine_bind", e, target=rty, path=p, whole=_strip(req),
                     guard=guard, answer=boundary, answer_path=p)

    def _tree_rows(
        self, tree: narrowing.Coercion, node: ast.Node, *,
        boundary: ast.TypeExpr | None = None, source: Source | None = None,
    ) -> None:
        """The ``Nat`` positions of one differing tree, as rows at *node*:
        the first is the walk's own check and carries the tree the walk
        reads, the rest are answered by it, bar a tuple position a
        boundary's entry row answers."""
        walk_row: int | None = None
        covered: set[tuple[int, ...]] = set()
        for p in self._nat_paths(tree, ()):
            tuple_path = all(step.startswith("Tuple.") for step in p)
            if tuple_path and boundary is not None:
                covered.add(tuple(int(step.split(".")[1]) for step in p))
                self.add("nat_bind", node, target=NAT, path=p,
                         source=source,  # pragma: no mutate — equivalent: the one caller that hands a boundary (`narrowing_rows`) hands no source, so source is None here
                         answer=boundary, answer_path=p)
                continue
            row_id = self.add("nat_bind", node, target=NAT, path=p,
                              source=source, answer_row=walk_row)
            if walk_row is None:
                walk_row = row_id
        if walk_row is not None:
            walked = narrowing.without_paths(tree, frozenset(covered))
            if walked is None:  # pragma: no cover — a walk row has a position
                raise AssertionError("a walk row with no tree")
            self.rows[walk_row] = replace(self.rows[walk_row], tree=walked)

    def _nat_paths(
        self, tree: narrowing.Coercion, prefix: tuple[str, ...],
    ) -> Iterator[tuple[str, ...]]:
        if tree.kind == "nat":
            yield prefix
            return
        if tree.kind == "again":
            return
        for ctor, i, child in tree.parts:
            step = (carriers.argument_step(tree.target, i)
                    if ctor in ("", "key", "value") else f"{ctor}.{i}")
            yield from self._nat_paths(child, prefix + (step,))

    def _refined_paths(
        self, req: Type | None, sem: Type | None, prefix: tuple[str, ...],
        seen: frozenset[str] = frozenset(),
    ) -> Iterator[tuple[tuple[str, ...], Type]]:
        """Positions below the head where *req* holds a refinement *sem*
        does not, each with the type the position is held to: the
        refinement, or at a recursive position the data type itself.

        A recursive position (a data type the walk has entered above it)
        is not walked again: the walk would not end.  It is held to its
        data type whole (#1930, spec §2.6.4), the one row standing for
        every level below it, where *sem* does not already state there
        every refinement *req* does (`_differs_below`).  A value of the
        same type at the position has no row.

        A type below which nothing differs is not walked: a walk takes
        every path through types that name each other, and the paths
        multiply with each type (#1731).  So every path taken ends in a
        row."""
        if not isinstance(req, AdtType) or not self._differs_below(req, sem):
            return
        key = repr(req)
        if key in seen:
            yield prefix, req
            return
        for step, comp, scomp in self._components(req, sem):
            if isinstance(comp, RefinedType) and not _same_refinement(scomp, comp):
                yield (*prefix, step), comp
            yield from self._refined_paths(
                _strip(comp), _strip(scomp), (*prefix, step), seen | {key})

    def _differs_below(self, req: Type | None, sem: Type | None) -> bool:
        """Whether a position below the head of *req*, at any depth, holds
        a refinement the source type *sem* does not hold there.

        Each pair of types, the target's and the source's, is visited once.
        The pair, and not the target alone: a source whose instantiation
        comes round more slowly than the target's (mutually recursive types
        that rotate their parameters) differs only where the pair has not
        repeated yet.  The pairs are finite, as every instance a checked
        data type reaches is (E129)."""
        visited: set[tuple[str, str]] = set()
        if self._difference_reachable(req, sem, visited):
            return True
        # Nothing was found from any pair visited, so each has the answer.
        self._differing.update(dict.fromkeys(visited, False))
        return False

    def _difference_reachable(
        self, req: Type | None, sem: Type | None,
        visited: set[tuple[str, str]],
    ) -> bool:
        """One step of `_differs_below`'s walk, *visited* shared by every
        step of the call.  True is remembered for the pair; False is the
        caller's to remember, since a pair met again inside its own walk
        answers False there whatever the walk goes on to find."""
        if not isinstance(req, AdtType):
            return False
        pair = (repr(req), repr(sem))
        known = self._differing.get(pair)
        if known is not None:
            return known
        if pair in visited:
            return False
        visited.add(pair)
        if any((isinstance(comp, RefinedType)
                and not _same_refinement(scomp, comp))
               or self._difference_reachable(
                   _strip(comp), _strip(scomp), visited)
               for _step, comp, scomp in self._components(req, sem)):
            self._differing[pair] = True
            return True
        return False

    def _components(
        self, req: AdtType, sem: Type | None,
    ) -> Iterator[tuple[str, Type, Type | None]]:
        """The positions one level below *req*, each with its step, its type
        and the type the source *sem* has there (``None`` where it has
        none): a `Tuple`'s components, a container's elements, and every
        constructor's fields."""
        source = sem if isinstance(sem, AdtType) else None
        have = ({p.step: p.type for p in carriers.positions_below(
                    source, self.ftypes, self.ctors)}
                if source is not None else {})
        for p in carriers.positions_below(req, self.ftypes, self.ctors):
            yield p.step, p.type, have.get(p.step)

    # -- binders --------------------------------------------------------

    def pattern_rows(self, scrutinee: ast.Expr, pattern: ast.Pattern) -> None:
        if isinstance(pattern, ast.BindingPattern):
            declared = self.sem(pattern.type_expr)
            matched = self.sem(pattern)
            if declared is None or matched is None:  # pragma: no mutate — equivalent: a binder the checker typed has its matched type too (0 binders with one and not the other)
                return
            source = Source(scrutinee)
            if isinstance(declared, RefinedType):
                # A refined bind is guarded ungated, as code generation
                # always has (#765): the field's refinement is no fact
                # unless its producer was checked, which a payload's
                # entry is not.
                self.add("refine_bind", pattern, target=declared,
                         guard=self._refinement_guardable(declared),
                         source=source)
            elif _is_nat(declared) and self.narrows_nat(scrutinee):
                self.add("nat_bind", pattern, target=NAT, source=source)
            for tree in narrowing.value_coercion(
                    scrutinee, declared, self.effective, self.ftypes,
                    self.ctors, self.narrows_nat):
                self._tree_rows(tree, pattern, source=source)
            self._binder_path_rows(pattern, declared, source)
            return
        if not isinstance(pattern, ast.ConstructorPattern):
            return
        steps = {id(sub): here for sub, here in _pattern_steps(pattern)}
        for te, sources, i, ctor_name in narrowing.pattern_binding_sources(
                scrutinee, pattern, self.typed.field_is_generic):
            sub = self._binder_of(pattern, te)
            if sub is None:
                continue
            declared = self.sem(te)
            if declared is None:
                continue
            source = Source(scrutinee, steps.get(id(sub), ()))
            if isinstance(declared, RefinedType):
                # A refined bind is guarded ungated, as code generation
                # always has (#765): the field's refinement is no fact
                # unless its producer was checked, which a payload's
                # entry is not.
                self.add("refine_bind", sub, target=declared,
                         guard=self._refinement_guardable(declared),
                         source=source)
            elif _is_nat(declared):
                def leaf_is_nat(leaf: narrowing.ComponentSource, idx: int,
                                _c: str = ctor_name) -> bool | None:
                    return narrowing.declared_component_is_nat(
                        leaf, idx, _c, self.sem, self.ftypes, _is_nat)
                if narrowing.component_narrows(sources, i, self.narrows_component, leaf_is_nat):
                    self.add("nat_bind", sub, target=NAT, source=source)
            for tree in narrowing.component_coercion(
                    sources, i, ctor_name, declared, self.effective, self.sem,
                    self.ftypes, self.ctors, self.narrows_nat):
                self._tree_rows(tree, sub, source=source)  # pragma: no mutate — equivalent: a composite walk's row is found by its node, and the verifier's lookups by source (`_rows_taking`, `_value_rows`) never take it (589 programs verify alike with source None)
            self._binder_path_rows(sub, declared, source)

    def _binder_path_rows(
        self, binder: ast.Node, declared: Type, source: Source,
    ) -> None:
        """Rule 1 (#1542, spec §2.6.4): a binder gives its component the
        declared type at every path below the head, so each refinement the
        declared type writes there and the component's own type does not is
        a row at the binder, unguarded (a binder's check reads the head
        alone).  The verifier records it from its source (the value the
        binder takes apart, along the source's steps)."""
        if isinstance(_written_component(source), (
                ast.ConstructorCall, ast.NullaryConstructor, ast.ArrayLit)):
            # A component constructed at its place: the hand-down holds that
            # construction's components to the declared type, a row at each.
            # A construction reached through a join or a block is not handed
            # down at a binder, so the binder's own row stands for it.
            return
        sem = self._source_type(source)
        for p, rty in self._refined_paths(_strip(declared), _strip(sem), ()):
            self.add("refine_bind", binder, target=rty, path=p,
                     guard=unguarded(REASON_BELOW_BINDER), source=source)

    def _source_type(self, source: Source) -> Type | None:
        """The type of the component *source* names: its value's, taken
        apart along its steps; ``None`` where a step names no field."""
        ty: Type | None = self.sem(source.value)
        for ctor, i in source.steps:
            base = _strip(ty)
            if isinstance(base, AdtType) and base.name == "Tuple":
                ty = base.type_args[i] if i < len(base.type_args) else None
                continue
            fields = self.ftypes(ctor, base) if base is not None else None
            ty = fields[i] if fields is not None and i < len(fields) else None
        return ty

    @staticmethod
    def _binder_of(
        pattern: ast.ConstructorPattern, te: ast.TypeExpr,
    ) -> ast.BindingPattern | None:
        for n in pattern_nodes(pattern):
            if isinstance(n, ast.BindingPattern) and n.type_expr is te:
                return n
        return None

    def destructure_rows(self, stmt: ast.LetDestruct) -> None:
        src_ty = _strip(self.sem(stmt.value))
        ctor_name = self._destructure_ctor(stmt, src_ty)
        tuple_shape = stmt.constructor == "Tuple"

        def ctor_matches(n: str) -> bool:
            if ctor_name is None:
                return (n == "Tuple") == tuple_shape
            return n == ctor_name or ((n == "Tuple") == tuple_shape)

        for i, te in enumerate(stmt.type_bindings):
            declared = self.sem(te)
            if declared is None:
                continue
            sources = narrowing.component_sources(
                stmt.value, i, ctor_matches, self.typed.field_is_generic)
            source = Source(stmt.value, ((ctor_name or stmt.constructor, i),))
            if isinstance(declared, RefinedType):
                # A refined bind is guarded ungated, as code generation
                # always has (#765): the field's refinement is no fact
                # unless its producer was checked, which a payload's
                # entry is not.
                self.add("refine_bind", te, target=declared,
                         guard=self._refinement_guardable(declared),
                         source=source)
            elif _is_nat(declared) and ctor_name is not None:
                def leaf_is_nat(leaf: narrowing.ComponentSource, idx: int,
                                _c: str = ctor_name) -> bool | None:
                    return narrowing.declared_component_is_nat(
                        leaf, idx, _c, self.sem, self.ftypes, _is_nat)
                if narrowing.component_narrows(sources, i, self.narrows_component, leaf_is_nat):
                    self.add("nat_bind", te, target=NAT, source=source)
            if ctor_name is not None:
                for tree in narrowing.component_coercion(
                        sources, i, ctor_name, declared, self.effective,
                        self.sem, self.ftypes, self.ctors, self.narrows_nat):
                    self._tree_rows(tree, te, source=source)
            self._binder_path_rows(te, declared, source)

    def _destructure_ctor(self, stmt: ast.LetDestruct, src_ty: Type | None) -> str | None:
        if stmt.constructor == "Tuple":
            return "Tuple"
        if isinstance(src_ty, AdtType):
            names = self.ctors(src_ty.name)
            if names:
                if stmt.constructor in names:
                    return stmt.constructor
                if len(names) == 1:
                    return names[0]
                return None
        return stmt.constructor

    def handle_rows(self, expr: ast.HandleExpr, d: ast.FnDecl | None,
                    in_closure: bool, *, handed: Type | None,
                    under_join: bool, store: bool,
                    inplace: Type | None, fallback: bool,
                    nat_handed: Type | None,
                    ) -> None:
        """The rows of a `handle`: its initial value's, its body's and its
        clauses'.  The handle's value (its body's, and a non-resuming `Exn`
        clause's) is a join's leaf: it is handed the requirement and the
        `Nat` requirement (*nat_handed*) as a block's tail is.  `walk`, the
        one caller, passes every keyword."""
        eff = expr.effect
        # Every handle the table meets is a built-in effect named with its
        # cell or payload type: a qualified effect is refused at check
        # (E330), `State` or `Exn` written bare (E337, both in
        # `vera/checker/control.py`), a user effect's handler (E340).
        cell: Type | None = None  # pragma: no mutate — equivalent: the default is always replaced (above)
        if (isinstance(eff, ast.EffectRef)
                and eff.type_args  # pragma: no mutate — equivalent: both operands hold for every handle the table meets (E330, E337, E340 above), so `or` reads the same
        ):
            cell = self.sem(eff.type_args[0])
        is_state = isinstance(eff, ast.EffectRef) and eff.name == "State"
        if expr.state is not None:
            self.walk(expr.state.init_expr, d,
                      handed=(cell or self.target(expr.state.init_expr)
                              or self.sem(expr.state.type_expr)),
                      in_closure=in_closure)
        if is_state:
            self._handler_stack.append(expr)
        value: dict[str, Any] = dict(
            handed=handed, under_join=under_join, store=store,
            # As at `walk`'s hand-in: the leaf's recorded target overrides
            # both (measured, the #1542 hunt).
            inplace=inplace,  # pragma: no mutate
            fallback=fallback,  # pragma: no mutate
            nat_handed=nat_handed)
        try:
            # `d` and `in_closure` are passed down the walk and read by no
            # row (the tables of the corpus, the #1542 instrument and probes
            # with a recursive call and a closure inside a handle are equal
            # with either one None or dropped).
            self.walk(
                expr.body,
                d,  # pragma: no mutate — equivalent, as above
                in_closure=in_closure,  # pragma: no mutate — equivalent, as above
                **value,
            )
        finally:
            if is_state:
                self._handler_stack.pop()
        handled = self._handled.pop(id(expr), []) if is_state else []
        for clause in expr.clauses:
            if not is_state:
                # An `Exn` clause compiles once, where the handler stands.
                # One that resumes nowhere yields the handle's value, and is
                # handed its requirement as the body is.
                yields = handed is not None and not any(
                    narrowing.is_resume(n) for n in fold.walk(clause.body)
                    if isinstance(n, ast.Expr))
                self._clause_rows(clause, cell, eff, d, in_closure,
                                  value=value if yields else None)
                continue
            # A `State` clause is inlined at each operation call of its
            # handler's body (`vera.wasm.calls_handlers`): its rows are
            # listed once per site, under that site's evaluation (a chain,
            # since a clause body inlined inside another's copy is a copy
            # per copy of the outer one).  A clause no call inlines runs
            # nowhere: its rows are listed once and no check evaluates them.
            sites = [(call, ev) for call, ev in handled
                     if getattr(call, "name", None) == clause.op_name]
            if not sites:
                self._evaluation.append(("clause",))
                self._unevaluated.append(REASON_CLAUSE_NOT_INLINED)
                try:
                    self._clause_rows(clause, cell, eff, d, in_closure)
                finally:
                    self._unevaluated.pop()
                    self._evaluation.pop()
                continue
            for call, ev in sites:
                chain = ev[1:] if ev and ev[0] == "clause" else ()
                self._evaluation.append(("clause", *chain, call.node_id))
                try:
                    self._clause_rows(clause, cell, eff, d, in_closure)
                finally:
                    self._evaluation.pop()

    def _clause_rows(
        self, clause: ast.HandlerClause, cell: Type | None,
        eff: ast.EffectRefNode, d: ast.FnDecl | None, in_closure: bool,
        value: dict[str, Any] | None = None,
    ) -> None:
        """One copy of a handler clause: its binder's rows, its body's, and
        its `with` update's; *value* is the handle's requirement where the
        clause's body is the handle's value."""
        if (clause.params and isinstance(eff, ast.EffectRef) and eff.type_args
                and (eff.name, clause.op_name) in (("Exn", "throw"), ("State", "put"))):
            self._clause_binder_rows(clause, cell)
        if (clause.op_name == "get" and isinstance(eff, ast.EffectRef)
                and eff.name == "State" and cell is not None):
            # The tail `resume(x)` of a `get` clause writes `x` back into
            # the cell: `x` is held to the cell's type.
            r = tail_resume_arg(clause.body)
            if r is not None:
                self._handed_override.setdefault(id(r), cell)
        self.walk(clause.body, d, in_closure=in_closure,
                  **(value or {}))
        if clause.state_update is not None:
            self.walk(clause.state_update[1], d,
                      handed=cell or self.sem(clause.state_update[0]),
                      in_closure=in_closure)

    def _clause_binder_rows(self, clause: ast.HandlerClause, payload: Type | None) -> None:
        te = clause.params[0]
        binder = self.sem(te)
        if payload is None or binder is None:
            return
        if isinstance(binder, RefinedType):
            if narrowing.narrows_into_refinement(self.chain(payload), self.chain(binder)):
                self.add("refine_bind", te, target=binder,
                         guard=self._refinement_guardable(binder))
        elif _is_nat(binder) and not _is_nat(payload):
            self.add("nat_bind", te, target=NAT)
        declared = _strip(binder)
        tree = (narrowing.differing_tree(base_type(payload), declared,
                                         self.ftypes, self.ctors)
                if declared is not None else None)
        if tree is not None and tree.kind != "nat":
            self._tree_rows(tree, te)
        for p, rty in self._refined_paths(_strip(binder), _strip(payload), ()):
            self.add("refine_bind", te, target=rty, path=p,
                     guard=unguarded(REASON_INSIDE_PAYLOAD))
