"""Vera AST node definitions.

Frozen dataclasses representing the typed abstract syntax tree.
Every node carries an optional source span for error reporting.
The hierarchy is shallow: Node → category base → concrete node.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field, fields, is_dataclass
from enum import Enum
from typing import Any


# =====================================================================
# Foundation
# =====================================================================

@dataclass(frozen=True)
class Span:
    """Source location span from Lark's propagated positions."""
    line: int
    column: int
    end_line: int
    end_column: int

    def __str__(self) -> str:
        return f"{self.line}:{self.column}-{self.end_line}:{self.end_column}"


def span_key(node: "Node") -> tuple[int, int, int, int] | None:
    """Canonical side-table key for an expression — its
    ``(line, column, end_line, end_column)`` span, or ``None`` if the node is
    unspanned.

    Single source of truth for the checker writers (``expr_types`` /
    ``expr_semantic_types`` / ``expr_target_types``) and the verifier reader
    (``_resolved_type_of`` / ``_target_type_of``): both halves of the #747
    side-table must agree on the key format, so neither hand-rolls the tuple
    (#759).
    """
    sp = getattr(node, "span", None)
    if sp is None:
        return None
    return (sp.line, sp.column, sp.end_line, sp.end_column)


@dataclass(frozen=True)
class Node:
    """Abstract base for all AST nodes."""
    span: Span | None = field(default=None, kw_only=True, repr=False, compare=False)
    #: The node's identity (#1679): a number :func:`number_nodes` gives every
    #: node of a parsed tree, which the checker's type tables are keyed by.
    #: A position, like ``span``: no part in equality, hashing, ``repr``,
    #: ``pretty`` or ``to_dict``.  ``dataclasses.replace`` carries it, so a
    #: node rebuilt to stand for another keeps the identity the checker
    #: typed; a clone the typed program builds is numbered afresh, since a
    #: span, or an identity shared with its template, cannot tell a clone's
    #: node from the template's.
    node_id: int | None = field(
        default=None, kw_only=True, repr=False, compare=False,
        metadata={"position": True, "identity": True})

    def to_dict(self) -> dict[str, Any]:
        """Serialise to a JSON-compatible dict.  A spelling field
        (:func:`_spelling`) appears only where it is set; the node's
        identity never does."""
        result: dict[str, Any] = {"_type": type(self).__name__}
        for f in fields(self):
            if f.metadata.get("identity"):
                continue
            val = getattr(self, f.name)
            if f.metadata.get("spelling") and not val:
                continue
            result[f.name] = _serialise(val)
        return result

    def pretty(self, indent: int = 0) -> str:
        """Human-readable indented text representation."""
        prefix = "  " * indent
        lines = [f"{prefix}{type(self).__name__}"]
        for f in fields(self):
            if f.name == "span" or f.metadata.get("position"):
                continue
            val = getattr(self, f.name)
            if f.metadata.get("spelling") and not val:
                continue
            lines.extend(_pretty_field(f.name, val, indent + 1))
        return "\n".join(lines)


#: Where node identities come from: one count for the whole process, so no
#: two nodes of any trees a run parses share one.
_NODE_IDS = itertools.count(1)


def fresh_node_id() -> int:
    """A node identity no node has yet (:attr:`Node.node_id`)."""
    return next(_NODE_IDS)


def number_nodes(root: object) -> None:
    """Give every node under *root* that has no identity one (#1679).

    :func:`vera.transform.transform` numbers each tree it builds, so the
    entry program, every module the resolver parses and the prelude are
    numbered once, when they are made.  A node already numbered keeps its
    number: a node rebuilt to stand for another carries the other's."""
    stack: list[object] = [root]
    while stack:
        node = stack.pop()
        if isinstance(node, Node):
            if node.node_id is None:
                object.__setattr__(node, "node_id", next(_NODE_IDS))
            for f in fields(node):
                if not f.metadata.get("position") and f.name != "span":
                    stack.append(getattr(node, f.name))
        elif isinstance(node, tuple):
            stack.extend(node)


def _spelling() -> Any:
    """A field that records how a node was WRITTEN, not what it means.

    It takes no part in equality, hashing or ``repr``, so two spellings of
    one construct are one node to every phase; the formatter reads it to
    print the construct back as it was written.  ``to_dict`` and ``pretty``
    show it only where it is set."""
    return field(default=False, kw_only=True, repr=False, compare=False,
                 metadata={"spelling": True})


def _stage() -> Any:
    """Where a piped call's STAGE is written: the call on the right of
    ``|>``, from its callee to its closing parenthesis.

    The call's own span is the pipe's, which owns the call for the AST, the
    formatter and the obligation records; a diagnostic about the call
    itself (its callee, its arguments' count, the constructor or module it
    names) is placed at the stage instead, where the call is written, so in
    a chain it names the stage at fault.  A spelling field and a position,
    like ``span``: no part in equality, hashing or ``repr``; ``to_dict``
    shows it where it is set, and ``pretty``, which shows no position, does
    not."""
    return field(default=None, kw_only=True, repr=False, compare=False,
                 metadata={"spelling": True, "position": True})


def report_span(node: Node, *, about_the_call: bool) -> Span | None:
    """Where a diagnostic about *node* is placed: its span, or, for one
    about a piped call itself, the call's stage (:func:`_stage`).

    A piped call's span is the pipe's, so in `a |> f() |> g()` the call `g`
    begins at `a`: a report about its value stays there, and one about the
    call names the stage at fault and quotes the line it is written on."""
    stage: Span | None = getattr(node, "stage_span", None)
    return stage if about_the_call and stage is not None else node.span


def _name_site() -> Any:
    """Where a node's NAME is written, from the parser's own token.

    A node that declares or uses a name spans more than the name: a
    function's span begins at its ``forall`` or ``fn``, a qualified call's
    at its path.  An editor needs the name itself, to tell which one the
    cursor is on and to put the cursor on a declaration's.
    :mod:`vera.transform` sets it; a node built without source has none.

    It says where a node is, not what it holds, so it carries the
    ``identity`` mark ``node_id`` does: no part in equality, hashing,
    ``repr``, ``pretty`` or ``to_dict``, and a walk that leaves the identity
    out leaves it out."""
    return field(default=None, kw_only=True, repr=False, compare=False,
                 metadata={"position": True, "identity": True})


def _serialise(val: Any) -> Any:
    """Recursively convert a value for JSON serialisation."""
    if isinstance(val, Node):
        return val.to_dict()
    if isinstance(val, Span):
        # One span encoding for the whole JSON surface: `span` and
        # `where_span` must serialise identically, not one structured
        # and one as a display string.
        return {"line": val.line, "column": val.column,
                "end_line": val.end_line, "end_column": val.end_column}
    if isinstance(val, tuple):
        return [_serialise(v) for v in val]
    if isinstance(val, Enum):
        return val.value
    if isinstance(val, float):
        # The tree as it is held: a finite float is written unchanged, and
        # one JSON has no number for is the text `float_to_string` gives
        # (#2009).
        if math.isfinite(val):
            return val
        from vera.wasm import float_print
        return float_print.json_float(val, zero_sign=True)
    if val is None or isinstance(val, (str, int, bool)):
        return val
    return str(val)  # pragma: no cover


def _pretty_field(name: str, val: Any, indent: int) -> list[str]:
    """Format a single field for pretty-printing."""
    prefix = "  " * indent
    if val is None:
        return []
    if isinstance(val, Node):
        return [f"{prefix}{name}:", val.pretty(indent + 1)]
    if isinstance(val, tuple) and len(val) > 0 and isinstance(val[0], Node):
        lines = [f"{prefix}{name}:"]
        for item in val:
            lines.append(item.pretty(indent + 1))
        return lines
    if isinstance(val, tuple):
        items = ", ".join(str(v.value) if isinstance(v, Enum) else repr(v)
                         for v in val)
        return [f"{prefix}{name}: ({items})"]
    if isinstance(val, Enum):
        return [f"{prefix}{name}: {val.value}"]
    return [f"{prefix}{name}: {val!r}"]


# =====================================================================
# Enums
# =====================================================================

class BinOp(str, Enum):
    """Binary operator kinds."""
    ADD = "+"
    SUB = "-"
    MUL = "*"
    DIV = "/"
    MOD = "%"
    EQ = "=="
    NEQ = "!="
    LT = "<"
    GT = ">"
    LE = "<="
    GE = ">="
    AND = "&&"
    OR = "||"
    IMPLIES = "==>"


class UnaryOp(str, Enum):
    """Unary operator kinds."""
    NOT = "!"
    NEG = "-"


# =====================================================================
# Category Bases
# =====================================================================

@dataclass(frozen=True)
class Expr(Node):
    """Abstract base for all expression nodes."""


@dataclass(frozen=True)
class TypeExpr(Node):
    """Abstract base for all type expression nodes."""


@dataclass(frozen=True)
class Pattern(Node):
    """Abstract base for all pattern nodes."""


@dataclass(frozen=True)
class Stmt(Node):
    """Abstract base for all statement nodes."""


@dataclass(frozen=True)
class Decl(Node):
    """Abstract base for all declaration nodes."""


@dataclass(frozen=True)
class Contract(Node):
    """Abstract base for contract clauses."""


@dataclass(frozen=True)
class EffectRow(Node):
    """Abstract base for effect specifications."""


@dataclass(frozen=True)
class EffectRefNode(Node):
    """Abstract base for effect references."""


# =====================================================================
# Program Structure
# =====================================================================

@dataclass(frozen=True)
class Program(Node):
    """Root AST node — a complete Vera source file."""
    module: ModuleDecl | None
    imports: tuple[ImportDecl, ...]
    declarations: tuple[TopLevelDecl, ...]


@dataclass(frozen=True)
class ModuleDecl(Node):
    """Module declaration: module path.to.module;"""
    path: tuple[str, ...]


@dataclass(frozen=True)
class ImportDecl(Node):
    """Import declaration: import path.to.module(name1, name2);"""
    path: tuple[str, ...]
    names: tuple[str, ...] | None  # None = import everything


@dataclass(frozen=True)
class TopLevelDecl(Node):
    """A declaration with optional visibility modifier."""
    visibility: str | None  # "public" | "private" | None
    decl: Decl


# =====================================================================
# Declarations
# =====================================================================

@dataclass(frozen=True)
class FnDecl(Decl):
    """Function declaration with contracts, effects, and body."""
    name: str
    forall_vars: tuple[str, ...] | None
    forall_constraints: tuple[AbilityConstraint, ...] | None
    params: tuple[TypeExpr, ...]
    return_type: TypeExpr
    contracts: tuple[Contract, ...]
    effect: EffectRow
    body: Block
    where_fns: tuple[FnDecl, ...] | None
    # Annotation-comment labels (spec 1.3), positional so they survive
    # De Bruijn addressing: `param_annotations[i]` labels `params[i]`,
    # and an unlabelled slot holds None rather than being omitted —
    # collapsing the gaps would shift every later label onto the wrong
    # slot.  None (rather than a tuple of Nones) means the AST was built
    # without source, so nothing is known either way.
    param_annotations: tuple[str | None, ...] | None = None
    return_annotation: str | None = None
    # Source span of the `where { ... }` block, when there is one.  The
    # keyword has no node of its own — `where_fns` holds only the
    # functions inside — so a comment written above `where` has no
    # position after it to attach to and gets pulled into the block.
    # None means either no where-block or an AST built without source.
    # Excluded from equality and repr like `Node.span`: AST nodes
    # compare and print structurally, position-blind — an invariant
    # `fn_structural_hash` (vera/obligations/cache.py) and
    # `_remap_spans_inplace` (vera/transform.py) both lean on.
    where_span: Span | None = field(
        default=None, repr=False, compare=False,
    )
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()

    @property
    def decreases(self) -> Decreases | None:
        """The function's termination measure: its one ``decreases`` clause,
        or None where it has none (spec §5.6.1).

        The one place a function's measure is chosen (#2156): every phase
        reads it here, and none looks for a ``decreases`` in `contracts`.
        The checker refuses each clause after this one (E194)."""
        for contract in self.contracts:
            if isinstance(contract, Decreases):
                return contract
        return None


@dataclass(frozen=True)
class DataDecl(Decl):
    """Algebraic data type declaration."""
    name: str
    type_params: tuple[str, ...] | None
    invariant: Expr | None
    constructors: tuple[Constructor, ...]
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class Constructor(Node):
    """A data type constructor (nullary or with fields)."""
    name: str
    fields: tuple[TypeExpr, ...] | None  # None = nullary
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class TypeAliasDecl(Decl):
    """Type alias: type Name<T> = TypeExpr;"""
    name: str
    type_params: tuple[str, ...] | None
    type_expr: TypeExpr
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class EffectDecl(Decl):
    """Effect declaration with operations."""
    name: str
    type_params: tuple[str, ...] | None
    operations: tuple[OpDecl, ...]


@dataclass(frozen=True)
class OpDecl(Node):
    """Effect or ability operation declaration."""
    name: str
    param_types: tuple[TypeExpr, ...]
    return_type: TypeExpr


@dataclass(frozen=True)
class AbilityDecl(Decl):
    """Ability declaration with operations."""
    name: str
    type_params: tuple[str, ...] | None
    operations: tuple[OpDecl, ...]


@dataclass(frozen=True)
class AbilityConstraint(Node):
    """A constraint on a type variable: Eq<T>."""
    ability_name: str
    type_var: str


# =====================================================================
# Type Expressions
# =====================================================================

@dataclass(frozen=True)
class NamedType(TypeExpr):
    """Named type, possibly with type arguments: Int, Option<T>."""
    name: str
    type_args: tuple[TypeExpr, ...] | None
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class FnType(TypeExpr):
    """Function type: fn(Param -> Return) effects(...)."""
    params: tuple[TypeExpr, ...]
    return_type: TypeExpr
    effect: EffectRow


@dataclass(frozen=True)
class RefinementType(TypeExpr):
    """Refinement type: { @Type | predicate }."""
    base_type: TypeExpr
    predicate: Expr


# =====================================================================
# Expressions
# =====================================================================

# -- Binary / unary / index --

@dataclass(frozen=True)
class BinaryExpr(Expr):
    """Binary operator expression."""
    op: BinOp
    left: Expr
    right: Expr


@dataclass(frozen=True)
class UnaryExpr(Expr):
    """Unary operator expression (prefix)."""
    op: UnaryOp
    operand: Expr


@dataclass(frozen=True)
class IndexExpr(Expr):
    """Array index expression: collection[index]."""
    collection: Expr
    index: Expr


# -- Literals --

@dataclass(frozen=True)
class IntLit(Expr):
    """Integer literal."""
    value: int


@dataclass(frozen=True)
class FloatLit(Expr):
    """Float literal."""
    value: float


@dataclass(frozen=True)
class StringLit(Expr):
    """String literal."""
    value: str


@dataclass(frozen=True)
class InterpolatedString(Expr):
    """String with interpolated expressions: "text \\(expr) more".

    Parts alternate: str, Expr, str, Expr, ..., str.
    Always starts and ends with a string fragment (may be empty ``""``).
    """
    parts: tuple[str | Expr, ...]


@dataclass(frozen=True)
class BoolLit(Expr):
    """Boolean literal."""
    value: bool


@dataclass(frozen=True)
class UnitLit(Expr):
    """Unit literal: ()."""


@dataclass(frozen=True)
class HoleExpr(Expr):
    """Typed hole: ?  Placeholder expression for partial programs."""


# -- Slot references --

@dataclass(frozen=True)
class SlotRef(Expr):
    """Typed De Bruijn index: @Type.n or @Type<Args>.n."""
    type_name: str
    type_args: tuple[TypeExpr, ...] | None
    index: int


@dataclass(frozen=True)
class ResultRef(Expr):
    """Result reference: @Type.result."""
    type_name: str
    type_args: tuple[TypeExpr, ...] | None


# -- Calls --

# A call written as a pipe, `a |> f(b)`, IS the call `f(a, b)` (spec
# §4.11.2): the transform builds the call with the piped value as its first
# argument and the pipe's span, and sets `piped` so the formatter prints the
# pipe back, and `stage_span` where `f(b)` is written, for a diagnostic
# about the call itself.  No phase after the transform sees a pipe.

@dataclass(frozen=True)
class FnCall(Expr):
    """Function call: name(args)."""
    name: str
    args: tuple[Expr, ...]
    #: Written as ``args[0] |> name(args[1:])``.
    piped: bool = _spelling()
    #: Where ``name(args[1:])`` is written, when piped (:func:`_stage`).
    stage_span: Span | None = _stage()
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class ConstructorCall(Expr):
    """Constructor call with arguments: Some(42)."""
    name: str
    args: tuple[Expr, ...]
    #: Written as ``args[0] |> name(args[1:])``.
    piped: bool = _spelling()
    #: Where ``name(args[1:])`` is written, when piped (:func:`_stage`).
    stage_span: Span | None = _stage()
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class NullaryConstructor(Expr):
    """Nullary constructor expression: None."""
    name: str
    #: The ADT this reference resolves to, when the COMPILER generated the
    #: node and already knows (#1414).  A parsed reference leaves it `None`
    #: and is resolved by name, as before.
    #:
    #: Code generation keys constructor ownership on a flat by-name table
    #: built across every ADT, so a user `data ZzBox { Less(Bool) }` takes
    #: the `Less` entry away from `Ordering` — and the desugaring of
    #: `compare(a, b)`, which emits bare `Less` / `Equal` / `Greater`, then
    #: rendered every `Ordering` in the program as the user's constructor.
    #: Those three references are the compiler's own and mean `Ordering`
    #: whatever the program declares, so they say so structurally rather
    #: than relying on a name lookup that a declaration can move.
    owner: str | None = None
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class QualifiedCall(Expr):
    """Qualified call: Module.function(args)."""
    qualifier: str
    name: str
    args: tuple[Expr, ...]
    #: Written as ``args[0] |> qualifier.name(args[1:])``.
    piped: bool = _spelling()
    #: Where ``qualifier.name(args[1:])`` is written, when piped (:func:`_stage`).
    stage_span: Span | None = _stage()


@dataclass(frozen=True)
class ModuleCall(Expr):
    """Module-path call: path.to.module::function(args)."""
    path: tuple[str, ...]
    name: str
    args: tuple[Expr, ...]
    #: Written as ``args[0] |> path::name(args[1:])``.
    piped: bool = _spelling()
    #: Where ``path::name(args[1:])`` is written, when piped (:func:`_stage`).
    stage_span: Span | None = _stage()
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


# -- Lambda --

@dataclass(frozen=True)
class AnonFn(Expr):
    """Anonymous function / closure."""
    params: tuple[TypeExpr, ...]
    return_type: TypeExpr
    effect: EffectRow
    body: Block


# -- Control flow --

@dataclass(frozen=True)
class IfExpr(Expr):
    """If-then-else expression."""
    condition: Expr
    then_branch: Block
    else_branch: Block


@dataclass(frozen=True)
class MatchExpr(Expr):
    """Pattern match expression."""
    scrutinee: Expr
    arms: tuple[MatchArm, ...]


@dataclass(frozen=True)
class MatchArm(Node):
    """A single match arm: pattern -> expr."""
    pattern: Pattern
    body: Expr


@dataclass(frozen=True)
class Block(Expr):
    """Block expression: { stmt*; expr }."""
    statements: tuple[Stmt, ...]
    expr: Expr


# -- Effect handling --

@dataclass(frozen=True)
class HandleExpr(Expr):
    """Effect handler expression."""
    effect: EffectRefNode
    state: HandlerState | None
    clauses: tuple[HandlerClause, ...]
    body: Block


@dataclass(frozen=True)
class HandlerState(Node):
    """Handler initial state: (@Type = expr)."""
    type_expr: TypeExpr
    init_expr: Expr


@dataclass(frozen=True)
class HandlerClause(Node):
    """Handler operation clause: op_name(params) -> body [with @T = expr]."""
    op_name: str
    params: tuple[TypeExpr, ...]
    body: Expr
    state_update: tuple[TypeExpr, Expr] | None = None


@dataclass(frozen=True)
class _WithClause:
    """Internal sentinel for transformer: carries parsed with-clause data."""
    type_expr: TypeExpr
    init_expr: Expr


# -- Contract expressions --

@dataclass(frozen=True)
class OldExpr(Expr):
    """old(EffectRef) — state before effect execution."""
    effect_ref: EffectRefNode


@dataclass(frozen=True)
class NewExpr(Expr):
    """new(EffectRef) — state after effect execution."""
    effect_ref: EffectRefNode


@dataclass(frozen=True)
class AssertExpr(Expr):
    """assert(expr) — runtime assertion."""
    expr: Expr


@dataclass(frozen=True)
class AssumeExpr(Expr):
    """assume(expr) — verifier assumption."""
    expr: Expr


# -- Quantifiers --

@dataclass(frozen=True)
class ForallExpr(Expr):
    """Universal quantifier: forall(@Type, domain, predicate)."""
    binding_type: TypeExpr
    domain: Expr
    predicate: AnonFn


@dataclass(frozen=True)
class ExistsExpr(Expr):
    """Existential quantifier: exists(@Type, domain, predicate)."""
    binding_type: TypeExpr
    domain: Expr
    predicate: AnonFn


# -- Array --

@dataclass(frozen=True)
class ArrayLit(Expr):
    """Array literal: [a, b, c]."""
    elements: tuple[Expr, ...]


# =====================================================================
# Patterns
# =====================================================================

@dataclass(frozen=True)
class ConstructorPattern(Pattern):
    """Constructor pattern: Ctor(p1, p2)."""
    name: str
    sub_patterns: tuple[Pattern, ...]
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class NullaryPattern(Pattern):
    """Nullary constructor pattern: None."""
    name: str
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class BindingPattern(Pattern):
    """Binding pattern: @Type."""
    type_expr: TypeExpr


@dataclass(frozen=True)
class WildcardPattern(Pattern):
    """Wildcard pattern: _."""


@dataclass(frozen=True)
class IntPattern(Pattern):
    """Integer literal pattern."""
    value: int


@dataclass(frozen=True)
class StringPattern(Pattern):
    """String literal pattern."""
    value: str


@dataclass(frozen=True)
class BoolPattern(Pattern):
    """Boolean literal pattern."""
    value: bool


# =====================================================================
# Statements
# =====================================================================

@dataclass(frozen=True)
class LetStmt(Stmt):
    """Let binding: let @Type = expr;"""
    type_expr: TypeExpr
    value: Expr


@dataclass(frozen=True)
class LetDestruct(Stmt):
    """Tuple destructuring: let Ctor<@T, @U> = expr;"""
    constructor: str
    type_bindings: tuple[TypeExpr, ...]
    value: Expr
    #: Where the name is written (:func:`_name_site`).
    name_span: Span | None = _name_site()


@dataclass(frozen=True)
class ExprStmt(Stmt):
    """Expression statement: expr;"""
    expr: Expr


# =====================================================================
# Contracts
# =====================================================================

@dataclass(frozen=True)
class Requires(Contract):
    """Precondition: requires(expr)."""
    expr: Expr


@dataclass(frozen=True)
class Ensures(Contract):
    """Postcondition: ensures(expr)."""
    expr: Expr


@dataclass(frozen=True)
class Decreases(Contract):
    """Termination measure: decreases(expr, ...)."""
    exprs: tuple[Expr, ...]


@dataclass(frozen=True)
class Invariant(Contract):
    """Type invariant: invariant(expr)."""
    expr: Expr


# =====================================================================
# Effects
# =====================================================================

@dataclass(frozen=True)
class PureEffect(EffectRow):
    """Pure effect: effects(pure)."""


@dataclass(frozen=True)
class EffectSet(EffectRow):
    """Effect set: effects(<E1, E2>)."""
    effects: tuple[EffectRefNode, ...]


@dataclass(frozen=True)
class EffectRef(EffectRefNode):
    """Effect reference: EffectName<TypeArgs>."""
    name: str
    type_args: tuple[TypeExpr, ...] | None


@dataclass(frozen=True)
class QualifiedEffectRef(EffectRefNode):
    """Qualified effect reference: Module.Effect<TypeArgs>."""
    module: str
    name: str
    type_args: tuple[TypeExpr, ...] | None


# =====================================================================
# Internal Sentinel Types (used by transformer, not exported)
# =====================================================================

@dataclass(frozen=True)
class _ForallVars:
    """Sentinel: forall type variable list."""
    vars: tuple[str, ...]
    constraints: tuple[AbilityConstraint, ...] | None = None


@dataclass(frozen=True)
class _WhereFns:
    """Sentinel: where-block function declarations."""
    fns: tuple[FnDecl, ...]
    # Span of the whole `where { ... }`, carried through to
    # `FnDecl.where_span` so the keyword line is addressable.
    span: Span | None = None


@dataclass(frozen=True)
class _TypeParams:
    """Sentinel: type parameter list."""
    params: tuple[str, ...]


@dataclass(frozen=True)
class _Signature:
    """Sentinel: function signature (params + return type)."""
    params: tuple[TypeExpr, ...]
    return_type: TypeExpr


@dataclass(frozen=True)
class _TupleDestruct:
    """Sentinel: tuple destructuring pattern."""
    constructor: str
    type_bindings: tuple[TypeExpr, ...]
    # Carried through to `LetDestruct.name_span`.
    name_span: Span | None = None


# =====================================================================
# Source Text Formatting (for error messages)
# =====================================================================

def format_type(te: TypeExpr) -> str:
    """*te* as Vera writes it where it is a type ARGUMENT, with no ``@``:
    ``Array<Int>``, ``{ @Int | @Int.0 > 0 }``, ``fn(Int -> Int) effects(pure)``.

    The canonical formatter's rendering
    (:func:`vera.formatter.format_type_canonical`), so a message spells a type
    as ``vera fmt`` writes it, and there is one renderer of a type into text.
    A refinement's predicate is an expression, and the formatter is the
    renderer that writes every expression so that it parses back to itself,
    the one :func:`format_expr` renders through.  Imported here, as
    :func:`vera.types.structural_type_key` imports the formatter:
    :mod:`vera.formatter` imports this module, and pulls in the parser."""
    from vera.formatter import format_type_canonical
    return format_type_canonical(te)


def format_type_expr(te: TypeExpr) -> str:
    """*te* as Vera writes it in a SLOT's position (a parameter, a result, a
    binding): the head takes the ``@`` and its arguments do not,
    ``@Array<Int>``, ``@{ @Int | @Int.0 > 0 }``.  A type argument is
    :func:`format_type`'s."""
    return "@" + format_type(te)


def state_handler_head(cell: TypeExpr) -> str:
    """The head of a handler that gives a ``State`` cell of type *cell* its
    first value, for a fix to show: ``handle[State<Int>](@Int = 0)``.  A type
    with no literal takes a placeholder for the value."""
    first = {"Int": "0", "Nat": "0", "Byte": "0", "Bool": "false",
             "Float64": "0.0"}
    text = format_type(cell)
    return (f"handle[State<{text}>](@{text} = "
            f"{first.get(text, '<its first value>')})")


def predicate_binder_ref(predicate: "Expr") -> "SlotRef | None":
    """A refinement predicate's binder REFERENCE — the first ``SlotRef`` the
    traversal below reaches, whole: head name and type arguments both.
    ``None`` if the predicate holds no ``SlotRef``.

    "First" is in TRAVERSAL order, which is neither source order nor
    outermost-first: the walk is a stack, so it descends the last field of a
    node before the first.  For the overwhelmingly common predicate — one
    closed over its single binder, every reference naming it — any of them is
    that binder and the order does not matter.  It is not universal, and the
    exception is a predicate containing a CLOSURE, which introduces a binder of
    its own: ``{ @Array<Nat> | array_all(@Array<Nat>.0, fn(@Nat -> @Bool) …
    { @Nat.0 >= 18 }) }`` yields the closure's ``@Nat.0``, so the key derived
    from it is ``Nat`` where the refinement's base is ``Array<Nat>``.  The
    consequence is conservative and pre-dates the key derivation: a value
    pushed under a key no reference resolves leaves the predicate
    untranslatable, which is a Tier-3 demotion, never a fact assumed about the
    wrong term.  ``tests/test_callee_contract_scope_1220_1225_1226.py``
    characterizes the shape.

    The reference rather than its name, because the binding-table key a
    reference resolves under is not its head — ``@Box<Cnt>.0`` looks itself up
    under ``Box<Nat>``, a rendering that needs the type arguments AND the
    naming environment.  :func:`~vera.naming.predicate_binder_key` is that
    derivation; this is the syntax it reads.  Both are shared, so the verifier,
    codegen, and SMT refined-return paths cannot drift apart (CR PR-review)."""
    stack: list[object] = [predicate]
    while stack:
        node = stack.pop()
        if isinstance(node, SlotRef):
            return node
        if isinstance(node, Node) and is_dataclass(node):
            for fld in fields(node):
                val = getattr(node, fld.name)
                if isinstance(val, Node):
                    stack.append(val)
                elif isinstance(val, (list, tuple)):
                    stack.extend(v for v in val if isinstance(v, Node))
    return None


def format_expr(expr: Expr) -> str:
    """*expr* as Vera writes it, on one line: the text every message, trap
    and obligation description quotes an expression by.

    The canonical formatter's rendering
    (:func:`vera.formatter.format_expr_canonical`), so a message spells an
    expression as ``vera fmt`` writes it, and there is one renderer of an
    expression into text (#1573).  That renderer re-derives each operand's
    parentheses from precedence and associativity
    (:func:`vera.formatter._needs_parens`), so the text parses back to the
    expression it came from: ``@Nat.1 - (@Nat.0 - 1)`` keeps its
    parentheses, where a renderer that printed ``left op right`` named
    ``(@Nat.1 - @Nat.0) - 1``.  A message that composes an expression of
    its own (a ``requires`` to add, a bound to meet) builds the node and
    renders it here, rather than joining rendered operands with an
    operator.  Imported here, as :func:`format_type` imports it."""
    from vera.formatter import format_expr_canonical
    return format_expr_canonical(expr)


def index_bounds(collection: Expr, index: Expr,
                 length: str = "array_length") -> tuple[Expr, Expr]:
    """The two bounds an index into *collection* must meet, as the nodes a
    message renders by :func:`format_expr`: ``0 <= index`` and
    ``index < length(collection)``.  Built as nodes rather than joined as
    text, so an operand keeps the parentheses its precedence needs (#1573)."""
    return (
        BinaryExpr(op=BinOp.LE, left=IntLit(value=0), right=index),
        BinaryExpr(op=BinOp.LT, left=index,
                   right=FnCall(name=length, args=(collection,))),
    )


def format_fn_signature(decl: FnDecl) -> str:
    """Format a function signature for error messages.

    Produces output like: clamp(@Int, @Int, @Int -> @Int)
    """
    params = ", ".join(format_type_expr(p) for p in decl.params)
    ret = format_type_expr(decl.return_type)
    return f"{decl.name}({params} -> {ret})"
