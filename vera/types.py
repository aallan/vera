"""Internal type representation for the Vera type checker.

These semantic types are distinct from the syntactic AST TypeExpr nodes.
AST types mirror what the user wrote; these represent resolved, canonical
types suitable for comparison, subtyping, and substitution.
"""

from __future__ import annotations

import dataclasses
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, TypeGuard

if TYPE_CHECKING:
    from collections.abc import Collection

    from vera import ast as _ast


# =====================================================================
# Built-in generic type-variable namespacing (#970)
# =====================================================================

# The built-in registry (``vera/builtins.py``, registered by ``vera/environment.py``
# ``_register_builtins``) names its internal generic vars ``T``/``U``/``A``/``B``/
# ``E``/``K``/``V``.  The
# inference skip-guard in ``_unify_for_inference`` compares a concrete argument's
# type-args *by name* against the callee's ``forall_vars``; an identically-named
# user ``forall<T>`` var therefore aborted unification and produced a spurious
# E202 (#970).  Every built-in internal var name is alpha-renamed at registration
# by suffixing this marker, making it impossible to collide with a user type
# name.  ``#`` is deliberate: it is outside the ``UPPER_IDENT`` grammar
# (``[A-Z][A-Za-z0-9_]*`` — see ``vera/grammar.lark``) so no user-written type
# name can contain it, and it is distinct from ``$`` (reserved for fresh
# inference placeholders — ``_is_fresh_typevar``), so a renamed var is never
# mistaken for a fresh hole.  Stripped for user-facing display (``pretty_type``).
BUILTIN_TYPEVAR_MARKER = "#b"

#: The mark a built-in call puts, with a number for the call, on a type
#: variable of the built-in that no parameter of it mentions, so that no
#: argument could bind it (#1668): ``K#b#f3``.  Such a variable is an open
#: position the call leaves, as a constructor's type parameter no field
#: holds is, and the join fills it; a ``#b`` variable without the mark is
#: one a parameter mentions that the arguments left unbound.  Display drops
#: it with the ``#b`` marker.
FREE_BUILTIN_TYPEVAR_MARKER = "#f"


def strip_builtin_typevar_marker(name: str) -> str:
    """Drop the #970 built-in-namespacing marker for user-facing display,
    and the free mark a built-in call puts on it (#1668).

    ``"T#b"`` → ``"T"``, ``"K#b#f3"`` → ``"K"``.  A name without the
    marker is returned unchanged.
    """
    head, mark, number = name.rpartition(FREE_BUILTIN_TYPEVAR_MARKER)
    if mark and number.isdigit():
        name = head
    return name.removesuffix(BUILTIN_TYPEVAR_MARKER)


# =====================================================================
# Type hierarchy
# =====================================================================

@dataclass(frozen=True)
class Type:
    """Abstract base for all resolved types."""


@dataclass(frozen=True)
class PrimitiveType(Type):
    """A built-in primitive type (Int, Nat, Bool, Float64, ...)."""
    name: str


@dataclass(frozen=True)
class AdtType(Type):
    """A parameterised algebraic data type (Array<T>, Option<Int>, user ADTs)."""
    name: str
    type_args: tuple[Type, ...]  # () for non-parameterised

    def with_args(self, type_args: tuple[Type, ...]) -> AdtType:
        """This type over *type_args*, of its own class, so a rebuild keeps
        an `UnresolvedAdtType` the placeholder it is (#1563)."""
        return dataclasses.replace(self, type_args=type_args)


@dataclass(frozen=True, eq=False)
class UnresolvedAdtType(AdtType):
    """The placeholder a type name nothing declares resolves to (E136).

    Rendered, named and compared as the name was written, so the checker
    and the slot renderer (`vera.naming`, which builds the plain `AdtType`)
    agree on `@Optio<Int>.0`; compatible with every type, as `UnknownType`
    is (`is_subtype`), since the name's own E136 is the one error a value
    judged against it owes (#1563)."""

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, AdtType):
            return NotImplemented
        return (self.name, self.type_args) == (other.name, other.type_args)

    __hash__ = AdtType.__hash__


@dataclass(frozen=True)
class FunctionType(Type):
    """A function type: params -> return with effect row."""
    params: tuple[Type, ...]
    return_type: Type
    effect: EffectRowType


@dataclass(frozen=True)
class RefinedType(Type):
    """A refinement type.  Tracks the base type and preserves the predicate
    AST node.  For subtyping the type behaves as its base (predicate-implies
    checks are deferred to the verifier); the predicate is discharged at
    verification time at every narrowing site and refined return position
    (#746), generalising the @Nat ``>= 0`` machinery to an arbitrary
    translated predicate."""
    base: Type
    predicate: _ast.Expr  # discharged by the verifier (#746), not in subtyping


@dataclass(frozen=True)
class TypeVar(Type):
    """A universally-quantified type variable (from forall<T>)."""
    name: str


@dataclass(frozen=True)
class UnknownType(Type):
    """Placeholder for unresolved or error-recovery types.

    Any operation involving UnknownType silently propagates it,
    preventing cascading error messages."""


# =====================================================================
# Effect types
# =====================================================================

@dataclass(frozen=True)
class EffectRowType:
    """Abstract base for effect rows."""


@dataclass(frozen=True)
class PureEffectRow(EffectRowType):
    """The empty effect row (effects(pure))."""


@dataclass(frozen=True)
class EffectInstance:
    """A single effect instantiation, e.g. State<Int>."""
    name: str
    type_args: tuple[Type, ...]

    def __hash__(self) -> int:
        return hash((self.name, self.type_args))

    def with_args(self, type_args: tuple[Type, ...]) -> EffectInstance:
        """This instance over *type_args*, of its own class, so a rebuild
        keeps an `UnresolvedEffectInstance` the placeholder it is."""
        return dataclasses.replace(self, type_args=type_args)


@dataclass(frozen=True, eq=False)
class UnresolvedEffectInstance(EffectInstance):
    """The entry an effect name nothing declares resolves to in a row, as
    `UnresolvedAdtType` is a type name's.

    Built only where the name's own error is reported: E338, or the E192 of
    the import that lists it.  Rendered, named and compared as the name was
    written; no rule holds a program to it (`held_effects`), since that
    error is the one the name owes (#2050)."""

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, EffectInstance):
            return NotImplemented
        return (self.name, self.type_args) == (other.name, other.type_args)

    __hash__ = EffectInstance.__hash__


@dataclass(frozen=True)
class ConcreteEffectRow(EffectRowType):
    """A set of concrete effects, possibly with an open row variable tail."""
    effects: frozenset[EffectInstance]
    row_var: str | None = None  # None = closed row; "E" = open variable


# =====================================================================
# Primitive constants
# =====================================================================

INT = PrimitiveType("Int")
NAT = PrimitiveType("Nat")
BOOL = PrimitiveType("Bool")
FLOAT64 = PrimitiveType("Float64")
STRING = PrimitiveType("String")
BYTE = PrimitiveType("Byte")
UNIT = PrimitiveType("Unit")
NEVER = PrimitiveType("Never")

PRIMITIVES: dict[str, Type] = {
    "Int": INT,
    "Nat": NAT,
    "Bool": BOOL,
    "Float64": FLOAT64,
    "String": STRING,
    "Byte": BYTE,
    "Unit": UNIT,
    "Never": NEVER,
}

# Removed aliases — used by the checker to produce helpful error messages
# when a user writes an old alias name instead of the canonical type.
REMOVED_ALIASES: dict[str, str] = {
    "Float": "Float64",
}

# Numeric types (for operator checking)
NUMERIC_TYPES: frozenset[Type] = frozenset({INT, NAT, FLOAT64})

#: The built-in types with type parameters and no declaration, each with the
#: number of type arguments it takes; ``None`` is one for each component of a
#: `Tuple`, at least one (spec §2.10).  Every other type's number is its
#: declaration's.
BUILTIN_TYPE_ARGUMENTS: dict[str, int | None] = {
    "Array": 1, "Map": 2, "Set": 1, "Tuple": None,
}

# The primitives a string interpolation can render, and the built-in that
# renders each (#1347).  ONE table, because it is one language rule asked
# by two subsystems: the checker decides whether `"\(e)"` is well-typed
# and code generation picks the conversion to emit.  They were separate
# copies — `ExpressionsMixin._TO_STRING_TYPES` and
# `OperatorsMixin._INTERP_TO_STRING`, the second carrying the comment
# "must match checker's map" — and a comment is not a mechanism: the two
# sides disagreed about what was interpolable at all, so a program the
# checker accepted was dropped by codegen with no diagnostic naming the
# rule.  `String` is absent deliberately: it needs no conversion, and both
# consumers test it before consulting this table.
#
# Membership is decided on the type's RESOLVED form, never its spelling:
# an alias and a refinement over one of these render exactly as the
# primitive they resolve to (`vera.monomorphize.resolve_type_alias` is the
# shared walker that answers that, unwrapping refinements and following
# alias chains).  A predicate constrains which values exist; it says
# nothing about how one prints.
TO_STRING_BUILTINS: dict[str, str] = {
    "Int": "int_to_string",
    "Nat": "nat_to_string",
    "Bool": "bool_to_string",
    "Byte": "byte_to_string",
    "Float64": "float_to_string",
}


# =====================================================================
# Utility functions
# =====================================================================

def canonical_type_name(type_name: str,
                        type_args: tuple[Type, ...] | None = None) -> str:
    """Form the canonical string used for slot reference matching.

    Type aliases are OPAQUE: @PosInt.0 and @Int.0 are separate namespaces.
    Parameterised types include args: "Option<Int>", "List<T>".
    """
    if not type_args:
        return type_name
    arg_strs = ", ".join(pretty_type(a) for a in type_args)
    return f"{type_name}<{arg_strs}>"


def pretty_type(ty: Type) -> str:
    """Human-readable type string for error messages."""
    if isinstance(ty, PrimitiveType):
        return ty.name
    if isinstance(ty, AdtType):
        if ty.type_args:
            args = ", ".join(pretty_type(a) for a in ty.type_args)
            return f"{ty.name}<{args}>"
        return ty.name
    if isinstance(ty, FunctionType):
        params = ", ".join(pretty_type(p) for p in ty.params)
        ret = pretty_type(ty.return_type)
        eff = pretty_effect(ty.effect)
        return f"fn({params} -> {ret}) {eff}"
    if isinstance(ty, RefinedType):
        return f"{{@{pretty_type(ty.base)} | ...}}"
    if isinstance(ty, TypeVar):
        return strip_builtin_typevar_marker(ty.name)
    if isinstance(ty, UnknownType):
        return "?"
    return str(ty)


def _is_leaked_placeholder_var(ty: Type) -> bool:
    """A type variable that is an INTERNAL placeholder leaked into a diagnostic.

    Two flavours, neither user-meaningful when it surfaces as an *inferred*
    (actual) type: a fresh inference hole (``A$1`` — the ``$`` convention of
    ``_is_fresh_typevar``) that inference never filled, and a namespaced
    built-in generic var (``V#b`` — the #970/#982 ``BUILTIN_TYPEVAR_MARKER``)
    that escaped unresolved because a built-in's result type could not be
    substituted (e.g. the element type of ``map_values(map_new())[0]``, whose
    ``V`` nothing fixes, #1069).  A genuine *user* ``forall`` var (plain ``T``,
    no marker) is NOT a leak — it is the spelling the programmer wrote — so it
    is left untouched.
    """
    return isinstance(ty, TypeVar) and (
        "$" in ty.name or BUILTIN_TYPEVAR_MARKER in ty.name
    )


def _leaked_placeholders_to_unknown(ty: Type) -> Type:
    """Replace every leaked placeholder var (``_is_leaked_placeholder_var``),
    at any nesting depth, with ``UnknownType`` so it renders as ``?``."""
    if _is_leaked_placeholder_var(ty):
        return UnknownType()
    if isinstance(ty, AdtType):
        return ty.with_args(
            tuple(_leaked_placeholders_to_unknown(a) for a in ty.type_args),
        )
    if isinstance(ty, FunctionType):
        # The effect row scrubs too: ``pretty_effect`` renders each
        # ``EffectInstance.type_args``, so a leak inside e.g.
        # ``effects(<State<V#b>>)`` would surface exactly like a
        # parameter-position leak (PR #1088 review).
        effect = ty.effect
        if isinstance(effect, ConcreteEffectRow):
            effect = ConcreteEffectRow(
                frozenset(
                    e.with_args(tuple(_leaked_placeholders_to_unknown(a)
                                      for a in e.type_args))
                    for e in effect.effects
                ),
                effect.row_var,
            )
        return FunctionType(
            tuple(_leaked_placeholders_to_unknown(p) for p in ty.params),
            _leaked_placeholders_to_unknown(ty.return_type),
            effect,
        )
    if isinstance(ty, RefinedType):
        return RefinedType(
            _leaked_placeholders_to_unknown(ty.base), ty.predicate)
    return ty


def pretty_inferred_type(ty: Type) -> str:
    """``pretty_type`` for an INFERRED/actual type in a mismatch diagnostic.

    A leaked internal placeholder var (``_is_leaked_placeholder_var``) renders
    as the unknown marker ``?`` rather than a bare stripped letter that
    masquerades as a real, user-meaningful type (#1069: ``body has type V``,
    where ``V`` is ``map_values``'s unsubstituted element var).

    Use ONLY at the *actual*-type slot of a mismatch message ("body / value /
    field / argument … has type X"); the *expected*-type slot keeps
    ``pretty_type`` because a built-in's unsubstituted signature there
    (``Array<T>``, ``Map<K, V>``) IS meaningful and is deliberately pinned
    (``test_e202_expected_type_strips_marker``).
    """
    return pretty_type(_leaked_placeholders_to_unknown(ty))


def pretty_effect(eff: EffectRowType) -> str:
    """Human-readable effect row string."""
    if isinstance(eff, PureEffectRow):
        return "effects(pure)"
    if isinstance(eff, ConcreteEffectRow):
        parts = sorted(
            canonical_type_name(e.name, e.type_args if e.type_args else None)
            for e in eff.effects
        )
        if eff.row_var:
            parts.append(eff.row_var)
        return f"effects(<{', '.join(parts)}>)"
    return "effects(?)"


# =====================================================================
# A type as the program writes it (for a fix to paste)
# =====================================================================

def type_expr_of(ty: Type,
                 declared: Collection[str] = ()) -> _ast.TypeExpr | None:
    """*ty* as a type expression the program can write, or ``None`` where a
    part of it is in no program as written: ``Unknown`` (``?``), and a type
    variable or an effect row variable outside *declared*, the type
    parameters in scope where the reader writes it (an inference variable,
    ``T$1``, a built-in's, another function's).

    A refinement keeps its predicate, the node the checker holds, so the
    rendering is the type itself and not :func:`pretty_type`'s
    ``{@Int | ...}`` (#1778).  An alias the checker resolved is written as
    what it stands for, which names the same type, except as a refinement's
    base where the predicate names its binder by the alias: there the base
    is that name, the one the predicate binds; a predicate naming its
    binder two ways is written by no spelling, and gives ``None``."""
    return _written_with_binder(ty, declared)[0]


def _written_with_binder(
    ty: Type, declared: Collection[str],
) -> tuple[_ast.TypeExpr | None, _ast.TypeExpr | None]:
    """:func:`type_expr_of`'s expression for *ty*, and the name a
    refinement over *ty* binds: the expression itself, except for a
    refinement, whose name is its own base's (a refinement of a refinement
    keeps its inner layer).  Read off the types, so the binder is the one
    the checker resolved rather than one taken back apart from the
    expression written for it (#1525)."""
    from vera import ast as a
    if isinstance(ty, RefinedType):
        base, named = _written_with_binder(ty.base, declared)
        if base is None or named is None:
            return None, None
        bound = _predicate_binder_spellings(ty.predicate)
        if bound is None or len(bound) > 1:
            return None, None
        if bound:
            ((spelled, (head, head_args)),) = bound.items()
            if a.format_type(named) != spelled:
                if head_args is not None:
                    # A binder written with arguments the base does not
                    # spell (`@Array<T>.0` in `type NonEmpty<T> = …`, used
                    # at `NonEmpty<Int>`) names the alias's own parameters,
                    # which no fix outside it can write (E136; PR 1859
                    # review): no written type.
                    return None, None
                if head in declared:
                    # A type parameter in scope where the reader writes it
                    # shadows the alias (type parameters resolve first):
                    # `{ @Count | … }` inside `forall<Count>` refines the
                    # parameter, not `Nat`, so no spelling writes this type
                    # there (PR 1859 review).
                    return None, None
                # The predicate names its binder by an alias the checker
                # resolved (`{ @Count | @Count.0 > 0 }` over `Count = Nat`):
                # the base is written as that name, which the predicate
                # binds, so the type is the one the program declared.
                base = named = a.NamedType(head, head_args)
        return a.RefinementType(base, ty.predicate), named
    written = _written_plain(ty, declared)
    return written, written


def _written_plain(ty: Type,
                   declared: Collection[str]) -> _ast.TypeExpr | None:
    """:func:`type_expr_of` for a type that is not a refinement."""
    from vera import ast as a
    if isinstance(ty, PrimitiveType):
        return a.NamedType(ty.name, None)
    if isinstance(ty, AdtType):
        args = [type_expr_of(t, declared) for t in ty.type_args]
        if any(arg is None for arg in args):
            return None
        return a.NamedType(
            ty.name, tuple(t for t in args if t is not None) or None)
    if isinstance(ty, TypeVar):
        return a.NamedType(ty.name, None) if ty.name in declared else None
    if isinstance(ty, FunctionType):
        params = [type_expr_of(p, declared) for p in ty.params]
        ret = type_expr_of(ty.return_type, declared)
        row = effect_row_expr_of(ty.effect, declared)
        if ret is None or row is None or any(p is None for p in params):
            return None
        return a.FnType(tuple(p for p in params if p is not None), ret, row)
    return None


def _predicate_binder_spellings(
    predicate: _ast.Expr,
) -> dict[str, tuple[str, tuple[_ast.TypeExpr, ...] | None]] | None:
    """Each spelling a refinement predicate names its binder by, keyed by
    the spelling as a type is written, outside the closures in it (whose
    own binders a quantifier introduces).  A predicate sees its binder
    alone, so every slot reference outside a closure is that binder;
    ``None`` where the predicate binds a slot of its own another way (a
    `let`, a `match` arm, a handler), whose references are not its
    binder's."""
    from vera import ast as a
    found: dict[str, tuple[str, tuple[a.TypeExpr, ...] | None]] = {}
    stack: list[object] = [predicate]
    while stack:
        node = stack.pop()
        if isinstance(node, a.AnonFn):
            continue
        if (isinstance(node, (a.MatchExpr, a.HandleExpr))
                or (isinstance(node, a.Block) and node.statements)):
            return None
        if isinstance(node, a.SlotRef):
            spelled = a.format_type(a.NamedType(node.type_name, node.type_args))
            found[spelled] = (node.type_name, node.type_args)
            continue
        if isinstance(node, a.Node) and dataclasses.is_dataclass(node):
            for fld in dataclasses.fields(node):
                val = getattr(node, fld.name)
                if isinstance(val, a.Node):
                    stack.append(val)
                elif isinstance(val, (list, tuple)):
                    stack.extend(v for v in val if isinstance(v, a.Node))
    return found


def effect_row_expr_of(eff: EffectRowType,
                       declared: Collection[str] = ()) -> _ast.EffectRow | None:
    """*eff* as an effect row the program can write, members in
    :func:`effect_sort_key` order; ``None`` as :func:`type_expr_of` says."""
    from vera import ast as a
    if isinstance(eff, PureEffectRow):
        return a.PureEffect()
    if not isinstance(eff, ConcreteEffectRow):
        return None
    refs: list[a.EffectRefNode] = []
    for inst in sorted(eff.effects, key=effect_sort_key):
        args = [type_expr_of(t, declared) for t in inst.type_args]
        if any(arg is None for arg in args):
            return None
        refs.append(a.EffectRef(
            inst.name, tuple(t for t in args if t is not None) or None))
    if eff.row_var is not None:
        if eff.row_var not in declared:
            return None
        refs.append(a.EffectRef(eff.row_var, None))
    if not refs:
        return a.PureEffect()
    return a.EffectSet(tuple(refs))


def written_type(ty: Type, declared: Collection[str] = ()) -> str | None:
    """*ty* as a type argument is written (``Array<{ @Int | @Int.0 > 0 }>``),
    by :func:`vera.ast.format_type`, for a fix that tells the reader to
    write it; ``None`` where :func:`type_expr_of` finds a part no program
    writes, and the fix then names no type.  :func:`pretty_type` stays the
    renderer of a type a message only shows."""
    te = type_expr_of(ty, declared)
    if te is None:
        return None
    from vera import ast as a
    return a.format_type(te)


def written_effect(eff: EffectRowType,
                   declared: Collection[str] = ()) -> str | None:
    """*eff* as an ``effects(...)`` clause is written, or ``None``."""
    row = effect_row_expr_of(eff, declared)
    if row is None:
        return None
    from vera import ast as a
    if not isinstance(row, a.EffectSet):
        return "effects(pure)"
    return f"effects(<{', '.join(written_effect_ref(r) for r in row.effects)}>)"


def written_effect_ref(ref: _ast.EffectRefNode) -> str:
    """One member of an effect row as it is written: ``State<Pos>``.
    :func:`effect_row_expr_of` builds only :class:`~vera.ast.EffectRef`.
    Both concrete reference classes declare ``name`` and ``type_args``; the
    abstract base declares neither, so they are read by ``getattr``."""
    from vera import ast as a
    name: str = getattr(ref, "name")
    args = getattr(ref, "type_args")
    if not args:
        return name
    return f"{name}<{', '.join(a.format_type(t) for t in args)}>"


def written_effect_instance(inst: EffectInstance,
                            declared: Collection[str] = ()) -> str | None:
    """One effect instance as a row member is written, or ``None``."""
    row = effect_row_expr_of(ConcreteEffectRow(frozenset({inst})), declared)
    from vera import ast as a
    if not isinstance(row, a.EffectSet):
        return None
    return written_effect_ref(row.effects[0])


# =====================================================================
# Structural (DISCRIMINATING) type keys
# =====================================================================

def structural_type_key(ty: Type) -> str:
    """A rendering of *ty* that DISCRIMINATES, rather than one that reads well.

    :func:`vera.types.pretty_type` is a presentation renderer, and two of its
    choices are deliberate elisions: a `RefinedType` prints `{@Int | ...}`
    with its predicate replaced by an ellipsis, and a `TypeVar` prints with
    :data:`BUILTIN_TYPEVAR_MARKER` stripped (`T#b` → `T`).  Both are right for
    an error message and wrong for an ORDERING key — distinct types render
    identically, so they tie, and a stable `sorted` then falls back to the
    input's own order.  Fed from a `frozenset` that is the `PYTHONHASHSEED`
    dependence the ordering exists to remove.

    Deterministic by construction: every branch is a fixed-shape recursion
    over dataclass fields, and the only set this touches is a function type's
    effect row, which :func:`structural_effect_key` sorts on a key built the
    same structural way.

    The predicate is rendered by :func:`vera.formatter.format_expr_canonical` — the
    single-line canonical source form ``vera fmt`` emits.  Two properties
    make it the right renderer, and they are the reason it is not
    ``ast.Node.pretty`` (which this used first):

    * It DISCRIMINATES, because it is a left inverse of parsing.
      Parenthesisation is re-derived from precedence and associativity
      rather than copied, precisely so the text re-parses to the same
      expression — ``(a + b) + c`` renders ``a + b + c`` while
      ``a + (b + c)`` keeps its parentheses.  ``parse(format(e)) == e``
      therefore gives ``format(a) == format(b) => a == b``, and ``vera
      fmt``'s idempotence postcondition plus
      ``scripts/check_corpus_canonical.py`` exercise that round trip over
      the whole corpus on every commit.
    * It is LINEAR in the predicate's source length.  This key names a
      State/Exn cell FAMILY (:func:`vera.naming.family_name`), which is
      mangled into a WASM import name, and ``Node.pretty``'s
      newline-indented tree grows QUADRATICALLY in nesting depth: 44
      left-nested ``&&`` conjuncts rendered 56,604 characters there against
      646 here, and mangled that crossed wasmparser's 100,000-byte
      name-string cap.  Check, verify and compile all passed; ``vera run``
      then failed to parse the module it had just emitted, while the
      browser host ran the same bytes — a runtime divergence on a
      check-green program (PR #1238 review).
      ``vera/codegen/compilability.py``'s
      :data:`~vera.codegen.compilability.MAX_CELL_FAMILY_SYMBOL` backstops
      the residue loudly.

    One derivation, still: the checker's effect-row ordering and the cell
    family read the SAME key, so a predicate that discriminates two rows
    discriminates two cells, by construction rather than by agreement.
    """
    if isinstance(ty, RefinedType):
        # Imported here rather than at module scope: `vera.formatter` pulls
        # in the parser and the transformer, and `vera.types` is imported by
        # most of the compiler — a module-level edge would make every
        # importer of a semantic type pay for the grammar.  Nothing in the
        # formatter's own import closure reaches back here, so this is a
        # cost decision, not a cycle break.
        from vera.formatter import format_expr_canonical
        return (f"{{{structural_type_key(ty.base)}"
                f"|{format_expr_canonical(ty.predicate, structural=True)}}}")
    if isinstance(ty, TypeVar):
        # The raw name, marker included.
        return f"'{ty.name}"
    if isinstance(ty, AdtType):
        if not ty.type_args:
            return ty.name
        args = ", ".join(structural_type_key(a) for a in ty.type_args)
        return f"{ty.name}<{args}>"
    if isinstance(ty, FunctionType):
        params = ", ".join(structural_type_key(p) for p in ty.params)
        return (f"fn({params} -> {structural_type_key(ty.return_type)}) "
                f"{structural_effect_key(ty.effect)}")
    return pretty_type(ty)


def effect_sort_key(ei: EffectInstance) -> tuple[str, str]:
    """A STRUCTURAL total order on effect instances (#1215 / #1231).

    Used as the deterministic tiebreak for row members
    :attr:`TypeEnv.current_effect_order` does not mention.  Keying on the
    effect NAME alone is not a total order: spec §7.3.3 permits one effect
    twice with different type arguments (`effects(<State<Int>, State<Bool>>)`
    is two independent cells), so those two tie, and `sorted` — being stable —
    then preserves the `frozenset`'s own iteration order, reintroducing the
    exact `PYTHONHASHSEED` dependence the ordering exists to remove.
    Rendering the arguments makes the key discriminate them.

    The rendering is :func:`structural_type_key`, not `pretty_type` (round-5
    review): the human-readable renderer elides a refinement's predicate and
    a type variable's built-in marker, so `effects(<State<Pos>, State<Neg>>)`
    over two refinement aliases of one base tied on the key exactly as the
    name-only version tied `State<Int>` against `State<Bool>` — the same bug
    one level down, in the fix for it.
    """
    return (
        ei.name,
        ", ".join(structural_type_key(a) for a in ei.type_args),
    )


def structural_effect_key(eff: EffectRowType) -> str:
    """A rendering of an effect ROW that DISCRIMINATES (round-9 review).

    The type-argument tiebreak reaches an effect row whenever a type argument
    is a function type — `effects(<Cb<fn(@Int -> @Bool) effects(<State<Pos>>)>>)`
    — and that leg was rendered by :func:`vera.types.pretty_effect`, which
    renders each member through `pretty_type`.  So the two elisions
    :func:`structural_type_key` exists to avoid came back at the NESTED
    depth: two outer instances differing only inside a nested row (by a
    refinement's predicate, or by a type variable's built-in marker) rendered
    identically, tied, and a stable `sorted` handed back the `frozenset`'s own
    order — the `PYTHONHASHSEED` dependence, three levels into its own fix.

    Rendering members through :func:`effect_sort_key` closes it and makes the
    two mutually recursive, which is what "structural all the way down" means
    here: a nested row's own function-typed arguments recurse back through
    this.  Deterministic despite reading a `frozenset`, because the members
    are sorted on that structural key rather than on a presentation string —
    a total order, so the sort's stability is never consulted.  The open row
    variable is part of the row's identity, so it is rendered too.
    """
    if isinstance(eff, PureEffectRow):
        return "effects(pure)"
    if isinstance(eff, ConcreteEffectRow):
        parts = [
            f"{name}<{args}>" if args else name
            for name, args in sorted(effect_sort_key(e) for e in eff.effects)
        ]
        if eff.row_var:
            # `'`-prefixed, exactly as :func:`structural_type_key`'s
            # `TypeVar` branch marks a variable (PR #1238 review).  An open
            # ROW VARIABLE and a zero-argument effect MEMBER of the same
            # spelling both rendered bare `E`, so an open
            # `effects(<E>)` under `forall<E>` tied with a closed
            # `effects(<E>)` over a declared `effect E`.  This key names a
            # cell, so a tie is two cells sharing one global — the same
            # class as the elisions the key exists to avoid, one level out.
            parts.append(f"'{eff.row_var}")
        return f"effects(<{', '.join(parts)}>)"
    return "effects(?)"


def base_type(ty: Type) -> Type:
    """Strip refinement wrappers to get the underlying base type."""
    while isinstance(ty, RefinedType):
        ty = ty.base
    return ty


def yields_no_value(ty: Type) -> bool:
    """Whether an expression of type *ty* yields no value: it is of type
    `Never`, or of a refinement of it.  A `throw` and an `IO.exit` are, and so
    is a block, an `if`, a `match` or a `handle` every end of which is one.

    Asked of the type the checker gave the expression, never of its syntax,
    and by every consumer of that type: the checker's joins, the obligation
    table, the typed program and code generation.  A type the checker does not
    know (`UnknownType`) is no answer, and gives False.  That `Never` is every
    type's subtype is another question, `is_subtype`'s."""
    return base_type(ty) == NEVER


#: The built-in effects whose row lets a function not return: an operation of
#: type `Never` (`throw`, `exit`), or no promise to terminate.
_MAY_NOT_RETURN = frozenset({"Exn", "IO", "Diverge"})


def may_not_return(row: EffectRowType) -> bool:
    """Whether a function of effect row *row* may, by its row, not return to
    its caller.  A function of any other row is proved to terminate and has no
    other way to leave, so it returns wherever it does not trap."""
    return isinstance(row, ConcreteEffectRow) and (
        row.row_var is not None
        or any(e.name in _MAY_NOT_RETURN for e in row.effects))


#: What code generation does with `Never` (#1909), an answer of its own beside
#: the widths: no value of `Never` exists, so an expression of that type does
#: not complete and the code after it is not reached, and nothing of type
#: `Never` is ever stored, passed or returned, so no position needs a word for
#: it.  A parameter, a result, a local, a capture or a field of the type is
#: therefore not declared, and a reference to one is code that does not
#: complete.
#:
#: It is no width; it is not ``None``, `Unit`'s answer, whose value exists and
#: carries nothing; and it is not ``"unsupported"``, which refuses the function
#: that holds the type.  It is the empty spelling, a representation of no
#: words, so a signature that joins the words of its types writes none for it.
#: The instruction that ends such an expression's code is
#: `WasmContext._end_never`'s, in one place.
NEVER_REPRESENTATION = ""


def wasm_representation(t: Type) -> str | None:
    """Map a Vera Type to its WAT value type string.

    Returns "i64" for Int/Nat, "f64" for Float64, "i32" for Bool and for a
    function type (a closure pointer), "i32_pair" for String, None for Unit,
    :data:`NEVER_REPRESENTATION` for Never, and "unsupported" for everything
    else: `Byte`, every data type (`Array` and `Future` among them) and a
    type variable.  A refinement answers as its base.  A caller that needs a
    data type's width asks :func:`value_width`, or codegen's `_type_expr_to_wasm_type`.

    Code generation asks it, through `vera/wasm/helpers.py`'s `wasm_type`,
    the name its callers know.  The verifier does not: whether a `State`
    cell of a type is registered at all (#1439) it reads from
    :func:`has_no_wasm_representation` and :func:`is_pair_represented`.
    """
    bt = base_type(t)
    if isinstance(bt, PrimitiveType):
        if bt is INT or bt is NAT:
            return "i64"
        if bt is FLOAT64:
            return "f64"
        if bt is BOOL:
            return "i32"
        if bt is STRING:
            return "i32_pair"
        if bt is UNIT:
            return None
    if yields_no_value(bt):
        return NEVER_REPRESENTATION
    if isinstance(bt, FunctionType):
        # The UNWRAPPED base, like every branch above it: a refinement over a
        # function type is a closure pointer exactly as the bare spelling is,
        # and testing `t` here answered "unsupported" for the refined one
        # (CodeRabbit on PR #1478).
        return "i32"  # closure pointer
    return "unsupported"


def value_width(t: Type | None) -> str | None:
    """The WebAssembly value a value of *t* is held in, or ``None`` for a
    value that has none (#1525).

    `Int` and `Nat` are an ``i64``, `Float64` an ``f64``, `Bool` and `Byte`
    an ``i32``; `String` and `Array<T>` a ``(ptr, len)`` pair, ``i32_pair``;
    every other data type, `Map` and `Set` among them, an ``i32`` pointer, and so is a function value, a closure;
    `Future<T>` is held as `T` is (#841), and a refinement as its base.
    `Unit` and `Never` are held in none, and what tells the two apart is
    :data:`NEVER_REPRESENTATION`'s to say.  A type variable has no width of its
    own: only a generic's template holds one, and code generation lays a
    template out by its own rule (``InferenceMixin._width_of``).

    This is the width of a value whose type the checker gave, which code
    generation reads off the typed program for every expression it lowers;
    :func:`wasm_representation` answers the narrower question of which
    widths a `State` cell or a host signature takes.
    """
    t = base_type(t) if t is not None else None
    if isinstance(t, PrimitiveType):
        return {"Int": "i64", "Nat": "i64", "Float64": "f64", "Bool": "i32",
                "Byte": "i32", "String": "i32_pair"}.get(t.name)
    if isinstance(t, AdtType):
        if t.name == "Array":
            return "i32_pair"
        if t.name == "Future" and len(t.type_args) == 1:
            return value_width(t.type_args[0])
        return "i32"
    if isinstance(t, FunctionType):
        return "i32"
    return None


def value_type_name(t: Type | None) -> str | None:
    """The name code generation keys a value of *t* by (#1525): its layout
    as an array element, a map key or value or a set member, its
    `*_to_string` conversion, its structural equality.

    A primitive by its name, a data type by its name with its arguments'
    (``Option<Int>``; the bare name when an argument has none), a function
    value as ``Fn`` (the name a function type's slot already has,
    :func:`vera.slots.type_expr_slot_name`), a refinement as its base, and
    a type variable by its own name, which only a generic's template holds.
    ``None`` for `Never`, the type of a value that does not exist, and for a
    type with no name.

    *t* is the type the checker gave the value, read off the typed program,
    so an alias is already its target and a generic call's result already
    its instance's: the name is the checked type's, never one re-derived
    from the value's syntax."""
    if t is None or yields_no_value(t):
        return None
    t = base_type(t)
    if isinstance(t, PrimitiveType):
        return t.name
    if isinstance(t, AdtType):
        if not t.type_args:
            return t.name
        args = [value_type_name(a) for a in t.type_args]
        if any(a is None for a in args):
            return t.name
        return f"{t.name}<{', '.join(a for a in args if a is not None)}>"
    if isinstance(t, FunctionType):
        return "Fn"
    if isinstance(t, TypeVar):
        return t.name
    return None


def is_pair_represented(ty: Type) -> bool:
    """True if a value of *ty* occupies TWO WASM locals — a `(ptr, len)`
    pair.

    `String` and `Array<T>`, through the transparent wrappers: a refinement
    over one is one, and `Future<T>` has its payload's representation (#841),
    exactly as :func:`erases_to_unit` reads them.
    """
    base = base_type(ty)
    if isinstance(base, PrimitiveType):
        return base is STRING
    if isinstance(base, AdtType):
        if base.name == "Future" and len(base.type_args) == 1:
            return is_pair_represented(base.type_args[0])
        return base.name == "Array"
    return False


def has_no_wasm_representation(ty: Type) -> bool:
    """True if code generation has NO width for *ty* at all.

    Wider than :func:`erases_to_unit`, which answers "zero-size": a `Never`
    has no values and therefore no representation either, and neither has a
    `Future<Never>`, which is representation-transparent (#841).  Code
    generation answers the same way through its own walk —
    `_type_expr_to_wasm_type` returns :data:`NEVER_REPRESENTATION` for both —
    so a consumer that asks only about erasure believes a cell is lowerable
    that registration refuses with E607 (CodeRabbit on PR #1478: a refined
    `State<Never>` recorded a guarded Tier-3 for a function the backend
    drops).
    """
    if erases_to_unit(ty):
        return True
    base = base_type(ty)
    if isinstance(base, AdtType) and base.name == "Future" and base.type_args:
        return has_no_wasm_representation(base.type_args[0])
    return yields_no_value(base)


def erases_to_unit(ty: Type) -> bool:
    """True if ``ty`` has NO WASM representation — it erases to no runtime local.

    Mirrors codegen's ``_type_expr_to_wasm_type`` (``vera/codegen/core.py``),
    which returns ``None`` for ``Unit`` and recurses *transparently* through
    ``Future<T>`` (#841: a ``Future`` is representation-identical to its
    payload) and refinement wrappers.  ``Future<Unit>`` therefore erases to
    nothing exactly like bare ``Unit`` — reading such a value via a ``@T.n``
    slot lowers to a ``local.get`` on a local that does not exist (the
    dangling-slot codegen invariant behind E206 / E699).  Every other ADT is a
    heap pointer (i32), so it is NOT zero-size: ``Option<Unit>`` (tag + pointer)
    and ``Future<Int>`` (i32) both erase to a real local.  ``Future`` is the
    only transparent ADT wrapper, so it is the only recursion here.  Keep in
    sync with ``_type_expr_to_wasm_type`` (#939 review found the two had drifted:
    the discriminator keyed on bare ``Unit`` only, missing ``Future<Unit>``).
    """
    ty = base_type(ty)  # strip RefinedType wrappers (matches codegen's recurse)
    if ty == UNIT:
        return True
    if isinstance(ty, AdtType) and ty.name == "Future" and len(ty.type_args) == 1:
        return erases_to_unit(ty.type_args[0])
    return False


#: What a data type is compared by, at its type arguments: the type of each
#: field, and each argument no field holds (``TypeEnv.parts_at``).
PartsAt = Callable[[AdtType], tuple[Type, ...]]

#: What a pair asks of others: every pair of these fits, each as a value
#: does or, where True, under the formal relation.
_Asks = list[tuple[Type, Type, bool]]


def _data_type_pairs(
    sub: AdtType, sup: AdtType, parts: PartsAt,
) -> list[tuple[Type, Type]] | None:
    """What *sub* at *sup* asks where both are one data type (spec §2.8
    rule 5, #1909): each part of the one at the same part of the other,
    ``None`` where they are not one data type.

    The one place that decides how two instances of a data type relate.  The
    judgement asks these pairs, what looks for the function value a refusal
    names walks them, and a join reads which way an argument goes off the
    judgement (`argument_accepts`)."""
    if sub.name != sup.name or len(sub.type_args) != len(sup.type_args):
        return None
    return [*zip(parts(sub), parts(sup))]


def argument_accepts(ty: AdtType, i: int, parts: PartsAt) -> bool:
    """Whether the data type *ty* holds its type argument *i* as a function
    type holds a parameter's type: at `Array<Int>` it then fits itself at
    `Array<Never>`, and otherwise not.  Asked of the judgement, so that no
    variance is stated beside it.  An array of anything is not one of
    nothing as a value either, so the fields are asked as a value's are and
    a function held in a refinement is seen."""
    def at(arg: Type) -> AdtType:
        return ty.with_args((*ty.type_args[:i], arg, *ty.type_args[i + 1:]))
    return is_subtype(at(AdtType("Array", (INT,))),
                      at(AdtType("Array", (NEVER,))), parts)


def _fits(sub: Type, sup: Type, parts: PartsAt, *, formal: bool,
          never_aside: bool = False) -> bool:
    """Whether *sub* fits *sup*, under the formal relation or as a value
    does.  Every rule asks all of its parts, so the pairs still to ask are a
    list, and a data type's pair met before is not asked again: a recursive
    data type fits where nothing outside the recursion misfits (spec §2.4
    makes recursion regular, so it meets finitely many).  *never_aside*
    drops the exception E193 names, to ask what is left."""
    asked: set[tuple[Type, Type, bool]] = set()
    asks: _Asks = [(sub, sup, formal)]
    while asks:
        ask = asks.pop()
        a, b, formally = ask
        if a == b:
            continue
        if isinstance(a, AdtType) and isinstance(b, AdtType):
            if ask in asked:
                continue
            asked.add(ask)
        more = (_formal_asks(a, b, parts, never_aside) if formally
                else _value_asks(a, b, parts))
        if more is None:
            return False
        asks.extend(more)
    return True


def is_subtype(sub: Type, sup: Type, parts: PartsAt) -> bool:
    """Check if sub <: sup under the subtyping rules.

    Rules:
    1. Reflexivity: T <: T (including TypeVar("X") <: TypeVar("X"))
    2. Never <: T for all T
    3a. Nat <: Int (widening — always safe)
    3b. Int <: Nat (checker permits; verifier enforces non-negativity via Z3)
    4. ADT structural: same name + each constructor field's type, and each
       type arg no field holds, a subtype (`_data_type_pairs`)
    5. RefinedType(base, _) <: base
    6. RefinedType(base, _) <: T if base <: T
    7. T <: RefinedType(base, _) if T <: base (predicate enforced by verifier)
    8. UnknownType is compatible with everything (error recovery), and so
       is the placeholder of a name nothing declares (UnresolvedAdtType)
    9. FunctionType: params contravariant, return covariant, effects covariant,
       all under the formal relation (`is_formal_subtype`: never 3b or 7),
       and never a result with no value at one that has (E193)

    TypeVar is NOT compatible with concrete types.  TypeVar equality is
    handled by reflexivity (rule 1).  At call sites, type inference
    substitutes TypeVars before subtype checks; unresolved TypeVars are
    skipped by the caller.
    """
    return _fits(sub, sup, parts, formal=False)


def _value_asks(sub: Type, sup: Type, parts: PartsAt) -> _Asks | None:
    """What `is_subtype` asks of the parts of *sub* at *sup*: nothing more
    where they fit as they stand, ``None`` where they do not."""
    # Unknown propagates silently, as does a name nothing declares (#1563)
    if isinstance(sub, (UnknownType, UnresolvedAdtType)) or isinstance(
            sup, (UnknownType, UnresolvedAdtType)):
        return []

    # FunctionType subtyping (rule 9): params contravariant, return
    # covariant, effects covariant (Spec §2.8 rule 5, §7.8), all under the
    # formal relation.  Rules 3b and 7 narrow a VALUE, obligated and checked
    # where it flows; a function type's parameter holds no value yet
    # (#1885), and a function guarantees the result it declares, so a
    # `-> @Int` closure guarantees no `Pos` (#1819).  Any type at a function
    # type is judged there: only `Never` and the unknown fit one that is not
    # a function type, as everywhere.
    if isinstance(sup, FunctionType):
        return [(sub, sup, True)]

    # Never is bottom
    if isinstance(sub, PrimitiveType) and sub.name == "Never":
        return []

    # Nat <: Int (widening — always safe)
    # Int <: Nat (checker permits; verifier enforces >= 0 via Z3)
    if isinstance(sub, PrimitiveType) and isinstance(sup, PrimitiveType):
        return [] if {sub.name, sup.name} == {"Nat", "Int"} else None

    # One data type at two lists of arguments
    if isinstance(sub, AdtType) and isinstance(sup, AdtType):
        pairs = _data_type_pairs(sub, sup, parts)
        return None if pairs is None else [(a, b, False) for a, b in pairs]

    # Refinement to base: { @T | P } <: T
    if isinstance(sub, RefinedType):
        return [(sub.base, sup, False)]

    # Refinement on the sup side: T <: { @T | P } only if T <: base
    # (predicate enforced by the contract verifier, not the type checker)
    if isinstance(sup, RefinedType):
        return [(sub, sup.base, False)]

    # Reflexivity is `_fits`'s: *sub* is not *sup*.
    return None


def holds_function(ty: Type) -> bool:
    """Whether a function type stands anywhere in *ty*."""
    ty = base_type(ty)
    if isinstance(ty, FunctionType):
        return True
    return isinstance(ty, AdtType) and any(
        holds_function(a) for a in ty.type_args)


def _is_nat_written_out(ty: Type) -> bool:
    """Whether *ty* is `Nat` written as spec §2.2.1 defines it, the
    refinement `{ @Int | @Int.0 >= 0 }` and no other spelling: one type
    with `Nat` under the formal relation (`0 <= @Int.0` or `@Int.0 > -1`
    is another predicate, as any two predicates are)."""
    from vera import ast as a
    if not (isinstance(ty, RefinedType) and ty.base == INT):
        return False
    p = ty.predicate
    return (isinstance(p, a.BinaryExpr) and p.op == a.BinOp.GE
            and isinstance(p.left, a.SlotRef) and p.left.type_name == "Int"
            and not p.left.type_args and p.left.index == 0
            and isinstance(p.right, a.IntLit) and p.right.value == 0)


def is_formal_subtype(sub: Type, sup: Type, parts: PartsAt) -> bool:
    """`sub <: sup` under spec §2.8's relation alone: reflexivity,
    `Never`, `Nat <: Int`, a refinement to its base, a refinement to one
    that states the same predicate, and the variance of compound types.
    Never `Int <: Nat` (rule 3b) and never a type to a refinement of it
    (rule 7): those narrow a value where it flows, obligated and checked
    there.  The relation inside a function type (rule 9): a parameter holds
    no value yet (#1885), and a result is what the function guarantees,
    checked on its own return (#1819).

    Two refinements of one base fit only where they state the same
    predicate: `{ @Int | @Int.0 > 10 }` is not taken for
    `{ @Int | @Int.0 > 0 }`, though it implies it, since a closure can
    always declare its position's own type, narrowing a parameter inside."""
    return _fits(sub, sup, parts, formal=True)


def _formal_asks(sub: Type, sup: Type, parts: PartsAt,
                 never_aside: bool) -> _Asks | None:
    """What `is_formal_subtype` asks of the parts of *sub* at *sup*, as
    `_value_asks` answers for `is_subtype`."""
    if isinstance(sub, (UnknownType, UnresolvedAdtType)) or isinstance(
            sup, (UnknownType, UnresolvedAdtType)):
        return []
    if isinstance(sub, PrimitiveType) and sub.name == "Never":
        return []
    # `Nat` is `{ @Int | @Int.0 >= 0 }` (spec §2.2.1): the two spellings are
    # one type, at a parameter and at a result alike.
    if ((sub == NAT and _is_nat_written_out(sup))
            or (_is_nat_written_out(sub) and sup == NAT)):
        return []
    if isinstance(sub, RefinedType):
        if (isinstance(sup, RefinedType) and types_equal(sub, sup)
                and _refined_predicates_agree(sub, sup)):
            return []
        return [(sub.base, sup, True)]
    if isinstance(sup, RefinedType):
        return None
    if isinstance(sub, PrimitiveType) and isinstance(sup, PrimitiveType):
        return [] if (sub.name, sup.name) == ("Nat", "Int") else None
    if isinstance(sub, AdtType) and isinstance(sup, AdtType):
        pairs = _data_type_pairs(sub, sup, parts)
        return None if pairs is None else [(a, b, True) for a, b in pairs]
    if isinstance(sub, FunctionType) and isinstance(sup, FunctionType):
        if (len(sub.params) != len(sup.params)
                or not is_effect_subtype(sub.effect, sup.effect)
                or (_is_never_for_a_value(sub, sup) and not never_aside)):
            return None
        return [*((own_at, own, True)
                  for own_at, own in zip(sup.params, sub.params)),
                (sub.return_type, sup.return_type, True)]
    return [] if types_equal(sub, sup) else None


def _is_never_for_a_value(sub: FunctionType, sup: FunctionType) -> bool:
    """Whether *sub*'s result is `Never` where *sup*'s has a value: the one
    exception to a function type's covariance in its result (spec §2.8
    rule 5, #1909), stated here alone.

    An expression of type `Never` fits every type, since what is around it
    is not reached.  A function value is called, and its type's result is
    part of how: a function whose result is `Never` declares none, so a call
    that takes a value from it is another call.  `Future<Never>` is held as
    its payload is and declares none either.  A type variable is a result
    with a value, which some instance of it has."""
    def nothing(ty: Type) -> bool:
        return has_no_wasm_representation(ty) and not erases_to_unit(ty)

    return (nothing(sub.return_type) and not nothing(sup.return_type)
            and not isinstance(base_type(sup.return_type),
                               (UnknownType, UnresolvedAdtType)))


@dataclass(frozen=True)
class NeverResult:
    """A function type whose result is `Never` meeting, inside a pair of
    types, one whose result has a value (#1909): the pair as they meet.
    *handed* where they meet at a function's parameter, so that *never* is
    the type of a value the position hands the function value."""

    never: FunctionType
    valued: FunctionType
    handed: bool


def never_result(
    sub: Type, sup: Type, parts: PartsAt,
) -> NeverResult | None:
    """Where in the pair *sub* at *sup* a function type whose result is
    `Never` meets one whose result has a value it would fit otherwise,
    outermost first; ``None`` where it does nowhere.  What E193 names; the
    rule is `_is_never_for_a_value`'s."""
    seen: set[tuple[Type, Type]] = set()
    pairs = [(sub, sup, False)]
    while pairs:
        a, b, handed = pairs.pop()
        a, b = base_type(a), base_type(b)
        if a == b or (a, b) in seen:
            continue
        asks: list[tuple[Type, Type, bool]] = []
        if isinstance(a, FunctionType) and isinstance(b, FunctionType):
            if len(a.params) != len(b.params):
                continue
            if _is_never_for_a_value(a, b) and is_formal_subtype(
                    a.return_type, b.return_type, parts):
                return NeverResult(a, b, handed)
            asks = [*((own_at, own, not handed)
                      for own_at, own in zip(b.params, a.params)),
                    (a.return_type, b.return_type, handed)]
        elif isinstance(a, AdtType) and isinstance(b, AdtType):
            seen.add((a, b))
            asks = [(x, y, handed) for x, y in
                    _data_type_pairs(a, b, parts) or ()]
        pairs.extend(reversed(asks))
    return None


@dataclass(frozen=True)
class UnfitFunctionValue:
    """A function value that fits the function type it meets only by a
    narrowing (#1885, #1819): its parameter *index* narrower than the
    type's, or, where *index* is None, its result wider.  *value* is the
    value's function type and *position* the one it meets, each at the
    depth where they meet."""

    value: FunctionType
    position: FunctionType
    index: int | None


def _narrowing_erased(ty: Type) -> Type:
    """*ty* with every refinement taken to its base and every `Nat` to
    `Int`: what is left once a narrowing is set aside."""
    if isinstance(ty, RefinedType):
        return _narrowing_erased(ty.base)
    if isinstance(ty, PrimitiveType) and ty.name == "Nat":
        return INT
    if isinstance(ty, AdtType):
        return ty.with_args(tuple(_narrowing_erased(a) for a in ty.type_args))
    if isinstance(ty, FunctionType):
        return FunctionType(tuple(_narrowing_erased(p) for p in ty.params),
                            _narrowing_erased(ty.return_type), ty.effect)
    return ty


def fits_narrowing_aside(sub: Type, sup: Type, parts: PartsAt, *,
                         never_aside: bool = False) -> bool:
    """Whether *sub* fits *sup* once every narrowing in either is set
    aside (`_narrowing_erased`): a refinement taken to its base, a `Nat` to
    `Int`; and, with *never_aside*, each `Never` result E193 is about
    (`never_result`).  Where a function value fits its position only by a
    narrowing (`unfit_function_value`), the rest of the pair may still
    differ (a `String` beside a `Bool` component): E190 and E193 are
    reported only where it does not, and the flow's own mismatch
    otherwise."""
    return _fits(_narrowing_erased(sub), _narrowing_erased(sup), parts,
                 formal=False, never_aside=never_aside)


def unfit_function_value(
    sub: Type, sup: Type, parts: PartsAt,
) -> UnfitFunctionValue | None:
    """The function type in *sub* that meets its place in *sup* only by a
    narrowing (`Int` at `Nat`, a type at a refinement of it, a refinement
    at another): a parameter narrower than the place's, or a result wider,
    the rest of the pair fitting.  The case rule 9 refuses for E190
    (#1885, #1819).  Searched through a data type's type arguments and
    fields and a function type's result, outermost first; ``None`` where
    there is none."""
    seen: set[tuple[Type, Type]] = set()
    pairs = [(sub, sup)]
    while pairs:
        a, b = map(base_type, pairs.pop())
        if a == b or (a, b) in seen:
            continue
        if isinstance(a, FunctionType) and isinstance(b, FunctionType):
            found = _unfit_function(a, b, parts)
            if found is not None:
                return found
        elif isinstance(a, AdtType) and isinstance(b, AdtType):
            seen.add((a, b))
            pairs.extend(reversed(_data_type_pairs(a, b, parts) or ()))
    return None


def _unfit_function(sub: FunctionType, sup: FunctionType,
                    parts: PartsAt) -> UnfitFunctionValue | None:
    """`unfit_function_value` of two function types."""
    if len(sub.params) != len(sup.params):
        return None
    pairs = list(zip(sup.params, sub.params))
    if not (all(is_formal_subtype(_narrowing_erased(sp),
                                  _narrowing_erased(sbp), parts)
                for sp, sbp in pairs)
            and is_formal_subtype(_narrowing_erased(sub.return_type),
                                  _narrowing_erased(sup.return_type), parts)
            and is_effect_subtype(sub.effect, sup.effect)):
        return None
    for i, (sp, sbp) in enumerate(pairs):
        if not is_formal_subtype(sp, sbp, parts):
            return UnfitFunctionValue(sub, sup, i)
    if is_formal_subtype(sub.return_type, sup.return_type, parts):
        return None
    deeper = unfit_function_value(sub.return_type, sup.return_type, parts)
    return deeper or UnfitFunctionValue(sub, sup, None)


def numeric_join(left: Type, right: Type) -> Type | None:
    """Least upper bound of two numeric bases under the *formal* lattice.

    Used to type mixed arithmetic (``left <op> right``).  The result is the
    LUB of the two operand types under the only formal primitive subtyping
    rule among numerics — ``Nat <: Int`` (``Nat`` is ``{ @Int | @Int.0 >= 0 }``,
    a refinement subtype of ``Int``; spec §2.2.1, §2.8 rule 3).  Concretely:

    - identical bases            → that base (``Int⊔Int=Int``, ``Nat⊔Nat=Nat``)
    - ``Int`` mixed with ``Nat`` → ``Int``  (the formal LUB, either operand order)
    - anything else (e.g. ``Int``/``Float64``) → ``None`` (incompatible)

    Returns ``None`` when the two are not both numeric or have no common
    numeric supertype, so the caller can emit the type-mismatch diagnostic.

    This deliberately does **not** consult :func:`is_subtype`, whose
    ``Int <: Nat`` clause is a verifier-mediated narrowing *relaxation* (spec
    §2.8 rule 5 implementation note), not a formal widening.  Relying on that
    bidirectionality typed ``Int <op> Nat`` as ``Nat`` (#755) — dishonestly
    asserting non-negativity with no verifier obligation, against §0.2.2
    ("no implicit behaviour").
    """
    lb = base_type(left)
    rb = base_type(right)
    if lb not in NUMERIC_TYPES or rb not in NUMERIC_TYPES:
        return None
    if types_equal(lb, rb):
        return lb
    # The only cross-type numeric pair with a formal LUB is {Int, Nat} → Int
    # (Nat <: Int).  Float64 is incomparable to both.
    if {lb, rb} == {INT, NAT}:
        return INT
    return None


def held_effects(row: EffectRowType) -> frozenset[EffectInstance]:
    """The effects of *row* a program is held to: each entry but one that
    names nothing (`UnresolvedEffectInstance`), whose own error is already
    reported.  Every rule that asks what a call performs reads this;
    `ConcreteEffectRow.effects` is the row as written, for a message."""
    if not isinstance(row, ConcreteEffectRow):
        return frozenset()
    return frozenset(e for e in row.effects
                     if not isinstance(e, UnresolvedEffectInstance))


def is_effect_subtype(sub: EffectRowType, sup: EffectRowType) -> bool:
    """Check if effect row *sub* <: *sup* (subeffecting).

    Rules (Spec Chapter 7, Section 7.8):
    1. Reflexivity: E <: E
    2. Pure is bottom: effects(pure) <: effects(<...>)
    3. Subset: effects(<A, B>) <: effects(<A, B, C>)
    4. Open rows: if *sub* has an unresolved row variable, be permissive
       (full row-variable unification is deferred to #55).
    5. An entry of *sub* that names nothing asks nothing (`held_effects`).
    6. An entry at an argument the check does not know is the other row's
       entry of that effect, as an unknown type is compatible with any.
    """
    # Both pure
    if isinstance(sub, PureEffectRow) and isinstance(sup, PureEffectRow):
        return True

    # Pure is subtype of everything
    if isinstance(sub, PureEffectRow):
        return True

    # Concrete <: Pure only if the concrete row is empty
    if isinstance(sup, PureEffectRow):
        if isinstance(sub, ConcreteEffectRow):
            return not held_effects(sub)
        return False

    # Both concrete: sub.effects must be a subset of sup.effects
    if isinstance(sub, ConcreteEffectRow) and isinstance(sup, ConcreteEffectRow):
        # Unresolved row variable — be permissive until #55
        if sub.row_var is not None:
            return True
        # If sup has a row variable, the concrete effects must still subset
        return all(
            e in sup.effects or any(
                e.name == at.name and any(
                    contains_unknown(a) for a in (*e.type_args, *at.type_args))
                for at in sup.effects)
            for e in held_effects(sub))

    return False


def effects_equal(a: EffectRowType, b: EffectRowType) -> bool:
    """Structural equality for effect rows."""
    if isinstance(a, PureEffectRow) and isinstance(b, PureEffectRow):
        return True
    if isinstance(a, ConcreteEffectRow) and isinstance(b, ConcreteEffectRow):
        return a.effects == b.effects and a.row_var == b.row_var
    return False


def types_equal(a: Type, b: Type) -> bool:
    """Structural type equality."""
    if isinstance(a, UnknownType) or isinstance(b, UnknownType):
        return True
    if type(a) is not type(b):
        return False
    if isinstance(a, PrimitiveType) and isinstance(b, PrimitiveType):
        return a.name == b.name
    if isinstance(a, AdtType) and isinstance(b, AdtType):
        return (a.name == b.name
                and len(a.type_args) == len(b.type_args)
                and all(types_equal(x, y)
                        for x, y in zip(a.type_args, b.type_args)))
    if isinstance(a, FunctionType) and isinstance(b, FunctionType):
        return (len(a.params) == len(b.params)
                and all(types_equal(x, y)
                        for x, y in zip(a.params, b.params))
                and types_equal(a.return_type, b.return_type)
                and effects_equal(a.effect, b.effect))
    if isinstance(a, RefinedType) and isinstance(b, RefinedType):
        return types_equal(a.base, b.base)
    if isinstance(a, TypeVar) and isinstance(b, TypeVar):
        return a.name == b.name
    return a == b


def state_cell_decl_equal(cell: Type, declared: Type) -> bool:
    """The E336/E533 equality: does a handler state DECLARATION match the
    builtin State effect's resolved cell type?

    ``types_equal`` — deliberately NOT ``is_subtype``, which conflates
    ``Int``/``Nat`` (rule 3b) and erases refinements to their bases (rules
    5–7) — tightened for refined pairs: ``types_equal`` compares refined
    types by BASE only (predicates are the verifier's domain in
    subtyping), which would let a refined-vs-refined divergence lie
    (``@{... > 3}`` on ``State<{... < 10}>``).  Predicate AST ``==`` is
    structural and span-insensitive, so the same alias, two textually
    identical aliases, and identical literals all stay equal; only
    genuinely different predicates diverge.  Shared by the checker's
    concrete gate (E336) and the verifier's per-instantiation recheck
    (E533) so the two phases can never drift.
    """
    if not types_equal(cell, declared):
        return False
    return _refined_predicates_agree(cell, declared)


def _refined_predicates_agree(a: Type, b: Type) -> bool:
    """Structural predicate agreement at EVERY depth of two
    ``types_equal`` types — ``types_equal`` compares refined types by
    base only, at the top AND inside ADT type arguments, so
    ``Option<{@Int | P}>`` vs ``Option<{@Int | Q}>`` passed the
    round-3 top-level-only check (PR #1202 review round: E336 and E533
    silently accepted nested refined divergence)."""
    if isinstance(a, RefinedType) and isinstance(b, RefinedType):
        return (a.predicate == b.predicate
                and _refined_predicates_agree(a.base, b.base))
    if isinstance(a, RefinedType) or isinstance(b, RefinedType):
        # types_equal held, so a one-sided refinement means the pair
        # already diverges structurally — defensive False.
        return False
    if isinstance(a, AdtType) and isinstance(b, AdtType):
        return all(
            _refined_predicates_agree(x, y)
            for x, y in zip(a.type_args, b.type_args)
        )
    if isinstance(a, FunctionType) and isinstance(b, FunctionType):
        # A refined predicate inside a fn-typed position (param or
        # return) is a divergence surface too — `State<fn({@Int | P}
        # -> Int)>` with a `{@Int | Q}` declared param compiled
        # (round-9 review): recurse both.
        return (all(
            _refined_predicates_agree(x, y)
            for x, y in zip(a.params, b.params))
            and _refined_predicates_agree(a.return_type, b.return_type))
    return True


def contains_typevar(ty: Type) -> bool:
    """True if *ty* contains any TypeVar anywhere in its structure."""
    if isinstance(ty, TypeVar):
        return True
    if isinstance(ty, AdtType):
        return any(contains_typevar(a) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(contains_typevar(p) for p in ty.params)
                or contains_typevar(ty.return_type))
    if isinstance(ty, RefinedType):
        return contains_typevar(ty.base)
    return False


def read_open_as_unknown(
        ty: Type, rigid: Collection[str],
        holds: Callable[[str], Collection[int]]) -> Type:
    """*ty* with every type variable that is not one of *rigid* (the
    enclosing function's own, by name) read as unknown: one a call left
    open (`T$3`), a built-in's, or a callee's leaked raw.  What a value of
    *ty* is once nothing more is known of those variables, so `is_subtype`
    can judge it where it binds or flows (#1896): the context that fixes an
    open variable gives it a type of its own, and the enclosing function's
    variables stand for every type, so they match only themselves.

    A variable is read so only where no compiled behaviour depends on it,
    the positions `_Join` keeps (#1684): a function type is kept whole, and
    so is a data type's argument at a position *holds* names, the
    positions of that data type's parameters a constructor field holds
    inside a function type (`_behaviour_params`).  The function's
    behaviour was compiled at a type of its own, which no context fixes
    afterwards, so a `fn(X -> Int)` or a `Callback<X>` a call left open is
    no `fn(Int -> Int)` or `Callback<Int>`, and a binder claiming it would
    apply the function at a type it was not compiled for.

    A variable is the enclosing function's where its name is in *rigid*: a
    variable a call minted (`T$3`) never is, since a minted name holds a
    `$` and a declared one cannot (`UPPER_IDENT`)."""
    if isinstance(ty, TypeVar):
        if ty.name in rigid:
            return ty
        return UnknownType()
    if isinstance(ty, AdtType):
        held = holds(ty.name)
        return ty.with_args(tuple(
            a if i in held else read_open_as_unknown(a, rigid, holds)
            for i, a in enumerate(ty.type_args)))
    if isinstance(ty, RefinedType):
        return RefinedType(read_open_as_unknown(ty.base, rigid, holds),
                           ty.predicate)
    return ty


def is_unknown_like(ty: Type | None) -> bool:
    """Whether *ty* is a type no judgement holds a value to: the `Unknown`
    error recovery leaves, or the placeholder of a name nothing declares
    (`UnresolvedAdtType`, E136), whose own error is the one a judgement over
    it owes (#1563).  The early guard of every operator's check reads it,
    through any refinement over it (`{ @Qzt | P }`)."""
    if ty is None:
        return False
    return isinstance(base_type(ty), (UnknownType, UnresolvedAdtType))


def fresh_typevar_origin(ty: Type) -> str | None:
    """The declared name the fresh placeholder *ty* was minted for, `T` for
    `T$2`; None for any other type.  The writer of the form is
    `CallsMixin._fresh_typevar` (`vera/checker/calls.py`), which appends
    `$` and a number to a declared variable's name, and a declared name
    holds no `$` (`UPPER_IDENT` in `vera/grammar.lark`), so the name is
    the text before the one `$`."""
    if not isinstance(ty, TypeVar):
        return None
    head, mark, _ = ty.name.partition("$")  # pragma: no mutate — equivalent: `_fresh_typevar` appends one `$` to a declared name, which holds none (`UPPER_IDENT`), so the first `$` is the last
    return head if mark else None


def _is_fresh_typevar(ty: Type) -> bool:
    """A fresh, unresolved inference placeholder (`A$1` from _fresh_typevar).

    Distinct from a genuine callee forall var (`T`, no `$`): a fresh var is a
    "don't-know-yet" hole that a more-determined sibling binding should fill.
    """
    return fresh_typevar_origin(ty) is not None


def contains_fresh_typevar(ty: Type) -> bool:
    """True if *ty* contains a FRESH inference placeholder (`T$n`) anywhere.

    Distinct from :func:`contains_typevar`, which also matches rigid forall
    vars: a rigid `T` is a valid, fully-resolved type inside its own forall
    body, while a `$`-marked var is a hole inference has not filled (#993).
    """
    if isinstance(ty, TypeVar):
        return "$" in ty.name
    if isinstance(ty, AdtType):
        return any(contains_fresh_typevar(a) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(contains_fresh_typevar(p) for p in ty.params)
                or contains_fresh_typevar(ty.return_type))
    if isinstance(ty, RefinedType):
        return contains_fresh_typevar(ty.base)
    return False


def contains_unknown(ty: Type) -> bool:
    """True if a type no judgement holds a value to (:func:`is_unknown_like`:
    an empty literal's element type, an error's `Unknown`) stands anywhere
    in *ty* (#1684)."""
    if is_unknown_like(ty):
        return True
    ty = base_type(ty)
    if isinstance(ty, AdtType):
        return any(contains_unknown(a) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(contains_unknown(p) for p in ty.params)
                or contains_unknown(ty.return_type))
    return False


#: The hole a LITERAL leaves in an argument's type while a call's type
#: arguments are inferred (#1541, #1565), one for each set of integer types
#: the literals' values are in (#1605).
#:
#: An integer literal is an `Int` that takes its type from its context (spec
#: §4.2), so the `Int` the checker synthesizes for `0`, or for `0 - 3`, is
#: the literal's type only when nothing else fixes the position.  During
#: inference each such position is one of these placeholders instead: a
#: fresh var (`$` in the name), so any sibling binding a declared type
#: supplies fills it by the same #293 precedence a nullary constructor's
#: hole already has.  A position nothing else filled is then given the type
#: the call's result is expected at where that type holds the value of every
#: literal there, and failing that `Int`, the literals' own type — see
#: `ResolutionMixin._infer_type_args_in_context`.  Never leaves inference.
#:
#: `LITERAL_HOLE` is a literal written alone whose value is in `0 .. 255`,
#: which `Byte`, `Nat` and `Int` hold (a `Byte` context types a literal, not
#: arithmetic over literals, spec §4.2); `LITERAL_HOLE_NAT` any other
#: non-negative value, which `Nat` and `Int` hold; `LITERAL_HOLE_INT` a
#: negative value, or one the run time does not compute
#: (:func:`literal_hole`), which `Int` alone holds.
LITERAL_HOLE = TypeVar("$lit")
LITERAL_HOLE_NAT = TypeVar("$lit_nat")
LITERAL_HOLE_INT = TypeVar("$lit_int")

#: The integer types each hole's values are in, by the hole's name.
_LITERAL_HOLE_TYPES: dict[str, frozenset[str]] = {
    LITERAL_HOLE.name: frozenset({"Byte", "Nat", "Int"}),
    LITERAL_HOLE_NAT.name: frozenset({"Nat", "Int"}),
    LITERAL_HOLE_INT.name: frozenset({"Int"}),
}

#: The largest value `Int` and `Nat` hold, and the smallest `Int` does.
INT_MAX = 2 ** 63 - 1
INT_MIN = -(2 ** 63)


def literal_hole(value: int | None, *, alone: bool) -> TypeVar:
    """The hole of a literal position whose value is *value*, `None` where
    the run time computes no value for it (a division by zero, or a value
    outside `Int`'s range, which traps); *alone* where the position is a
    literal written alone, not arithmetic over literals."""
    if value is None or value < 0:
        return LITERAL_HOLE_INT
    if alone and value <= 255:
        return LITERAL_HOLE
    return LITERAL_HOLE_NAT


def is_literal_hole(ty: Type | None) -> TypeGuard[TypeVar]:
    """True iff *ty* is a literal hole, of any value."""
    return isinstance(ty, TypeVar) and ty.name in _LITERAL_HOLE_TYPES


def literal_hole_holds(hole: TypeVar, ty: Type) -> bool:
    """Whether the literal hole *hole*'s values are all values of *ty*, an
    integer type (a refinement's caller passes its base: the predicate is
    the narrowing the literal then meets where it is bound)."""
    return (isinstance(ty, PrimitiveType)
            and ty.name in _LITERAL_HOLE_TYPES[hole.name])


def meet_literal_holes(a: TypeVar, b: TypeVar) -> TypeVar:
    """The hole of a position two literal holes share: the one whose types
    hold the values of both (each hole's set holds the next's)."""
    return (a if _LITERAL_HOLE_TYPES[a.name] <= _LITERAL_HOLE_TYPES[b.name]
            else b)


def default_literal_holes(ty: Type) -> Type:
    """*ty* with every hole given the literals' own type, `Int`.

    A hole stands for a literal, so it occurs where a literal's type does:
    at the top, or inside a data type's arguments (an array, a tuple, an
    `Option` built around literals).  A function type is always written, a
    closure's parameters and result included, so none holds a hole, and it
    is returned as it is."""
    if is_literal_hole(ty):
        return INT
    if isinstance(ty, AdtType):
        return ty.with_args(tuple(default_literal_holes(a)
                                  for a in ty.type_args))
    return ty


def contains_literal_hole(ty: Type) -> bool:
    """True iff a literal hole (:func:`is_literal_hole`) occurs anywhere in
    *ty*."""
    if isinstance(ty, TypeVar):
        return is_literal_hole(ty)
    if isinstance(ty, AdtType):
        return any(contains_literal_hole(a) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (any(contains_literal_hole(p) for p in ty.params)
                or contains_literal_hole(ty.return_type))
    if isinstance(ty, RefinedType):
        return contains_literal_hole(ty.base)
    return False


def literal_takes_context(soft: Type, context: Type) -> bool:
    """True iff *context* holds a `Nat` or a `Byte`, or a refinement of
    one, at a position where *soft* holds a literal hole whose values it
    holds, at any depth of a composite (#1541, PR #1583 review, #1605).

    *soft* is a generic call's result with each position its literals
    decided a hole (``ResolutionMixin._literal_soft_type``).  Inferred
    without *context*, such a position is the literals' own `Int`; checked
    against *context* it is the `Nat` or `Byte` there, which the verifier
    then proves of each literal where it is passed.  A position whose
    literals' values the type does not hold (a negative one at a `Nat`)
    keeps its `Int`, and the narrowing is the binding's, of the call's
    result."""
    while isinstance(context, RefinedType):
        context = context.base
    if is_literal_hole(soft):
        return literal_hole_holds(soft, context) and context != INT
    if (isinstance(soft, AdtType) and isinstance(context, AdtType)
            and soft.name == context.name
            and len(soft.type_args) == len(context.type_args)):
        return any(literal_takes_context(h, c)
                   for h, c in zip(soft.type_args, context.type_args))
    return False


def literal_context(soft: Type | None, ty: Type, context: Type) -> Type:
    """The part of *context* that a value of type *ty* takes from it
    without being narrowed (W203, #1605): *context*'s type where *soft*
    (*ty* with each position its literals decided a hole,
    ``ResolutionMixin._literal_soft_type``) holds a hole whose values that
    type holds (:func:`literal_takes_context`), and where *ty* left the
    position open; *ty*'s own type at every other position.

    An index read's expected type is the element's: the array it reads is
    held to nothing, the narrowing being the binding's, of the element
    read.  Checked against this, the array's literals still take the
    element's type where it holds their values, and no element is held to
    a type it does not have."""
    if is_literal_hole(soft):
        if not literal_takes_context(soft, context):
            return ty
        # A refinement gives its base, as `fill_literal_holes` does: the
        # literal takes the type that holds its value, and the array an
        # index reads is held to nothing, so it carries no narrowing.
        while isinstance(context, RefinedType):
            context = context.base
        return context
    if is_unknown_like(ty) or _is_fresh_typevar(ty):
        return context
    base = context
    while isinstance(base, RefinedType):
        base = base.base
    if (isinstance(ty, AdtType) and isinstance(base, AdtType)
            and ty.name == base.name
            and len(ty.type_args) == len(base.type_args)):
        softs: tuple[Type | None, ...] = (
            soft.type_args
            if (isinstance(soft, AdtType) and soft.name == ty.name
                and len(soft.type_args) == len(ty.type_args))
            else (None,) * len(ty.type_args))
        return ty.with_args(tuple(
            literal_context(s, t, c)
            for s, t, c in zip(softs, ty.type_args, base.type_args)))
    return ty


def fill_literal_holes(ty: Type, source: Type | None) -> Type:
    """*ty* with each literal hole replaced by the integer type at the same
    position of *source*, where that type holds the value of every literal
    at the hole (:func:`literal_hole_holds`; #1605).

    A hole aligned with a refinement takes the refinement's integer base.
    A hole whose aligned position in *source* is anything else — missing,
    another type, an integer type that does not hold the literals' values —
    stays a hole, so a later source (or the final default) decides it: a
    literal is never given a type it cannot have, and the expected type
    never overrides what the literals' values fix.  A refinement is not
    adopted into the instantiation: the literal still meets it as the
    target of the argument it sits in, and adopting it would give the whole
    construction the refined type, which a join with a sibling of the base
    type then reads as its own.
    """
    if is_literal_hole(ty):
        # A refinement's integer base is the literal's type there (PR #1583
        # review): `let @Small = id(5)` over a refinement of `Nat` is `id`
        # at `Nat`, where the 5 meets the predicate as `let @Small = 5`
        # does.  The refinement itself is not adopted (above).
        while isinstance(source, RefinedType):
            source = source.base
        if source is not None and literal_hole_holds(ty, source):
            return source
        return ty
    # A refinement of a composite gives its base too: the holes below take
    # the types at their positions in it, and the refinement is met where
    # the value binds, as it is for a value of the base type.
    while isinstance(source, RefinedType):
        source = source.base
    if (isinstance(ty, AdtType) and isinstance(source, AdtType)
            and ty.name == source.name
            and len(ty.type_args) == len(source.type_args)):
        return ty.with_args(tuple(
            fill_literal_holes(a, b)
            for a, b in zip(ty.type_args, source.type_args)))
    # A function type holds no hole (`default_literal_holes`), so it is
    # returned as it is.
    return ty


def _literal_can_have(ty: Type) -> bool:
    """Whether an integer literal can have type *ty*: an integer type (a
    literal is typed `Byte` in a `Byte` context) or a refinement of one.
    A literal meeting any other type in a shared type head is the same
    conflict its `Nat` was before holes existed (#898, #1541).  A type
    variable never reaches here: `merge_inferred_types` settles a hole
    against one first."""
    base = ty
    while isinstance(base, RefinedType):
        base = base.base
    return (isinstance(base, PrimitiveType)
            and base.name in ("Int", "Nat", "Byte"))


def merge_inferred_types(
    a: Type, b: Type, nested: bool = False,
) -> tuple[Type, bool]:
    """Merge two candidate inferred types for one type variable (#898).

    When a generic's type variable is bound by several constructor-literal
    arguments — a sparse multi-parameter ADT where each argument pins a
    *different* type parameter — the per-argument inferred types share a
    parameterised head but disagree on which positions are known:

        Res<?, Int>  ⊔  Res<String, ?>  =  Res<String, Int>

    (`?` is a fresh inference placeholder, `A$1`).  Returns ``(merged, conflict)``:

    - A fresh placeholder on either side yields to the other side (the
      more-determined binding wins), never a conflict.
    - Two same-named ``AdtType`` heads merge position-wise, recursively; a
      per-position conflict propagates.
    - Two ``Nat``/``Int`` primitives merge to their formal LUB (``Int``) — the
      only concrete-primitive subtyping relation — and are not a conflict.
    - Structurally-equal types merge to themselves.

    ``conflict`` is reported ONLY for an irreconcilable mismatch that occurs at
    a **nested type-argument position** of a shared parameterised head (the
    sparse-ADT case the merge exists for, `MkOk("x")` vs `MkOk(5)` → the `A`
    position disagrees `String` vs `Int`).  A **top-level** mismatch between two
    otherwise-unrelated candidate bindings (e.g. `set_add(@Set<Nat>.0, "oops")`
    binds `T` to `Nat` from the container and `String` from the element) is NOT
    a merge scenario — it is an ordinary argument-type mismatch — so the first
    binding is kept and ``conflict`` stays ``False``, letting the normal
    subtype check emit the precise "expected Nat" `E202`.  ``nested`` tracks
    whether we are already inside such a structural merge.
    """
    # A fresh placeholder is a hole — take the other (more-determined) side.
    # Between two holes, a literal's (#1541) outranks a nullary
    # constructor's: the literal still has a type to fall back on, and the
    # other hole has none, so keeping it would leave the variable unresolved.
    # Two literals' holes meet at the one whose types hold both values
    # (#1605: `second(-3, 5)` leaves `Int` alone open).
    if _is_fresh_typevar(a):
        if is_literal_hole(a) and is_literal_hole(b):
            return (meet_literal_holes(a, b), False)
        if is_literal_hole(a) and _is_fresh_typevar(b):
            return (a, False)
        if is_literal_hole(a):
            if isinstance(b, TypeVar):
                return (a, False)  # the same rule, in the other order
            return (b, nested and not _literal_can_have(b))
        return (b, False)
    if _is_fresh_typevar(b):
        if is_literal_hole(b):
            if isinstance(a, TypeVar):
                # A type variable yields to the literal: one leaked
                # unresolved from a nested generic call, as it yields to any
                # concrete type (#970's dual in `_unify_for_inference`), and
                # the enclosing function's rigid one, which a literal cannot
                # have.  The hole then takes the literal's own type, and the
                # argument the variable types is checked against it — a
                # rigid `T` there is refused (E202), as before #1541.
                return (b, False)
            return (a, nested and not _literal_can_have(a))
        return (a, False)
    # Already structurally identical — nothing to reconcile.
    if types_equal(a, b):
        return (a, False)
    # Same parameterised head — merge each type-argument position.  This is the
    # ONLY case that improves on first-argument-wins: two sparse constructor
    # arguments each pinning a different type parameter (`Res<?, Int>` and
    # `Res<String, ?>`).  Positions recurse as ``nested`` so a real disagreement
    # there is an E205 conflict.
    if (isinstance(a, AdtType) and isinstance(b, AdtType)
            and a.name == b.name and len(a.type_args) == len(b.type_args)):
        merged_args: list[Type] = []
        any_conflict = False
        for pa, pb in zip(a.type_args, b.type_args):
            m, c = merge_inferred_types(pa, pb, nested=True)
            merged_args.append(m)
            any_conflict = any_conflict or c
        return (AdtType(a.name, tuple(merged_args)), any_conflict)
    # A refinement merges as its base (subtyping treats it as the base).
    if isinstance(a, RefinedType) or isinstance(b, RefinedType):
        base_a = a.base if isinstance(a, RefinedType) else a
        base_b = b.base if isinstance(b, RefinedType) else b
        m, c = merge_inferred_types(base_a, base_b, nested=nested)
        return (m, c)
    # Nat/Int — the sole concrete-primitive subtyping pair — only when merging a
    # NESTED type-argument position (`Res<Nat, ?>` ⊔ `Res<Int, ?>` → the LUB
    # `Int`).  At the TOP LEVEL, keep the first binding (below) so an existing
    # `@Nat`↔`@Int` narrowing obligation on a sibling argument (#747:
    # `pick(@Nat.0, @Int.0)`) is preserved exactly as under first-argument-wins.
    if (nested
            and isinstance(a, PrimitiveType) and isinstance(b, PrimitiveType)
            and {a.name, b.name} == {"Nat", "Int"}):
        return (PrimitiveType("Int"), False)
    # Anything else: keep the first binding — identical to the pre-#898
    # first-argument-wins behaviour.  A TOP-LEVEL mismatch is an ordinary
    # argument-type error the caller's subtype check reports precisely (no
    # spurious E205); only a NESTED disagreement inside a shared parameterised
    # head is a genuine conflict.
    return (a, nested)


def substitute(ty: Type, mapping: dict[str, Type], *,
               rows: bool = False) -> Type:
    """Apply a type-variable substitution.  A function type's effect row is
    left as it is written unless *rows*, which a comparison of two instances
    asks for: `fn(Unit -> Unit) effects(<State<T>>)` at two arguments is two
    types (#1909)."""
    if isinstance(ty, TypeVar):
        return mapping.get(ty.name, ty)
    if isinstance(ty, AdtType):
        new_args = tuple(substitute(a, mapping, rows=rows)
                         for a in ty.type_args)
        return ty.with_args(new_args)
    if isinstance(ty, FunctionType):
        new_params = tuple(substitute(p, mapping, rows=rows)
                           for p in ty.params)
        new_ret = substitute(ty.return_type, mapping, rows=rows)
        return FunctionType(new_params, new_ret, substitute_effect(
            ty.effect, mapping) if rows else ty.effect)
    if isinstance(ty, RefinedType):
        return RefinedType(substitute(ty.base, mapping, rows=rows),
                           ty.predicate)
    # PrimitiveType, UnknownType — unchanged
    return ty


def substitute_effect(eff: EffectRowType,
                      mapping: dict[str, Type]) -> EffectRowType:
    """Apply a type-variable substitution to an effect row."""
    if isinstance(eff, ConcreteEffectRow):
        new_effects = frozenset(
            e.with_args(tuple(substitute(a, mapping) for a in e.type_args))
            for e in eff.effects
        )
        return ConcreteEffectRow(new_effects, eff.row_var)
    return eff

# The span-keyed side-table shapes, spelled once (#987).  ``SpanKey`` is
# ``ast.span_key``'s tuple — (line, col, end_line, end_col) — and a
# ``SpanTypeTable`` maps it to the checker's recorded ``Type`` for that
# expression.  ``ModuleArtifacts`` maps a resolved module's path tuple to its
# own ``(expr_semantic_types, expr_target_types)`` table pair.
SpanKey = tuple[int, int, int, int]
SpanTypeTable = dict[SpanKey, Type]
ModuleArtifacts = dict[tuple[str, ...], tuple[SpanTypeTable, SpanTypeTable]]
