"""Type resolution mixin — AST TypeExpr to semantic Type conversion.

Provides _resolve_type, _resolve_named_type, _resolve_effect_row,
_resolve_effect_ref, _slot_type_name and _unify_for_inference methods
extracted from TypeChecker.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from vera import ast, naming
from vera.errors import span_bounds, span_text
from vera.formatter import format_decl_canonical
from vera.lowering import (
    ROW_TYPE_ARGUMENT,
    ROW_VARIABLE,
    collection_component_refusal,
    effect_row_entry_refusal,
)
from vera.checker.registration import (
    _RESERVED_TYPE_PREFIX_RE,
    builtin_effect_names,
)
from vera.types import (
    INT,
    INT_MAX,
    INT_MIN,
    NAT,
    PRIMITIVES,
    REMOVED_ALIASES,
    AdtType,
    ConcreteEffectRow,
    EffectInstance,
    EffectRowType,
    FunctionType,
    PrimitiveType,
    PureEffectRow,
    RefinedType,
    Type,
    TypeVar,
    UnknownType,
    UnresolvedAdtType,
    base_type,
    contains_fresh_typevar,
    contains_literal_hole,
    contains_unknown,
    default_literal_holes,
    erases_to_unit,
    fill_literal_holes,
    fresh_typevar_origin,
    is_unknown_like,
    is_literal_hole,
    literal_hole,
    meet_literal_holes,
    merge_inferred_types,
    written_effect,
    pretty_type,
    strip_builtin_typevar_marker,
    substitute,
    types_equal,
)

def same_type_and_facts(a: Type, b: Type) -> bool:
    """Whether *a* and *b* are one type stating the same facts: equal as
    types (`types_equal`, which reads a refinement as its base) and as
    values, so two refinements of one base with different predicates are
    two types (PR 1864 review).  Where it says no for two types that are
    the same, the join of the two is that type; where it says yes, they
    agree."""
    return types_equal(a, b) and a == b


def _bound_parts(pattern: Type, concrete: Type, expr: ast.Expr | None,
                 met: dict[str, list[tuple[ast.Expr | None, Type]]],
                 *, into_functions: bool = False) -> None:
    """Each type a type variable of *pattern* meets in *concrete*, with
    *expr*, the expression whose type *concrete* is, where the variable is
    the whole of *pattern* (the head, where the join reads an `Int`
    expression's static sign) and ``None`` below it (#1684).  A position
    *concrete* leaves open (a variable, a literal's hole, the unknown)
    gives the variable nothing.

    A function type in *pattern* is passed by unless *into_functions*: a
    variable at a function-typed argument's positions is fixed by their
    polarity (spec §4.2, `_apply_polarity_pins`), not by the join of the
    arguments' types, so `apply2(@Int.0, fn(@Int -> @Nat) { .. })` is at
    `Int`.  A variable bound to a whole function type (`second(f, g)`)
    meets it at the head, where the join reads it."""
    pattern = base_type(pattern)
    if isinstance(pattern, TypeVar):
        if (contains_literal_hole(concrete)
                or contains_fresh_typevar(concrete)
                or contains_unknown(concrete)
                or isinstance(base_type(concrete), TypeVar)):
            return
        met.setdefault(pattern.name, []).append((expr, concrete))
        return
    concrete = base_type(concrete)
    if (isinstance(pattern, AdtType) and isinstance(concrete, AdtType)
            and pattern.name == concrete.name
            and len(pattern.type_args) == len(concrete.type_args)):
        for p, c in zip(pattern.type_args, concrete.type_args):
            _bound_parts(p, c, None, met, into_functions=into_functions)
    elif (into_functions
            and isinstance(pattern, FunctionType)
            and isinstance(concrete, FunctionType)
            and len(pattern.params) == len(concrete.params)):
        for p, c in zip(pattern.params, concrete.params):
            _bound_parts(p, c, None, met, into_functions=True)
        _bound_parts(pattern.return_type, concrete.return_type, None, met,
                     into_functions=True)


@dataclass(frozen=True)
class _Pin:
    """A type variable a function-typed argument fixes by the polarity of
    the position it holds there (spec §4.2): *up* where the argument
    declares `Int` (or a type over it) at a positive position, a return or
    a parameter's parameter, whose values the generic receives; down where
    it declares `Nat` at a negative one, a parameter, which the generic
    fills."""

    var: str
    up: bool
    path: tuple[tuple[str, int], ...]
    """The position, outermost first: ``("ret", 0)`` or ``("param", i)``
    for each function type the walk entered."""


@dataclass
class _Pins:
    """What one argument's unification pins, and where the walk is."""

    found: list[_Pin] = field(default_factory=list)
    path: list[tuple[str, int]] = field(default_factory=list)
    #: Every type the argument's function type gives each variable, at
    #: every position it holds there (`written_once`).
    met: dict[str, list[Type]] = field(default_factory=dict)

    def written_once(self) -> list[_Pin]:
        """The pins that stand: an argument that gives a variable one
        refinement at every position it holds there (`fn(@Pos -> @Pos)`)
        pins nothing, so the variable is what unification and the other
        arguments make it; the pin chooses between `Int` and `Nat` only
        where the positions differ, and never widens a type all of them
        state to its base (spec §4.2)."""
        def written(var: str) -> bool:
            types = self.met.get(var, [])
            return (bool(types) and base_type(types[0]) != types[0]
                    and all(same_type_and_facts(t, types[0])
                            for t in types[1:]))
        return [pin for pin in self.found if not written(pin.var)]


def _record_pin(var: str, concrete: Type, polarity: int, pins: _Pins) -> None:
    """Record *var*'s pin where a function-typed argument declares `Int` (or
    a type over it) at a positive position or `Nat` (or a type over it) at a
    negative one; any other meeting pins nothing."""
    base = base_type(concrete)
    if polarity > 0 and base == INT:
        pins.found.append(_Pin(var, True, tuple(pins.path)))
    elif polarity < 0 and base == NAT:
        pins.found.append(_Pin(var, False, tuple(pins.path)))


def _position_text(path: tuple[tuple[str, int], ...], index: int,
                   same: bool) -> str:
    """*path* in words, outermost first: ``its return``, ``its parameter
    0``, ``the return of its parameter 0``; ``argument {index}'s`` in place
    of ``its`` when a refusal's two positions are in different arguments."""
    owner = "its" if same else f"argument {index}'s"
    if not path:
        return owner
    kind, i = path[0]
    text = f"{owner} return" if kind == "ret" else f"{owner} parameter {i}"
    for kind, i in path[1:]:
        text = (f"the return of {text}" if kind == "ret"
                else f"parameter {i} of {text}")
    return text


#: The arithmetic operators a literal-only expression may combine literals
#: with.
_LITERAL_ARITH = (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL,
                  ast.BinOp.DIV, ast.BinOp.MOD)


def is_literal_only(expr: ast.Expr) -> bool:
    """True iff *expr* is an integer literal, or arithmetic and negation
    over nothing but integer literals (`0 - 3`, `-3`, `(1 - 4) * 2`).

    Such an expression has no declared type anywhere in it, so the type it
    has is the one its context gives it (spec §4.2) — see
    :meth:`ResolutionMixin._literal_soft_type`.
    """
    if isinstance(expr, ast.IntLit):
        return True
    if isinstance(expr, ast.UnaryExpr):
        return expr.op == ast.UnaryOp.NEG and is_literal_only(expr.operand)
    if isinstance(expr, ast.BinaryExpr) and expr.op in _LITERAL_ARITH:
        return is_literal_only(expr.left) and is_literal_only(expr.right)
    return False


def literal_value(expr: ast.Expr) -> int | None:
    """The value of *expr*, a literal-only expression (:func:`is_literal_only`),
    as the run time computes it (spec §4.2, #1605): exact integer
    arithmetic, `/` truncating toward zero and `%` taking the dividend's
    sign (`i64.div_s`, `i64.rem_s`).  `None` where the run time computes no
    value: a division by zero, or a negation or an operation whose result is
    outside `Int`'s range, which traps.  A literal's own range is E149's
    (§4.2), so a literal is read as written."""
    if isinstance(expr, ast.IntLit):
        return expr.value
    if isinstance(expr, ast.UnaryExpr):
        operand = literal_value(expr.operand)
        return None if operand is None else _in_int_range(-operand)
    if not isinstance(expr, ast.BinaryExpr):  # pragma: no cover — defensive: the one caller asks `is_literal_only` first
        return None
    left, right = literal_value(expr.left), literal_value(expr.right)
    if left is None or right is None:
        return None
    if expr.op == ast.BinOp.ADD:
        return _in_int_range(left + right)
    if expr.op == ast.BinOp.SUB:
        return _in_int_range(left - right)
    if expr.op == ast.BinOp.MUL:
        return _in_int_range(left * right)
    if right == 0:
        return None
    quotient = abs(left) // abs(right) * (1 if (left < 0) == (right < 0)
                                          else -1)
    if expr.op == ast.BinOp.DIV:
        return _in_int_range(quotient)
    return left - right * quotient


def _in_int_range(value: int) -> int | None:
    """*value*, or `None` where it is outside `Int`'s range."""
    return value if INT_MIN <= value <= INT_MAX else None


class ResolutionMixin:
    """Methods for resolving AST type expressions into semantic types."""

    # -----------------------------------------------------------------
    # Type resolution: AST TypeExpr -> semantic Type
    # -----------------------------------------------------------------

    def _refuse_array_component(self, te: ast.NamedType,
                                arg_te: ast.TypeExpr, name: str, role: str,
                                arg: Type) -> None:
        """E135 for a Map or Set type *te* whose *role* component, written
        *arg_te*, is an Array (#1680).  The fix replaces the component as
        written: String for a key or an element, which a map compares by
        content, and for a value a one-constructor data type holding the
        array."""
        written = span_text(self.source, te.span)
        component = span_text(self.source, arg_te.span)
        outer = span_bounds(self.source, te.span)
        inner = span_bounds(self.source, arg_te.span)
        if role == "value":
            advice = ("Store the array by reference, in an Option, which a "
                      "map holds as a value")
            stand_in = None if component is None else f"Option<{component}>"
        else:
            advice = (f"{'Key the map' if name == 'Map' else 'Hold the set'} "
                      f"by a type it compares by content, such as String, "
                      f"the array's show text")
            stand_in = "String"
        if (written is not None and component is not None
                and stand_in is not None and outer is not None
                and inner is not None):
            # By the component's position, not its text, which the type's
            # other component can share (`Map<Array<Int>, Array<Int>>`).
            lo, hi = inner[0] - outer[0], inner[1] - outer[0]
            if written[lo:hi] == component:
                fixed = written[:lo] + stand_in + written[hi:]
                advice += f": replace '{written}' with '{fixed}'"
        self._error(
            te,
            f"'{name}' with an Array {role} type '{pretty_type(arg)}' is not "
            f"supported.",
            rationale=(f"A {name} {role} is stored through an operation "
                       f"generated for its representation, and none is "
                       f"generated for an Array, a (ptr, len) pair, so the "
                       f"{name.lower()} operations would not compile."),
            fix=advice + ".",
            spec_ref='Chapter 9, Section 9.4 "Built-in Collections"',
            error_code="E135",
        )

    def _resolve_type(self, te: ast.TypeExpr) -> Type:
        """Convert an AST TypeExpr into a resolved semantic Type.

        The resolution is recorded by the type expression's identity
        (#1525), beside each expression's type: code generation lays out a
        value declared at a type the program writes (a parameter, a `let`,
        a binder, a cell) by the type it resolves to, an alias's target
        under the alias's arguments, and never by its spelling.  An
        unresolved type records nothing, so a resolution made where the
        type does not resolve never stands for one made where it does."""
        ty = self._resolve_type_expr(te)
        if (self.node_semantic_types is not None and te.node_id is not None
                and not isinstance(ty, UnknownType)):
            self.node_semantic_types[te.node_id] = ty
        return ty

    def _resolve_type_expr(self, te: ast.TypeExpr) -> Type:
        if isinstance(te, ast.NamedType):
            return self._resolve_named_type(te)
        if isinstance(te, ast.FnType):
            params = tuple(self._resolve_type(p) for p in te.params)
            ret = self._resolve_type(te.return_type)
            eff = self._resolve_effect_row(te.effect)
            return FunctionType(params, ret, eff)
        if isinstance(te, ast.RefinementType):
            base = self._resolve_type(te.base_type)
            return RefinedType(base, te.predicate)
        return UnknownType()

    def _resolve_named_type(self, te: ast.NamedType) -> Type:
        """Resolve a named type (possibly parameterised)."""
        name = te.name

        # Type variable?
        if name in self.env.type_params:
            return self.env.type_params[name]

        # Primitive?
        if name in PRIMITIVES and not te.type_args:
            return PRIMITIVES[name]

        # Type alias?  Any of this namespace's, wherever it is declared, by
        # THE ALIAS RULE (#1552): inside an alias body, not one declared after
        # it on a cycle of mentions with it.
        alias = self._ns_aliases.lookup(name)
        if alias:
            # #660 — validate type-argument arity against the alias's
            # declared type parameters.  Pre-fix the `zip` below
            # silently truncated on length mismatch, producing a
            # substitution where some alias-local names stayed
            # unsubstituted; downstream codegen then leaked literal
            # alias-local names into mono suffixes (`option_map$Int_B`)
            # and the call site referenced a non-existent
            # function-table entry → `unknown table 0: table index
            # out of bounds` at runtime.  The arity mismatch is a
            # user error that the type checker is the right place
            # to surface.
            n_supplied = len(te.type_args) if te.type_args else 0
            n_expected = (
                len(alias.type_params) if alias.type_params else 0
            )
            if n_supplied != n_expected:
                params_phrase = (
                    f"`<{', '.join(alias.type_params)}>`"
                    if alias.type_params
                    else "no type parameters"
                )
                self._error(
                    te,
                    f"Type alias `{name}` expects {n_expected} type "
                    f"argument(s) but {n_supplied} supplied.",
                    rationale=(
                        f"`{name}` is declared with {params_phrase}.  "
                        f"Each use of the alias must supply exactly "
                        f"{n_expected} type argument(s) so the alias "
                        f"body can be fully instantiated.  Without "
                        f"complete arguments, downstream code "
                        f"generation cannot bind the alias-local "
                        f"type variables and may leak them into "
                        f"mangled symbol names — see #660."
                    ),
                    fix=(
                        f"Supply the missing type argument(s) at "
                        f"every use site of `{name}`, e.g. "
                        f"`{name}<Int" + (", Int" * max(0, n_expected - 1)) + ">`."
                        if n_supplied < n_expected
                        else f"Remove the extra type argument(s) "
                             f"so that `{name}` is given exactly "
                             f"{n_expected}."
                    ),
                    spec_ref='Chapter 2, Section 2.6.3 "Type Aliases with Refinements"',
                    error_code="E133",
                )
                return UnknownType()
            if te.type_args and alias.type_params:
                args = tuple(self._resolve_type(a) for a in te.type_args)
                mapping = dict(zip(alias.type_params, args))
                return substitute(alias.resolved_type, mapping)
            return alias.resolved_type

        # ADT or parameterised built-in?  The type the name denotes HERE,
        # typed by its declaration's identity (#1694): a module's own type
        # and each one an import admits are named by their link names.
        adt = self.env.lookup_type(name)
        if adt is not None:
            if te.type_args and not (adt.type_params or ()):
                # #1372 fix round: a declared ADT applied to type arguments it
                # does not declare.  Refused HERE, at check, because a
                # declaration shadows every built-in reading of its name
                # (§8.4.1) — so under `private data Array { MkArr(Int) }` the
                # head of `Array<Array>` is that declaration, which takes no
                # arguments, and there is no container left for the arguments
                # to belong to.  Accepting it built an `AdtType("Array",
                # (…,))` that no constructor can produce, and every codegen
                # path that met it went wrong differently: the index emit
                # refused it, while `array_length` / `array_map` /
                # `array_fold` passed one word where the built-in pops a
                # (ptr, len) pair and shipped a `.wasm` that fails to load at
                # rc 0 with no diagnostic.  One rule at the resolution spine
                # closes all seven element shapes at once, and no codegen path
                # can reach any of them.
                #
                # Only the ZERO-arity direction is refused.  Under-application
                # of a parameterised ADT (`@Option` for `Option<T>`) is a
                # separate question with its own inference story, and widening
                # this to full arity equality would refuse programs that
                # compile correctly today.
                self._error(
                    te,
                    f"'{name}' is declared with no type parameters, so it "
                    f"cannot be applied to type arguments.",
                    rationale=(
                        f"A `data` declaration shadows every built-in "
                        f"reading of its name (Chapter 8, Section 8.4.1), so "
                        f"'{name}' here is this namespace's own declaration "
                        f"and not any built-in container of that name.  It "
                        f"declares no type parameters, so there is nothing "
                        f"for the type arguments to bind to."
                    ),
                    fix=(
                        f"Write '{name}' with no type arguments, or rename "
                        f"the declaration if you meant the built-in type of "
                        f"that name — a declaration in scope always wins."
                    ),
                    spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
                    error_code="E135",
                )
                # Report, then resolve EXACTLY as before.  The program is
                # already refused, so the type only has to stay consistent
                # with what `vera.naming._resolve_named` produces for the
                # same expression — and dropping the arguments here made the
                # checker and the renderer disagree about
                # `Option<Decimal<Int>>`, which is the very divergence class
                # this PR exists to close (`test_slot_naming_differential`
                # caught it).
                return AdtType(
                    adt.name,
                    tuple(self._resolve_type(a) for a in te.type_args))
            if te.type_args:
                args = tuple(self._resolve_type(a) for a in te.type_args)
                return AdtType(adt.name, args)
            return AdtType(adt.name, ())

        # A data type this namespace declares further down, met during
        # registration: the type its declaration registers under, ahead of
        # every built-in reading of its name as the registered one is
        # (#1552), so `type M = Float;` above `data Float` means the
        # declaration, as it does below it.
        if name in self._forward_data_names:
            return AdtType(self._type_identity(name), tuple(
                self._resolve_type(a) for a in te.type_args
            ) if te.type_args else ())

        # Decimal is a non-parameterised built-in opaque type
        if name == "Decimal":
            # #1563: written with arguments under a refused `data Decimal`,
            # the name was written against the declaration, whose E158 is
            # the one error it owes; it resolves as the built-in, as
            # `vera.naming` renders it.
            if te.type_args and name not in self._refused_type_names:
                self._error(
                    te, "Decimal does not accept type arguments.",
                    rationale=(
                        "`Decimal` is a non-parameterised, opaque "
                        "built-in type, so it takes no type "
                        "arguments.  Writing it with a `<...>` "
                        "argument list applies it as if it were a "
                        "generic type, which the type system does "
                        "not permit."
                    ),
                    fix="Write `Decimal` with no type arguments.",
                    spec_ref='Chapter 9, Section 9.7.2 "Decimal"',
                    error_code="E134",
                )
            return AdtType(name, ())

        # Array, Tuple, Map, Set (built-in parameterised types)
        if name in ("Array", "Tuple", "Map", "Set"):
            if te.type_args:
                args = tuple(self._resolve_type(a) for a in te.type_args)
                # #945: an `Array<T>` whose element erases to a zero-size type
                # (`Unit`, or a `Future` transparently wrapping one) has no
                # valid WASM element layout — the element store/load would act
                # on a slot that holds no value, so the array compiles to
                # INVALID WASM (rejected by wasmtime at load) on a check-green +
                # verify-green program.  Reject at check: the element is
                # degenerate (`Array<Unit>` is isomorphic to a `Nat` count).
                # Same principle as the `@T`-at-zero-size family (#900/#939/#943).
                if (name == "Array" and len(args) == 1
                        and erases_to_unit(args[0])):
                    self._error(
                        te,
                        f"'Array' of a zero-size element type "
                        f"'{pretty_type(args[0])}' is not supported.",
                        rationale="A zero-size type (`Unit`, or a `Future` "
                        "wrapping one) occupies 0 bytes and has no runtime "
                        "value, so an array element of that type has no WASM "
                        "representation to store or load — the array would "
                        "compile to invalid WASM.",
                        fix="Use `Nat` for a count of zero-size items, or give "
                        "the element type a runtime value (e.g. `Array<Int>`, "
                        "or a boxed `Array<Option<Unit>>`).",
                        spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                        error_code="E135",
                    )
                # #1075: the Map/Set siblings of the Array gate above.  Map
                # keys/values and Set elements are raw host-serialized values
                # at a tag-determined width — exactly the Array-element
                # representation case, not the boxed-ADT-field case
                # (`Box<Unit>` / `Option<Unit>` fields live inside a heap
                # layout with a real representation and stay legal).  Without
                # this gate, `Map<String, Unit>` / `Set<Unit>` checked clean
                # and compiled exit-0 to INVALID WASM ("expected i32 but
                # nothing on stack" — the zero-size value pushes nothing where
                # the host import expects an i32 operand).
                if name == "Map" and len(args) == 2:
                    for role, arg in (("key", args[0]), ("value", args[1])):
                        if erases_to_unit(arg):
                            fix = (
                                "Use `Set<K>` if only key membership "
                                "matters, or give the value type a runtime "
                                "value (e.g. `Map<String, Int>`, or a boxed "
                                "`Map<String, Option<Unit>>`)."
                            ) if role == "value" else (
                                "Give the key type a runtime value "
                                "(e.g. `Map<String, ...>`)."
                            )
                            self._error(
                                te,
                                f"'Map' with a zero-size {role} type "
                                f"'{pretty_type(arg)}' is not supported.",
                                rationale="A zero-size type (`Unit`, or a "
                                "`Future` wrapping one) occupies 0 bytes and "
                                f"has no runtime value, so a Map {role} of "
                                "that type has no WASM representation to "
                                "store or load — the map operations would "
                                "compile to invalid WASM.",
                                fix=fix,
                                spec_ref='Chapter 2, Section 2.2 '
                                '"Primitive Types"',
                                error_code="E135",
                            )
                if (name == "Set" and len(args) == 1
                        and erases_to_unit(args[0])):
                    self._error(
                        te,
                        f"'Set' of a zero-size element type "
                        f"'{pretty_type(args[0])}' is not supported.",
                        rationale="A zero-size type (`Unit`, or a `Future` "
                        "wrapping one) occupies 0 bytes and has no runtime "
                        "value, so a Set element of that type has no WASM "
                        "representation to store or load — the set "
                        "operations would compile to invalid WASM.",
                        fix="Use `Bool` for a present/absent flag, or give "
                        "the element type a runtime value (e.g. `Set<Int>`).",
                        spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                        error_code="E135",
                    )
                # #1680: an Array key, value or element, the pair-represented
                # sibling of the zero-size case: no Map or Set operation is
                # generated over a (ptr, len) pair, so code generation
                # dropped every function that used one.
                roles = (("key", "value") if name == "Map"
                         else ("element",) if name == "Set" else ())
                if len(args) == len(roles):
                    for role, arg, arg_te in zip(roles, args, te.type_args):
                        if collection_component_refusal(arg) == "an Array":
                            self._refuse_array_component(te, arg_te, name,
                                                         role, arg)
                return AdtType(name, args)
            return AdtType(name, ())

        # Removed alias? — produce a helpful "did you mean" error.
        canonical = REMOVED_ALIASES.get(name)
        if canonical is not None:
            if name not in self._reported_alias_errors:
                self._reported_alias_errors.add(name)
                # E136: a removed alias names no type, as any other unknown
                # name does; the message names the type it became.
                self._error(
                    te,
                    f"'{name}' is not a type. Did you mean '{canonical}'?",
                    rationale=(f"'{name}' was removed; "
                               f"use '{canonical}' instead."),
                    fix=f"Replace '{name}' with '{canonical}'.",
                    spec_ref='Chapter 2, Section 2.2 "Primitive Types"',
                    error_code="E136",
                )
            return UnknownType()

        # Reserved prelude namespace? — the reference half of E154 (#1221).
        # Reaching here means nothing the checker knows carries this name, so
        # it would become an opaque head.  Codegen knows better: the prelude
        # injects its closure-parameter aliases under exactly these names, at
        # codegen and at the verifier's mono discovery but never at check, so
        # a `VeraOptionMapFn<Int, Bool>` parameter is one stack here and a
        # resolved function type there — codegen merges parameters this
        # binding table keeps apart and the export reads the wrong one.  The
        # declaration gate alone cannot close that: it stops a user DEFINING
        # a reserved name, not MENTIONING one the prelude defines.  Anchored
        # on the same regex the declaration gate uses, so the two halves of
        # the reservation cannot drift apart.
        if _RESERVED_TYPE_PREFIX_RE.match(name):
            if name not in self._reported_reserved_type_refs:
                self._reported_reserved_type_refs.add(name)
                self._error(
                    te,
                    f"Type '{name}' is reserved for the prelude.",
                    rationale=(
                        "Names beginning with 'Vera' followed by an "
                        "uppercase letter or digit are the prelude's "
                        "internal namespace — the declarations its "
                        "combinators resolve through, injected at code "
                        "generation and never visible to the type checker. "
                        "A user program that mentions one names a type this "
                        "checker cannot see and code generation can: the two "
                        "then partition a function's parameters differently, "
                        "and the compiled export reads a parameter the "
                        "binding table assigns to a different slot."
                    ),
                    fix=(
                        "Write out the type this name stands for — a "
                        "function type is spelled `fn(A -> B) "
                        "effects(pure)` — or declare your own alias for it "
                        "under a name outside the reserved namespace: any "
                        "name that does not start with 'Vera' followed by "
                        "an uppercase letter or digit. Stripping the prefix "
                        "is not a fix by itself; the reserved name is not a "
                        "declaration this program can reach under any "
                        "spelling."
                    ),
                    spec_ref='Chapter 8, Section 8.4.1 "Visibility Rules"',
                    error_code="E154",
                )
            return UnknownType()

        # Nothing in scope declares the name (#1489).  One arrival here is
        # legitimate: a FORWARD reference met during registration — a
        # signature naming a `data` or `type` this namespace declares further
        # down, which `_register_all` has not reached yet.  Its placeholder
        # is the type the declaration registers under, so nothing changes
        # once registration reaches it.  Every other name denotes no type,
        # and code generation — which has no representation for it — used to
        # drop each function that needed one, on a check-green program.
        #
        # What reached here as "a type from an unresolved import" no longer
        # can: every namespace registers its imports' data types before its
        # own signatures, the per-module registration included
        # (`ModulesMixin._module_registrations`).  An import whose module did
        # not resolve is already an E011/E012/E013, and a name it lists is
        # reported here with an instruction naming that import.
        #
        # The type after the report is the opaque placeholder this branch
        # always returned — the E135 posture above: the program is already
        # refused, and `vera.naming._resolve_named` renders the placeholder
        # for the same expression, so the checker and the renderer stay
        # byte-identical (`tests/test_slot_naming_differential.py`).
        # A forward `data` name is typed by the identity its declaration
        # registers under (#1694), its own constructors' fields included.
        args = (tuple(self._resolve_type(a) for a in te.type_args)
                if te.type_args else ())
        if name in self._forward_type_names:
            return AdtType(
                self._type_identity(name)
                if name in self._forward_data_names else name, args)
        # #1563: a name nothing declares is a placeholder every judgement
        # admits, so its E136 is the one error a value judged against it
        # owes; held to it as a type, a `let`, a return and an argument
        # each drew a second error at code that is not wrong.
        self._report_unknown_type(te)
        return UnresolvedAdtType(name, args)

    def _report_unknown_type(self, te: ast.NamedType) -> None:
        """E136: a type name that resolves to no declaration in scope."""
        name = te.name
        why, fix = self._unknown_type_advice(name)
        self._error(
            te,
            f"Unknown type '{name}': nothing in scope declares it.",
            rationale=(
                "A type name must resolve where it is written: to a type "
                "parameter in scope, a primitive, a built-in or prelude "
                "type, a `data` or `type` declaration of this module, or a "
                "public data type this module imports.  A name that "
                "resolves to none of them names no type, and code "
                "generation has no representation for it." + why
            ),
            fix=fix,
            spec_ref='Chapter 2, Section 2.10 "Type Names"',
            error_code="E136",
        )

    def _unknown_type_advice(self, name: str) -> tuple[str, str]:
        """(rationale suffix, fix) for an unknown type name (E136).

        The instruction depends on WHY the name is unknown here, and six
        causes have a better answer than "declare it or import it": the
        ``Fn`` a function-typed slot is referenced by, a clash between two
        imports, an import that did not resolve, a module that declares the
        type (privately, or without this file importing it), a module that
        declares it as an ALIAS, which no import can reach (§8.4.1), and an
        import list naming a type its module does not declare.
        """
        if name == "Fn":
            # The one spelling a program has seen without writing it: a
            # function-typed binding's slot is REFERENCED as `@Fn.0`
            # (spec §3.7), which invites writing `@Fn` where a type goes.
            return (
                "  'Fn' is how a function-typed binding's slot is "
                "referenced (`@Fn.0`); it is not a type.",
                "Write the function type itself — e.g. "
                "'@fn(Int -> Int) effects(pure)' — or a type alias for it.",
            )
        if name in self._ambiguous_import_type_names:
            return (
                "  Here two imports both supply it, so it names no one "
                "declaration (E156, at the import that completes the clash).",
                f"Resolve the E156 clash: import at most one supplier of "
                f"'{name}', or declare '{name}' in this file.",
            )
        for path, names in self._unresolved_imports.items():
            if names is None or name in names:
                label = ".".join(path)
                return (
                    f"  It is imported from module '{label}', which did not "
                    f"resolve.",
                    f"Fix the import of '{label}' first (see the diagnostic "
                    f"at that import); '{name}' is in scope once the module "
                    f"resolves and declares it public.",
                )
        for mod in self._resolved_modules:
            for tld in mod.program.declarations:
                decl = tld.decl
                if not (isinstance(decl, ast.DataDecl) and decl.name == name):
                    continue
                label = ".".join(mod.path)
                if (tld.visibility or "private") != "public":
                    return (
                        f"  Module '{label}' declares a data type '{name}', "
                        f"but privately, so only that module can name it.",
                        f"Make '{name}' public in module '{label}' and import "
                        f"it with 'import {label}({name});', or declare a "
                        f"type of your own.",
                    )
                return (
                    f"  Module '{label}' declares it, but this file does not "
                    f"import it: a value of the type can reach a file "
                    f"through a function it imports, and naming the type "
                    f"takes an import of its own.",
                    f"Import it where it is declared: "
                    f"'import {label}({name});' (or add '{name}' to an "
                    f"existing import of '{label}').",
                )
        for mod in self._resolved_modules:
            for tld in mod.program.declarations:
                decl = tld.decl
                if not (isinstance(decl, ast.TypeAliasDecl)
                        and decl.name == name):
                    continue
                label = ".".join(mod.path)
                text = format_decl_canonical(tld)
                return (
                    f"  Module '{label}' declares a type alias '{name}', and "
                    f"an alias is module-local (Chapter 8, Section 8.4.1): "
                    f"no other file can import it.",
                    f"Declare your own copy of the alias in this file — "
                    f"'{text}' — or write the type it stands for.",
                )
        for path, names in self._import_names.items():
            if names is not None and name in names:
                label = ".".join(path)
                return (
                    f"  'import {label}(...)' lists it, but module '{label}' "
                    f"declares no data type of that name.",
                    f"Correct '{name}' in the import of '{label}' and here "
                    f"to a data type that module declares public, or "
                    f"declare '{name}' in this file.",
                )
        return (
            "",
            f"Declare it in this file ('data {name} {{ ... }}' or "
            f"'type {name} = ...;'), import it from the module that declares "
            f"it with 'import <module>({name});' (replace <module> with that "
            f"module's path), or correct the spelling.",
        )

    def _resolve_effect_row(self, er: ast.EffectRow) -> EffectRowType:
        """Convert an AST EffectRow into a semantic EffectRowType."""
        return self._resolve_effect_row_ordered(er)[0]

    def _resolve_effect_row_ordered(
        self, er: ast.EffectRow, *, declaration: bool = False,
    ) -> tuple[EffectRowType, tuple[EffectInstance, ...]]:
        """Resolve an AST EffectRow to its row type AND its SOURCE order.

        One derivation, two views (#1215).  The row type carries a
        ``frozenset`` — the shape subeffect containment wants — which loses
        the declaration order a bare op name needs to resolve deterministically
        when two effects in the row declare it.  The second element is that
        order: the ``ast.EffectSet``'s own sequence, minus the row variable,
        with each instance resolved exactly once here so the two views can
        never describe different effects.

        *declaration* marks a function declaration's own row, the one row
        `vera.lowering` rule 6 refuses a row variable in.
        """
        if isinstance(er, ast.PureEffect):
            return PureEffectRow(), ()
        if isinstance(er, ast.EffectSet):
            instances = []
            row_var = None
            variables: list[ast.EffectRef] = []
            for ref in er.effects:
                if isinstance(ref, ast.EffectRef):
                    # Check if it's a type variable (effect polymorphism)
                    if ref.name in self.env.type_params:
                        row_var = ref.name
                        variables.append(ref)
                        continue
                    args = tuple(
                        self._resolve_type(a) for a in ref.type_args
                    ) if ref.type_args else ()
                    # #1489: the row's twin of E136.  A declaration further
                    # down this namespace is a forward reference, not an
                    # unknown name.  The instance is built exactly as before,
                    # for the renderer's sake (see `_resolve_named_type`).
                    if (self.env.lookup_effect(ref.name) is None
                            and ref.name not in self._forward_effect_names):
                        self._report_unknown_row_effect(ref)
                    else:
                        # `vera.lowering` rule 6 (#1681), at each entry of
                        # every row: a declaration's, a closure's, a type's.
                        self._check_row_entry_lowerable(ref)
                    instances.append(EffectInstance(ref.name, args))
                elif isinstance(ref, ast.QualifiedEffectRef):
                    args = tuple(
                        self._resolve_type(a) for a in ref.type_args
                    ) if ref.type_args else ()
                    # No effect has a qualified name: a declaration takes a
                    # single identifier and is module-local (§8.4.1), so this
                    # reference names nothing — and code generation dropped
                    # a function whose row carried one without a word.
                    self._report_unknown_row_effect(ref)
                    instances.append(
                        EffectInstance(f"{ref.module}.{ref.name}", args))
            # Rule 6's row-variable leg, once the row's other entries are
            # resolved, which the fix names.
            for ref in variables:
                self._check_row_entry_lowerable(
                    ref, row_variable=True, declaration=declaration,
                    rest=tuple(instances))
            return (ConcreteEffectRow(frozenset(instances), row_var),
                    tuple(instances))
        return PureEffectRow(), ()

    def _report_unknown_row_effect(
        self, ref: ast.EffectRef | ast.QualifiedEffectRef,
    ) -> None:
        """E338: an effect row names an effect nothing in scope declares."""
        rationale = (
            "An effect row lists the effects a function may perform, and "
            "each name must resolve where it is written: to a built-in "
            "effect, an effect this module declares, or an effect variable "
            "of the enclosing 'forall'.  An effect declaration is "
            "module-local and not importable (Chapter 8, Section 8.4.1), and "
            "a name that denotes no effect gives code generation nothing to "
            "lower."
        )
        if isinstance(ref, ast.QualifiedEffectRef):
            self._error(
                ref,
                f"Effect reference '{ref.module}.{ref.name}' is qualified, "
                f"and no effect has a qualified name.",
                rationale=rationale + (
                    "  An effect declaration takes a single unqualified "
                    "name, so a qualified reference names nothing."
                ),
                fix=(
                    f"Name the effect unqualified — 'effects(<{ref.name}>)' "
                    f"— and declare 'effect {ref.name} {{ ... }}' in this "
                    f"module if it is not a built-in effect."
                ),
                spec_ref='Chapter 7, Section 7.3.1 "Syntax"',
                error_code="E338",
            )
            return
        name = ref.name
        owners = sorted(
            ".".join(mod.path) for mod in self._resolved_modules
            if any(isinstance(tld.decl, ast.EffectDecl)
                   and tld.decl.name == name
                   for tld in mod.program.declarations)
        )
        if owners:
            fix = (
                f"Declare 'effect {name} {{ ... }}' in this module: module "
                f"'{owners[0]}' declares an effect of that name, but an "
                f"effect is module-local, so each module whose effect rows "
                f"name it declares its own copy."
            )
        else:
            builtin = ", ".join(sorted(builtin_effect_names()))
            fix = (
                f"Declare 'effect {name} {{ op ...; }}' in this module, add "
                f"'{name}' to the enclosing 'forall' as an effect variable, "
                f"or correct the spelling (the built-in effects are "
                f"{builtin})."
            )
        self._error(
            ref,
            f"Unknown effect '{name}' in an effect row: nothing in scope "
            f"declares it.",
            rationale=rationale,
            fix=fix,
            spec_ref='Chapter 7, Section 7.3.1 "Syntax"',
            error_code="E338",
        )

    def _check_row_entry_lowerable(
        self, ref: ast.EffectRef, *, row_variable: bool = False,
        declaration: bool = False, rest: tuple[EffectInstance, ...] = (),
    ) -> None:
        """E340 (`vera.lowering` rule 6, #1681): a row entry code generation
        does not lower, refused where the row names it — a user-declared
        effect, ``State`` / ``Exn`` without its type argument, or a row
        variable in a function's own row.

        Every row for the first two: a function's, a closure literal's, and
        a function type's.  Code generation dropped a function whose own row
        held one; a closure or a function type naming one
        compiled, and could be applied only under a row naming it, which is
        refused.  A row variable only in a *declaration*'s own row, which
        code generation dropped with every clone: in a function
        type's row it compiles.  *rest* is the row's other entries."""
        refusal = effect_row_entry_refusal(
            ref.name, len(ref.type_args or ()),
            row_variable=row_variable, declaration=declaration)
        if refusal is None:
            return
        if refusal == ROW_VARIABLE:
            # The row as the program writes it (#1778): a member's type
            # argument keeps its refinement's predicate.
            named = written_effect(
                ConcreteEffectRow(frozenset(rest)) if rest
                else PureEffectRow(), self.env.type_params) or (
                    "the row of the effects it performs")
            self._error(
                ref,
                f"Code generation cannot lower a function whose own effect "
                f"row names the row variable '{ref.name}'.",
                rationale=(
                    "Code generation compiles a generic function once for "
                    "each instantiation of its type parameters, and an "
                    "instantiation substitutes the types and leaves the "
                    "effect row as written, so a row variable in a "
                    "function's own row leaves no effect to compile: no "
                    "function whose own row names one is lowered.  A row "
                    "variable in a function type's row, a parameter's or a "
                    "closure literal's, compiles, since that row is erased "
                    "with the function value."
                ),
                fix=(
                    f"Replace '{ref.name}' in the function's own row with "
                    f"the effects the function performs: {named} when it "
                    f"performs no others.  A function polymorphic over the "
                    f"effects of a function it takes keeps '{ref.name}' in "
                    f"that parameter's function type, as fn(A -> B) "
                    f"effects(<{ref.name}>), and out of its own row."
                ),
                spec_ref='Chapter 7, Section 7.6.1 "Effect Row Variables"',
                error_code="E340",
            )
            return
        if refusal == ROW_TYPE_ARGUMENT:
            cell = "cell" if ref.name == "State" else "payload"
            written = "State<Int>" if ref.name == "State" else "Exn<String>"
            self._error(
                ref,
                f"Code generation cannot lower the effect row entry "
                f"'{ref.name}' without a type argument: {ref.name}<T> names "
                f"the type of its {cell}.",
                rationale=(
                    "State<T> is lowered as a host cell holding a T, and "
                    "Exn<E> as a WebAssembly exception tag carrying an E.  "
                    "The type argument is the cell's type or the payload's, "
                    "so an entry without one gives code generation nothing "
                    "to lower."
                ),
                fix=(
                    f"Write the type argument: {written} in place of "
                    f"{ref.name} in the row, with the type the function's "
                    f"operations {'read and write' if cell == 'cell' else 'throw'}."
                ),
                spec_ref='Chapter 7, Section 7.3 "Effect Rows"',
                error_code="E340",
            )
            return
        info = self.env.lookup_effect(ref.name)
        op = (next(iter(info.operations.values()), None)
              if info is not None else None)
        decl = self._forward_effect_decls.get(ref.name)
        first: tuple[str, str] | None = None
        if decl is not None and decl.operations:
            # An effect the program declares, above the row or below it
            # (`_forward_effect_decls` holds each one): the declaration's own
            # text, a type as the program writes it, so the signature pastes
            # as written whichever side of the row it is declared on.
            op_decl = decl.operations[0]
            first = (op_decl.name,
                     ", ".join(ast.format_type(t)
                               for t in op_decl.param_types)
                     + " -> "
                     + ast.format_type(op_decl.return_type))
        elif op is not None:
            # An effect the program does not declare (an imported one): its
            # registered signature, the resolved types' message form.
            first = (op.name,
                     ", ".join(pretty_type(p) for p in op.param_types)
                     + " -> " + pretty_type(op.return_type))
        if first is not None:
            name, sig = first
            replace = (
                f", and call a function under its own name in place of each "
                f"of its operations: private fn {name}_of(...) with the "
                f"operation's signature ({sig}), called in place of "
                f"{ref.name}.{name}(...)"
            )
        else:
            replace = ""
        self._error(
            ref,
            f"Code generation cannot lower an effect row naming "
            f"'{ref.name}': it is a user-declared effect, and nothing "
            f"implements its operations.",
            rationale=(
                "Code generation lowers a row's effects through the host, for "
                "the built-in effects, and through State<T> and Exn<E> "
                "handlers.  A user-declared effect is neither: its operations "
                "have no implementation, and a handler for it is refused "
                "(E340), so no function that performs it can run, and no "
                "value whose row names it can be applied by one that can.  "
                "The effect declaration itself checks."
            ),
            fix=(
                f"Drop '{ref.name}' from the row (a row with nothing left is "
                f"effects(pure)){replace}."
            ),
            spec_ref='Chapter 7, Section 7.2 "Effect Declarations"',
            error_code="E340",
        )

    def _resolve_effect_ref(self, ref: ast.EffectRefNode) -> EffectInstance | None:
        """Resolve a single effect reference."""
        if isinstance(ref, ast.EffectRef):
            args = tuple(
                self._resolve_type(a) for a in ref.type_args
            ) if ref.type_args else ()
            return EffectInstance(ref.name, args)
        if isinstance(ref, ast.QualifiedEffectRef):
            args = tuple(
                self._resolve_type(a) for a in ref.type_args
            ) if ref.type_args else ()
            return EffectInstance(f"{ref.module}.{ref.name}", args)
        return None

    # -----------------------------------------------------------------
    # Canonical type name for slot references
    # -----------------------------------------------------------------

    def _naming_env(self) -> naming.AliasEnv:
        """The naming environment for the checker's CURRENT state.

        Rebuilt per call rather than cached: ``env.type_aliases`` grows
        through registration and ``env.type_params`` changes on entering and
        leaving every ``forall`` scope, so a cached env would render a
        ``forall<T>`` parameter against the wrong shadowing set.  The build is
        a copy of the module's alias table (user aliases only — no built-in
        seeds the table), which is small enough that the full suite shows no
        measurable cost.
        """
        return naming.alias_env_from_environment(self.env)

    def _check_slot_name_args(self, te: ast.TypeExpr) -> None:
        """Resolve a slot name's type ARGUMENTS for their diagnostics.

        The naming composition that used to live in the checker got E133 /
        E134 / E135 / removed-alias reporting for free, because it rendered
        each argument by RESOLVING it — and at a slot REFERENCE
        (``@Option<Box>.0`` for a parameterised ``Box``) that incidental
        report is the only one there is.  :mod:`vera.naming` is total and
        silent by design, so delegating the rendering to it would drop those
        diagnostics; this walk keeps them, following exactly the traversal
        the old composition took (refinement bases unwrapped, a function type
        naming nothing).  It is a reporting pass only — the name itself comes
        from the module.
        """
        while isinstance(te, ast.RefinementType):
            te = te.base_type
        if isinstance(te, ast.NamedType) and te.type_args:
            for arg in te.type_args:
                self._resolve_type(arg)

    def _slot_type_name(self, type_name: str,
                        type_args: tuple[ast.TypeExpr, ...] | None) -> str:
        """Form the canonical type name for slot reference matching.

        Delegates to :func:`vera.naming.slot_name` (#1208): the head is
        syntactic and the arguments resolve, which is what the binding side
        does too, so a reference and its binding cannot be keyed differently.
        """
        te = ast.NamedType(name=type_name, type_args=type_args)
        self._check_slot_name_args(te)
        return naming.slot_name(te, self._naming_env())

    def _slot_ref_key(self, ref: ast.SlotRef) -> str:
        """Binding-table key for a ``SlotRef``, keyed as ``bind()`` keys it.

        The #309 / #1160 provenance resolvers in :mod:`vera.checker.sql` need
        to look bindings up, and must do it with the CHECKER's renderer, not
        the syntactic one in :mod:`vera.slots`.  Binding keys resolve their
        type arguments (``_type_expr_to_slot_name`` →
        :func:`vera.naming.slot_name`: a syntactic head over resolved
        arguments, since #1208 routed both sides through the one renderer),
        so a syntactic render of ``@Array<Option<Txt>>``
        where ``type Txt = String`` yields ``Array<Option<Txt>>`` and matches
        the ``Array<Option<String>>`` key not at all.  A miss reads as "not
        statically known", so the check would silently do nothing — the exact
        failure #1160 fixed one level up.
        """
        return self._slot_type_name(ref.type_name, ref.type_args)

    # -----------------------------------------------------------------
    # Type inference helpers
    # -----------------------------------------------------------------

    def _literal_soft_type(self, expr: ast.Expr, ty: Type | None,
                           ) -> Type | None:
        """*ty*, the type synthesized for *expr*, with every position a
        LITERAL decided replaced by a literal hole
        (:func:`~vera.types.literal_hole`; #1541, #1565), the one of the
        literals' values (:func:`literal_value`; #1605).

        A position is a literal's when its `Int` or `Nat` came from integer
        literals alone: a literal-only expression (`0`, `0 - 3`), an `if`,
        `match` or block whose every result is one, an array literal's
        element whose every element is one, a tuple or constructor field,
        an index into such an array, and a generic call's result where its
        own literals decided the instantiation.  Anything a declaration
        typed — a slot, a closure's parameters, a non-generic call — is
        left as synthesized.
        """
        if ty is None or isinstance(ty, UnknownType):
            return ty
        if (isinstance(ty, PrimitiveType) and ty.name in ("Int", "Nat")
                and is_literal_only(expr)):
            return literal_hole(literal_value(expr),
                                alone=isinstance(expr, ast.IntLit))
        if isinstance(expr, ast.Block):
            return self._literal_soft_type(expr.expr, ty)
        if isinstance(expr, ast.IfExpr):
            return _meet_literal_holes(
                (self._literal_soft_type(expr.then_branch, ty),
                 self._literal_soft_type(expr.else_branch, ty)), ty)
        if isinstance(expr, ast.MatchExpr) and expr.arms:
            return _meet_literal_holes(
                tuple(self._literal_soft_type(arm.body, ty)
                      for arm in expr.arms), ty)
        if (isinstance(expr, ast.ArrayLit) and expr.elements
                and isinstance(ty, AdtType) and ty.name == "Array"
                and len(ty.type_args) == 1):
            elem = ty.type_args[0]
            return AdtType("Array", (_meet_literal_holes(
                tuple(self._literal_soft_type(e, elem)
                      for e in expr.elements), elem),))
        if isinstance(expr, ast.IndexExpr):
            coll = self._literal_soft_type(
                expr.collection, AdtType("Array", (ty,)))
            if (isinstance(coll, AdtType) and coll.name == "Array"
                    and coll.type_args):
                return coll.type_args[0]
            return ty
        if (isinstance(expr, ast.ConstructorCall) and expr.name == "Tuple"
                and isinstance(ty, AdtType) and ty.name == "Tuple"
                and len(ty.type_args) == len(expr.args)):
            return AdtType("Tuple", tuple(
                self._literal_soft_type(a, t) or t
                for a, t in zip(expr.args, ty.type_args)))
        if isinstance(expr, (ast.ConstructorCall, ast.FnCall,
                             ast.ModuleCall)):
            recorded = self._literal_soft_results.get(ast.span_key(expr))
            if recorded is not None:
                return _overlay_literal_holes(recorded, ty)
        return ty

    def _record_literal_soft_result(self, node: ast.Node, soft: Type,
                                    ) -> None:
        """Record which parts of *node*'s result its literals decided
        (read back by :meth:`_literal_soft_type`); a result they decided
        no part of clears any earlier record, since a call is synthesized
        again whenever its context changes."""
        key = ast.span_key(node)
        if key is None:
            return
        if contains_literal_hole(soft):
            self._literal_soft_results[key] = soft
        else:
            self._literal_soft_results.pop(key, None)

    def _infer_type_args_in_context(
        self,
        forall_vars: tuple[str, ...],
        param_types: tuple[Type, ...],
        arg_types: list[Type | None],
        args: tuple[ast.Expr, ...],
        *,
        result_type: Type | None = None,
        expected: Type | None = None,
        conflicts: set[str] | None = None,
        refused: frozenset[int] = frozenset(),
    ) -> tuple[dict[str, Type], dict[str, Type]]:
        """Infer a call's type arguments, a literal taking its type from
        its context (spec §4.2; #1541, #1565).

        Three sources, in order of authority:

        1. every argument, each literal position a hole
           (:meth:`_literal_soft_type`) that any declared sibling fills —
           the closure `fn(@Int, @Int -> @Int)` fixes `array_fold`'s `U`
           before the accumulator literal `0` can;
        2. the type the call's result is expected at, which fills a hole
           still open with a type that holds the hole's literals
           (`let @Nat = id(5)` is `id` at `Nat`; `let @Nat =
           second(-3, 5)` is `second` at `Int`, the -3 being no `Nat`,
           and the narrowing is the binding's; #1605);
        3. `Int`, the literals' own type.

        Returns ``(mapping, soft)``.  *soft* is the same mapping with the
        positions step 3 decided still holes, so a caller can record which
        parts of its result a literal decided and an enclosing call can
        treat them as literal in turn.

        What an argument's type does not fix is a hole, never a binding
        (:meth:`_as_holes`), so the instantiation the check records holds
        what the arguments fix and nothing else, and a type variable in an
        argument's type is the enclosing function's, whatever its name: a
        variable a nested call left unresolved reaches here as a hole
        already, made one where the nested call's type is formed
        (``_check_fn_call_with_info``; #1679, PR #1791 review).

        *refused* holds the positions of the arguments that were refused:
        an error was reported while each was checked, and it is typed
        `Unknown`.  A variable of such an argument's parameter that
        nothing else fixes is `Unknown`, which no consumer of the call's
        result judges, so the refusal stands alone (#1922).  The type
        alone never decides it: a typed hole is `Unknown` with a warning
        and no error behind it.
        """
        mapping: dict[str, Type] = {}
        pinned: list[tuple[int, _Pin]] = []
        given: dict[str, list[tuple[ast.Expr | None, Type]]] = {}
        for index, (param_ty, arg, arg_ty) in enumerate(
                zip(param_types, args, arg_types)):
            if arg_ty is None or isinstance(arg_ty, UnknownType):
                continue
            soft_ty = self._literal_soft_type(arg, arg_ty)
            if soft_ty is None:
                continue
            pins = _Pins()
            self._unify_for_inference(param_ty, self._as_holes(soft_ty),
                                      mapping, conflicts, pins=pins)
            pinned.extend((index, pin) for pin in pins.written_once())
            _bound_parts(param_ty, soft_ty, arg, given)
        self._settle_disagreement(given, mapping)
        from_context = self._expected_bindings(result_type, expected)
        # #1684 (rule C): a variable no argument gives a type, or one an
        # argument gives a type holding a variable a nested call left open
        # (`head_plain([])`'s `?`, `wrap(None)`'s `Option<?>`), takes it
        # from the type the result is expected at, joined onto what the
        # arguments gave, so nothing an argument fixed is overridden.
        for tv in forall_vars:
            ctx_ty = from_context.get(tv)
            if ctx_ty is None:
                continue
            bound = mapping.get(tv)
            if bound is None:
                mapping[tv] = ctx_ty
            elif (contains_fresh_typevar(bound)
                    and not contains_literal_hole(bound)):
                filled = self._join(ctx_ty, bound)
                if filled is not None and not contains_fresh_typevar(filled):
                    mapping[tv] = filled
        for index in sorted(refused):
            for tv in sorted(_variable_names(param_types[index])):
                if tv in forall_vars and tv not in mapping:
                    mapping[tv] = UnknownType()
        holed =[tv for tv, b in mapping.items() if contains_literal_hole(b)]
        if holed:
            if (expected is not None and result_type is not None
                    and not isinstance(expected, UnknownType)):
                from_expected: dict[str, Type] = {}
                self._unify_for_inference(result_type, expected, from_expected)
                for tv in holed:
                    mapping[tv] = fill_literal_holes(
                        mapping[tv], from_expected.get(tv))
            soft = dict(mapping)
            for tv in holed:
                mapping[tv] = default_literal_holes(mapping[tv])
                # #1812: rule C for a binding that also holds a literal,
                # once its holes are filled: the variable a nested call left
                # open beside it (`idg(Tuple(head_ord([]), 1))`) takes the
                # type the result is expected at, in the instance and in the
                # soft record alike, whose holes it leaves where they are.
                ctx_ty = from_context.get(tv)
                if ctx_ty is not None and contains_fresh_typevar(mapping[tv]):
                    filled = self._join(ctx_ty, mapping[tv])
                    if (filled is not None
                            and not contains_fresh_typevar(filled)):
                        # The instance's holes are defaulted above, so no
                        # literal's hole is bound here: the soft record takes
                        # the minted variables a nested call left open
                        # (`fresh_typevar_origin`), and keeps the rest.
                        sigma: dict[str, Type] = {}
                        self._unify_for_inference(mapping[tv], filled, sigma)
                        sigma = {v: t for v, t in sigma.items()
                                 if fresh_typevar_origin(TypeVar(v))
                                 is not None}
                        mapping[tv] = filled
                        soft[tv] = substitute(soft[tv], sigma)
        else:
            soft = dict(mapping)
        if pinned:
            self._apply_polarity_pins(pinned, mapping, soft, args)
        return mapping, soft

    def _settle_disagreement(
        self,
        given: dict[str, list[tuple[ast.Expr | None, Type]]],
        mapping: dict[str, Type],
    ) -> None:
        """Rule B of #1684 (spec §5.9): a variable two or more arguments
        give different types takes the type they share, `_value_join` (spec
        §4.8's join, at a function type's parameter what each of them
        accepts), whatever the result is expected at.  A narrowing into a
        stronger type the result is bound at is then the binding's, of the
        call's result, where a run-time check stands: an argument held to
        the stronger type where it is passed has none for a refinement.

        Two types no position reconciles keep the first binding, and the
        argument check refuses the other.  A variable the arguments agree
        on, or one argument fixes, is left as they give it.  Every variable
        *given* records is in *mapping*: unification binds each variable
        `_bound_parts` meets (none was missing over the corpus, the
        generator's seeds and the checker's instruments, #1862)."""
        for tv, parts in given.items():
            if len(parts) < 2:
                continue
            first = parts[0][1]
            if all(same_type_and_facts(t, first) for _, t in parts[1:]):
                continue
            structure: Type = first
            for _, t in parts[1:]:
                step = self._join_either(t, structure)
                if step is None:
                    break
                structure = step
            else:
                # The call holds each argument to the instance after this
                # (`_check_fn_call_with_info`), one report an argument, as
                # an array literal's elements are: the join reports none.
                mapping[tv] = self._value_join(structure, parts,
                                               report=False)

    def _expected_bindings(self, result_type: Type | None,
                           expected: Type | None) -> dict[str, Type]:
        """Each type variable of a call's *result_type* the type the result
        is expected at gives a type with no open part (#1684): no variable
        a call left open, no literal's hole and no unknown."""
        if expected is None or result_type is None:  # pragma: no mutate — equivalent as to `or` and `and`: with one side None the unification binds a variable to None at most, which the one caller (`_infer_type_args_in_context`) reads as no binding
            return {}
        if is_unknown_like(expected) or contains_fresh_typevar(expected):  # pragma: no mutate — equivalent: the bindings below keep none at an open or unknown type, and the call's arguments fix the rest alike (the guard decided 41 calls over the instruments, the checker's and typed program's tests and the corpus; 0 verdicts, instances or recorded types move over the conformance programs and examples without it)
            return {}
        taken: dict[str, Type] = {}
        self._unify_for_inference(result_type, expected, taken)
        # A variable the expected type gives two types at two positions
        # (`twice(None)` at `Tuple<Option<Int>, Option<String>>`) takes
        # neither: the argument check names both positions.
        met: dict[str, list[tuple[ast.Expr | None, Type]]] = {}
        _bound_parts(result_type, expected, None, met,
                     into_functions=True)
        conflicted = {tv for tv, parts in met.items()
                      if any(not same_type_and_facts(t, parts[0][1])
                             for _, t in parts[1:])}
        return {tv: ty for tv, ty in taken.items()
                if tv not in conflicted
                and not contains_fresh_typevar(ty)
                and not contains_literal_hole(ty)
                and not contains_unknown(ty)}

    def _apply_polarity_pins(
        self,
        pinned: list[tuple[int, _Pin]],
        mapping: dict[str, Type],
        soft: dict[str, Type],
        args: tuple[ast.Expr, ...],
    ) -> None:
        """Fix each variable a function-typed argument pinned (spec §4.2),
        after the arguments and the expected type: a positive `Int` makes
        it `Int`, a negative `Nat` makes it `Nat`, and both are no instance,
        refused at the argument (E202).  A variable the other arguments fix
        at a type that is neither `Int` nor `Nat` is the argument check's to
        report, and a refinement of `Nat` a negative pin finds already
        holds no `Int`."""
        by_var: dict[str, list[tuple[int, _Pin]]] = {}
        for index, pin in pinned:
            by_var.setdefault(pin.var, []).append((index, pin))
        for var, var_pins in by_var.items():
            current = mapping.get(var)
            current_base = base_type(current) if current is not None else None
            if current_base is not None and current_base not in (INT, NAT):
                continue
            ups = [entry for entry in var_pins if entry[1].up]
            downs = [entry for entry in var_pins if not entry[1].up]
            if ups and downs:
                self._refuse_polarity_conflict(var, ups[0], downs[0], args)
                continue
            if ups:
                mapping[var] = soft[var] = INT
            elif current_base != NAT:
                mapping[var] = soft[var] = NAT

    def _refuse_polarity_conflict(
        self,
        var: str,
        up: tuple[int, _Pin],
        down: tuple[int, _Pin],
        args: tuple[ast.Expr, ...],
    ) -> None:
        """E202 at the argument that completes a variable's two pins."""
        (up_index, up_pin), (down_index, down_pin) = up, down
        same = up_index == down_index
        name = strip_builtin_typevar_marker(var)
        up_at = _position_text(up_pin.path, up_index, same)
        down_at = _position_text(down_pin.path, down_index, same)
        subject = ("This argument fixes" if same else
                   f"Arguments {min(up_index, down_index)} and "
                   f"{max(up_index, down_index)} fix")
        self._error(
            args[max(up_index, down_index)],
            f"{subject} the type parameter {name} at two types: `Int` at "
            f"{up_at} and `Nat` at {down_at}, and no instance of {name} "
            f"takes both.",
            rationale=(
                "A type variable inside a function-typed argument is fixed "
                "by that argument's declared type, by where it sits: an "
                "`Int` at a position whose values the generic receives (a "
                "return) makes the variable `Int`, so no `Int` result is "
                "read as a `@Nat`; a `Nat` at a position the generic fills "
                "(a parameter) makes it `Nat`, so the argument is never "
                "handed an `Int`.  One variable cannot be both."),
            fix=self._polarity_fix(args[up_index], up_pin.path, name),
            spec_ref='Chapter 4, Section 4.2 "Literals"',
            error_code="E202",
        )

    def _polarity_fix(self, arg: ast.Expr,
                      path: tuple[tuple[str, int], ...], name: str) -> str:
        """The refusal's fix: the closure's `Int` at the positive position
        declared `Nat`, so its value there is a narrowing, checked where the
        closure returns it, when the closure is written in place."""
        general = (f"Declare the argument's two positions at one type for "
                   f"{name}: its `Int` result as `Nat`, or its `Nat` "
                   f"parameter as `Int`.")
        te = self._fn_position_type_expr(arg, path)
        while isinstance(te, ast.RefinementType):
            te = te.base_type
        if not isinstance(arg, ast.AnonFn) or not isinstance(te, ast.NamedType):
            return general
        whole = span_bounds(self.source, arg.span)
        at = span_bounds(self.source, te.span)
        ret = span_bounds(self.source, arg.return_type.span)
        if whole is None or at is None or ret is None:
            return general
        close = self.source.find(")", ret[1])
        if close < 0 or not (whole[0] <= at[0] < at[1] <= close):
            return general
        header = self.source[whole[0]:close + 1]
        fixed = (header[:at[0] - whole[0]] + "Nat"
                 + header[at[1] - whole[0]:])
        return (f"Declare the argument's two positions at one type for "
                f"{name}: replace '{header}' with '{fixed}', so its result is "
                f"a narrowing checked where it is returned, or declare its "
                f"`Nat` parameter as `Int`.")

    @staticmethod
    def _fn_position_type_expr(
        arg: ast.Expr, path: tuple[tuple[str, int], ...],
    ) -> ast.TypeExpr | None:
        """The type expression a closure written in place declares at
        *path*, or None where the path leaves what it spells."""
        if not isinstance(arg, ast.AnonFn) or not path:
            return None
        node: ast.AnonFn | ast.FnType = arg
        te: ast.TypeExpr | None = None
        for step, (kind, index) in enumerate(path):
            if kind == "ret":
                te = node.return_type
            elif index < len(node.params):
                te = node.params[index]
            else:
                return None
            if isinstance(te, ast.FnType):
                node = te
            elif step < len(path) - 1:
                return None
        return te

    def _as_holes(self, ty: Type) -> Type:
        """*ty*, an argument's type, with each unknown in it (an empty array
        literal's element type) a hole: a fresh variable (``$``), which a
        later argument fills, and which, filled by nothing, is a variable no
        argument fixes, which no value of the call's arguments holds."""
        if isinstance(ty, UnknownType):
            return self._fresh_typevar("?")
        if isinstance(ty, AdtType):
            return ty.with_args(tuple(self._as_holes(a)
                                      for a in ty.type_args))
        if isinstance(ty, FunctionType):
            return FunctionType(
                tuple(self._as_holes(p) for p in ty.params),
                self._as_holes(ty.return_type), ty.effect)
        if isinstance(ty, RefinedType):
            return RefinedType(self._as_holes(ty.base), ty.predicate)
        return ty

    def _unify_for_inference(self, pattern: Type, concrete: Type,
                             mapping: dict[str, Type],
                             conflicts: set[str] | None = None,
                             *,
                             polarity: int = 0,
                             pins: _Pins | None = None,
                             ) -> None:
        """Simple unification for type argument inference.

        A refinement's values are its base's, so a refinement on either
        side unifies by its base, at every level of the type (#1684): the
        `NE<T>` of `type NE<T> = { @Array<T> | ... }` at a parameter binds
        `T` from an `Array<Int>` argument, and a `{ @fn(Int -> Int) | ... }`
        argument binds `array_map`'s `B`; the predicate is the obligation
        the binding site records.  A bare variable binds to the type it
        meets, refinement and all.

        Inside a function type (*polarity* not 0: 1 at a position whose
        values the generic receives, -1 at one it fills), a variable met at
        `Int` positively or at `Nat` negatively is recorded in *pins*, for
        :meth:`_infer_type_args_in_context` to fix by spec §4.2's polarity
        rule; the binding is made as anywhere else."""
        pattern = base_type(pattern)
        if isinstance(pattern, TypeVar):
            if pins is not None and polarity:
                _record_pin(pattern.name, concrete, polarity, pins)
                pins.met.setdefault(pattern.name, []).append(concrete)
            # Prefer concrete resolutions over fresh TypeVars (those named
            # with '$', e.g. T$1 from _fresh_typevar).
            #
            # Fresh TypeVars are unresolved placeholders produced when a
            # nullary constructor like None or Ok(x) can't fill all type
            # parameters from its own args.  Recording A→T$1 from None's
            # inferred Option<T$1> is fine as a first approximation, but must
            # be overwritten when a later argument provides a concrete answer
            # (e.g. the fn(@Int->@Int) callback in option_map(None, ...)).
            #
            # Overwrite iff the existing mapping is a fresh TypeVar AND the
            # new concrete type is not itself a fresh TypeVar (#293).
            # Forall-to-forall mappings (e.g. T→U when wrap<U> calls identity,
            # where U has no '$') are recorded and kept as-is.
            existing = mapping.get(pattern.name)
            is_fresh = isinstance(concrete, TypeVar) and '$' in concrete.name
            if existing is None:
                mapping[pattern.name] = concrete
            elif (isinstance(existing, TypeVar)
                  and '$' in existing.name
                  and not is_fresh
                  and not (is_literal_hole(existing)
                           and isinstance(concrete, TypeVar))):
                # Overwrite a tentative fresh-TypeVar mapping with a concrete
                # (or forall-var) resolution.  Not a literal's hole with a
                # type variable (#1541, PR #1583 review): a literal cannot
                # have a rigid `T` — inside its own body `T` is opaque — nor
                # a variable leaked unresolved from a nested call, so that
                # meeting is `merge_inferred_types`'s, which keeps the hole
                # in either argument order.
                mapping[pattern.name] = concrete
            elif (isinstance(existing, TypeVar)
                  and not isinstance(concrete, TypeVar)):
                # #970 (dual): the existing binding is a bare type variable that
                # leaked UNRESOLVED from a nested generic call — e.g., given a
                # user-defined `forall<T> fn nothing(@Unit -> @Option<T>)`, the
                # call `option_unwrap_or(nothing(()), 11)`, where `nothing(())`
                # returns `@Option<T>`, binds `option_unwrap_or`'s param to
                # `nothing`'s escaped `T` before the concrete `11` arrives.  A
                # later argument that pins a CONCRETE type resolves it, exactly
                # as a fresh `$` placeholder would.  (Pre-rename a name
                # coincidence between the leaked var and the built-in's internal
                # var made the skip-guard fire and hide this; the #970 registry
                # rename removed the coincidence, so the concrete-wins rule must
                # be explicit — not a weakening, the same downstream subtype
                # check runs unchanged.)  A literal's hole (#1541) meeting
                # such a variable is settled by `merge_inferred_types`, below.
                mapping[pattern.name] = concrete
            else:
                # #898: both the existing binding and the new one are (partly)
                # concrete.  Merge them position-wise so two sparse constructor
                # arguments each pinning a different type parameter combine into
                # one fully-determined type (`Res<?, Int>` ⊔ `Res<String, ?>` =
                # `Res<String, Int>`); a genuine per-position conflict is
                # recorded so the caller can report it clearly.
                merged, conflict = merge_inferred_types(existing, concrete)
                if conflict and conflicts is not None:
                    conflicts.add(pattern.name)
                mapping[pattern.name] = merged
            return

        concrete = base_type(concrete)
        if isinstance(pattern, AdtType) and isinstance(concrete, AdtType):
            if pattern.name == concrete.name:
                for p_arg, c_arg in zip(pattern.type_args, concrete.type_args):
                    self._unify_for_inference(
                        p_arg, c_arg, mapping, conflicts,
                        polarity=polarity, pins=pins)

        if isinstance(pattern, FunctionType) and isinstance(concrete, FunctionType):
            inner = polarity or 1
            for i, (p_param, c_param) in enumerate(
                    zip(pattern.params, concrete.params)):
                if pins is not None:
                    pins.path.append(("param", i))
                self._unify_for_inference(
                    p_param, c_param, mapping, conflicts,
                    polarity=-inner, pins=pins)
                if pins is not None:
                    pins.path.pop()
            if pins is not None:
                pins.path.append(("ret", 0))
            self._unify_for_inference(
                pattern.return_type, concrete.return_type,
                mapping, conflicts, polarity=inner, pins=pins)
            if pins is not None:
                pins.path.pop()


def _variable_names(ty: Type) -> set[str]:
    """The names of the type variables *ty* holds, at any depth."""
    ty = base_type(ty)
    if isinstance(ty, TypeVar):
        return {ty.name}
    if isinstance(ty, AdtType):
        return {v for a in ty.type_args for v in _variable_names(a)}
    if isinstance(ty, FunctionType):
        return {v for part in (*ty.params, ty.return_type)
                for v in _variable_names(part)}
    return set()


def _meet_literal_holes(parts: tuple[Type | None, ...], ty: Type) -> Type:
    """The positions of *ty* that are a literal's in EVERY one of *parts*
    (the branches of an `if` or `match`, an array literal's elements) are
    holes, the one whose types hold every part's values (#1605); every
    other position is *ty*'s own."""
    known = [p for p in parts if p is not None]
    if len(known) != len(parts):
        return ty
    holes = [p for p in known if is_literal_hole(p)]
    if holes and len(holes) == len(known):
        hole = holes[0]
        for other in holes[1:]:
            hole = meet_literal_holes(hole, other)
        return hole
    adts = [p for p in known if isinstance(p, AdtType)  # pragma: no mutate — equivalent: the meet is asked of a join's parts, and a part that is a data type has the join's name and arity wherever the join is accepted; a join of two names or arities is refused (E301, E302, E162) with the same codes whether or not the filter reads them (probed)
            and isinstance(ty, AdtType) and p.name == ty.name
            and len(p.type_args) == len(ty.type_args)]
    if (isinstance(ty, AdtType)  # pragma: no mutate — equivalent: `parts` is never empty (an `if`'s two branches, a `match`'s arms, a literal's elements, `[]` returning before), so for a `ty` that is no data type `adts` is empty and shorter than `known`
            and len(adts) == len(known)):
        return ty.with_args(tuple(
            _meet_literal_holes(tuple(p.type_args[i] for p in adts), arg)
            for i, arg in enumerate(ty.type_args)))
    return ty


def _overlay_literal_holes(soft: Type, ty: Type) -> Type:
    """*ty* with a hole wherever *soft* has one at an `Int` or `Nat`
    position of *ty*."""
    if is_literal_hole(soft):
        if isinstance(ty, PrimitiveType) and ty.name in ("Int", "Nat"):
            return soft
        return ty
    if (isinstance(soft, AdtType) and isinstance(ty, AdtType)  # pragma: no mutate — equivalent: a call's recorded soft result is its synthesized type with holes, so where it is a data type `ty` is that data type, and the name and arity tests below decide the rest
            and soft.name == ty.name
            and len(soft.type_args) == len(ty.type_args)):
        return ty.with_args(tuple(
            _overlay_literal_holes(a, b)
            for a, b in zip(soft.type_args, ty.type_args)))
    return ty
