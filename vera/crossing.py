"""Carry Z3 terms from one context into another, and a model back (#2098).

`z3.ExprRef.translate` copies more than the term it is given.  It copies the
source context's data type definitions too, every one the process ever
declared, and a search in the target then takes a path that depends on them.
SMT-LIB text copies the term alone, but not every term: it reads a free
constant as a bound variable of the same name, and it refuses two data types
that share a constructor's name (`Option<Int>` and `Option<Bool>`).

A :class:`Crossing` builds each term again in the target through Z3's own
constructors.  The target receives the sorts, the declarations and the terms
the given terms reach, in the order they reach them, and nothing else.  Every
declaration made is compared with the one it stands for, and two of the
source's never become one of the target's.  A term with a part that cannot be
built, or that comes back different, raises :class:`CannotCarry`: no term is
ever dropped, shortened or approximated.

One thing about a term is the process's and not its own: the number in a name
Z3 made (`z3.FreshConst`'s `guarded!21064`), which counts every such name the
process asked for, and which the search reads.  There, those names are
numbered in the order the terms reach them.  Different names stay different.

A model found in the target is read through the same crossing
(:class:`CarriedModel`).  Z3's own translation of a model would not do: Z3
numbers the opaque sorts of a context in the order they are declared, the
number is part of the sort, and so the source's `Array_Int` is not the sort
that comes back.
"""

from __future__ import annotations

import ctypes
import re
from collections.abc import Callable, Iterable
from typing import cast

import z3

#: What names an exemplar's operands (`_Carrier._declare_operators`).
_OPERAND = "operand!"

_FP_VALUES = frozenset({
    z3.Z3_OP_FPA_NUM, z3.Z3_OP_FPA_NAN,
    z3.Z3_OP_FPA_PLUS_INF, z3.Z3_OP_FPA_MINUS_INF,
    z3.Z3_OP_FPA_PLUS_ZERO, z3.Z3_OP_FPA_MINUS_ZERO,
})


#: A name Z3 numbered, as `z3.FreshConst` makes one.
_NUMBERED = re.compile(r"(.*)!\d+", re.DOTALL)


#: How to apply each operator that is over every sort: from a context, the
#: application's sort and its operands.
_OVER_ANY_SORT: dict[
    int, Callable[[z3.ContextObj, z3.SortRef, list[z3.Ast]], z3.Ast],
] = {
    z3.Z3_OP_TRUE: lambda ref, sort, args: z3.Z3_mk_true(ref),
    z3.Z3_OP_FALSE: lambda ref, sort, args: z3.Z3_mk_false(ref),
    z3.Z3_OP_EQ: lambda ref, sort, args: z3.Z3_mk_eq(ref, *args),
    z3.Z3_OP_DISTINCT: lambda ref, sort, args: z3.Z3_mk_distinct(
        ref, len(args), (z3.Ast * len(args))(*args)),
    z3.Z3_OP_ITE: lambda ref, sort, args: z3.Z3_mk_ite(ref, *args),
    z3.Z3_OP_SELECT: lambda ref, sort, args: z3.Z3_mk_select(ref, *args),
    z3.Z3_OP_STORE: lambda ref, sort, args: z3.Z3_mk_store(ref, *args),
    z3.Z3_OP_CONST_ARRAY: lambda ref, sort, args: z3.Z3_mk_const_array(
        ref, sort.domain().ast, *args),
}


class CannotCarry(z3.Z3Exception):  # type: ignore[misc]
    """A term holds a part that cannot be built in another context."""


class Crossing:
    """The way between a context *here* and an empty one *there*: each sort
    and declaration carried one way is known the other way."""

    def __init__(self, here: z3.Context, there: z3.Context) -> None:
        self._out, self._home = _Carrier(there), _Carrier(here)
        self._out.numbered = {}
        self._out.inverse, self._home.inverse = self._home, self._out

    def there(self, terms: Iterable[z3.ExprRef]) -> list[z3.ExprRef]:
        """*terms* of the context here, each built again there, in order."""
        return self._out.carry(list(terms))

    def back(self, terms: Iterable[z3.ExprRef]) -> list[z3.ExprRef]:
        """*terms* of the context there, each built again here, in order.  A
        binder keeps the name it has there."""
        return self._home.carry(list(terms))

    def source(self, decl: z3.FuncDeclRef) -> z3.FuncDeclRef | None:
        """The declaration here that *decl* stands for there; None for one
        the solver made for itself."""
        return self._home.decls.get(decl.get_id())


class CarriedModel:
    """A model found there, read at terms of the context here.  Each value
    is a term of the context here.  An element of an opaque sort is a
    constant named as Z3 names the element, and this model reads it back as
    that element."""

    def __init__(self, crossing: Crossing, model: z3.ModelRef) -> None:
        self._crossing = crossing
        self._model = model
        #: Each value read, with the term it is the value of.
        self._read: dict[tuple[int, bool], tuple[z3.ExprRef, z3.ExprRef]] = {}

    def evaluate(
        self, term: z3.ExprRef, model_completion: bool = False,
    ) -> z3.ExprRef:
        """*term*'s value; :class:`CannotCarry` where it cannot cross.  A
        term read once is not carried again."""
        key = term.get_id(), model_completion
        found = self._read.get(key)
        if found is None:
            [there] = self._crossing.there([term])
            [value] = self._crossing.back([self._model.evaluate(
                there, model_completion=model_completion)])
            found = self._read[key] = (term, value)
        return found[1]

    def decls(self) -> list[z3.FuncDeclRef]:
        """The declarations here the model gives a value."""
        return [decl for made in self._model.decls()
                if (decl := self._crossing.source(made)) is not None]


class _Carrier:
    """One direction: what it has built, keyed by the source's ids.  Every
    source object whose id is a key is held, so no id is given out again."""

    inverse: _Carrier
    #: What each name Z3 numbered is called in the target; None where a name
    #: is kept as it is.
    numbered: dict[str, str] | None = None

    def __init__(self, ctx: z3.Context) -> None:
        self.ctx = ctx
        self.sorts: dict[int, z3.SortRef] = {}
        self.decls: dict[int, z3.FuncDeclRef] = {}
        self.terms: dict[int, z3.ExprRef] = {}
        self.held: list[z3.AstRef] = []

    def carry(self, roots: list[z3.ExprRef]) -> list[z3.ExprRef]:
        nodes = _in_order(roots)
        self.held.extend(nodes)
        self._declare_datatypes(nodes)
        operators: dict[int, z3.FuncDeclRef] = {}
        for node in nodes:
            if z3.is_app(node) and not _is_value(node):
                decl = node.decl()
                if decl.get_id() in self.decls:
                    continue
                if _is_element(node):
                    self._record_decl(decl, z3.Const(
                        decl.name(), self._sort(node.sort())).decl())
                elif decl.kind() == z3.Z3_OP_UNINTERPRETED:
                    self._declare_function(decl)
                else:
                    operators.setdefault(decl.get_id(), decl)
        self._declare_operators(list(operators.values()))
        for node in nodes:
            if node.get_id() not in self.terms:
                self.terms[node.get_id()] = self._build(node)
        built = z3.AstVector(ctx=self.ctx)
        for root in roots:
            built.push(self.terms[root.get_id()])
        return list(built)

    # -- terms ---------------------------------------------------------

    def _build(self, node: z3.ExprRef) -> z3.ExprRef:
        ref = self.ctx.ref()
        if z3.is_quantifier(node):
            return self._quantifier(cast(z3.QuantifierRef, node))
        if z3.is_var(node):
            return z3.Var(z3.get_var_index(node), self._sort(node.sort()))
        if _is_value(node):
            return self._value(node)
        args = [self.terms[a.get_id()] for a in node.children()]
        return z3.ExprRef(z3.Z3_mk_app(
            ref, self.decls[node.decl().get_id()].ast, len(args),
            (z3.Ast * len(args))(*(a.as_ast() for a in args))), self.ctx)

    def _value(self, node: z3.ExprRef) -> z3.ExprRef:
        """A literal, from its exact value and not from its text, which
        reads back as an operation (`-1` as a negation)."""
        kind = node.decl().kind()
        sort = self._sort(node.sort())
        if kind == z3.Z3_OP_ANUM:
            # An integer's digits, or a rational's numerator and denominator.
            return z3.ExprRef(z3.Z3_mk_numeral(
                self.ctx.ref(),
                z3.Z3_get_numeral_string(node.ctx_ref(), node.as_ast()),
                sort.ast), self.ctx)
        if kind == z3.Z3_OP_BNUM:
            return z3.BitVecVal(node.as_long(), sort)
        if kind in _FP_VALUES:
            return self._float(cast(z3.FPNumRef, node),
                               cast(z3.FPSortRef, sort))
        size = z3.Z3_get_string_length(node.ctx_ref(), node.as_ast())
        chars = (ctypes.c_uint * size)()
        z3.Z3_get_string_contents(node.ctx_ref(), node.as_ast(), size, chars)
        return z3.ExprRef(
            z3.Z3_mk_u32string(self.ctx.ref(), size, chars), self.ctx)

    def _float(self, node: z3.FPNumRef, sort: z3.FPSortRef) -> z3.ExprRef:
        if node.isNaN():
            return z3.fpNaN(sort)
        if node.isInf():
            return z3.fpInfinity(sort, node.isNegative())
        if node.isZero():
            return z3.fpZero(sort, node.isNegative())
        below = sort.sbits() - 1
        bits = (int(node.isNegative()) << (sort.ebits() + below)
                | node.exponent_as_long(biased=True) << below
                | node.significand_as_long())
        return z3.simplify(z3.fpBVToFP(
            z3.BitVecVal(bits, sort.ebits() + sort.sbits(), self.ctx),
            sort, self.ctx))

    def _quantifier(self, q: z3.QuantifierRef) -> z3.ExprRef:
        ref, src = self.ctx.ref(), q.ctx_ref()
        n = q.num_vars()
        sorts = (z3.Sort * n)(*(self._sort(q.var_sort(i)).ast
                                for i in range(n)))
        names = (z3.Symbol * n)(*(
            self._symbol(src, z3.Z3_get_quantifier_bound_name(src, q.ast, i))
            for i in range(n)))
        body = self.terms[q.body().get_id()].as_ast()
        if q.is_lambda():
            return z3.QuantifierRef(
                z3.Z3_mk_lambda(ref, n, sorts, names, body), self.ctx)
        if q.num_no_patterns():
            raise CannotCarry("a quantifier with an excluded pattern")
        patterns = [
            z3.MultiPattern(*(self.terms[t.get_id()] for t in terms))
            for terms in _patterns(q)]
        return z3.QuantifierRef(z3.Z3_mk_quantifier_ex(
            ref, q.is_forall(), q.weight(),
            self._symbol(src, z3.Z3_get_quantifier_id(src, q.ast)),
            self._symbol(src, z3.Z3_get_quantifier_skolem_id(src, q.ast)),
            len(patterns), (z3.Pattern * len(patterns))(
                *(p.ast for p in patterns)),
            0, (z3.Ast * 0)(), n, sorts, names, body), self.ctx)

    def _name(self, name: str) -> str:
        """What *name*, a constant's, a function's or a binder's, is called
        in the target."""
        made = _NUMBERED.fullmatch(name)
        if self.numbered is None or made is None:
            return name
        return self.numbered.setdefault(
            name, f"{made[1]}!{len(self.numbered)}")

    def _symbol(self, src: z3.ContextObj, symbol: z3.Symbol) -> z3.Symbol:
        if z3.Z3_get_symbol_kind(src, symbol) == z3.Z3_INT_SYMBOL:
            return z3.Z3_mk_int_symbol(
                self.ctx.ref(), z3.Z3_get_symbol_int(src, symbol))
        # Z3 reads the absent name out as `<null>`, and in as the empty one.
        name = z3.Z3_get_symbol_string(src, symbol)
        return z3.Z3_mk_string_symbol(
            self.ctx.ref(), "" if name == "<null>" else self._name(name))

    # -- sorts ---------------------------------------------------------

    def _sort(self, sort: z3.SortRef) -> z3.SortRef:
        found = self.sorts.get(sort.get_id())
        if found is None:
            found = self._new_sort(sort)
            self._stands_for_sort(sort, found)
        return found

    def _stands_for_sort(self, sort: z3.SortRef, made: z3.SortRef) -> None:
        if made.sexpr() != sort.sexpr() or made.kind() != sort.kind():
            raise CannotCarry(f"the sort {sort.sexpr()}")
        # It stands for one sort of the source, and no second one.
        if made.get_id() in self.inverse.sorts:
            raise CannotCarry(f"two sorts of one name: {sort.sexpr()}")
        self.sorts[sort.get_id()] = made
        self.inverse.sorts[made.get_id()] = sort
        self.held.extend((sort, made))

    def _record_decl(
        self, decl: z3.FuncDeclRef, made: z3.FuncDeclRef,
    ) -> None:
        """*made* stands for *decl*, and for no second declaration."""
        if made.get_id() in self.inverse.decls:
            raise CannotCarry(f"two declarations of one name: {decl.sexpr()}")
        self.decls[decl.get_id()] = made
        self.inverse.decls[made.get_id()] = decl
        self.held.extend((decl, made))

    def _new_sort(self, sort: z3.SortRef) -> z3.SortRef:
        kind = sort.kind()
        if kind == z3.Z3_BOOL_SORT:
            return z3.BoolSort(self.ctx)
        if kind == z3.Z3_INT_SORT:
            return z3.IntSort(self.ctx)
        if kind == z3.Z3_REAL_SORT:
            return z3.RealSort(self.ctx)
        if kind == z3.Z3_BV_SORT:
            return z3.BitVecSort(sort.size(), self.ctx)
        if kind == z3.Z3_FLOATING_POINT_SORT:
            return z3.FPSort(sort.ebits(), sort.sbits(), self.ctx)
        if kind == z3.Z3_ROUNDING_MODE_SORT:
            return z3.RoundNearestTiesToEven(self.ctx).sort()
        if kind == z3.Z3_CHAR_SORT:
            return z3.CharSort(self.ctx)
        if kind == z3.Z3_SEQ_SORT:
            return (z3.StringSort(self.ctx) if sort.is_string()
                    else z3.SeqSort(self._sort(sort.basis())))
        if (kind == z3.Z3_ARRAY_SORT
                and z3.Z3_get_array_arity(sort.ctx_ref(), sort.ast) == 1):
            return z3.ArraySort(self._sort(sort.domain()),
                                self._sort(sort.range()))
        if kind == z3.Z3_UNINTERPRETED_SORT:
            return z3.DeclareSort(sort.name(), self.ctx)
        raise CannotCarry(f"the sort {sort.sexpr()}")

    def _declare_datatypes(self, nodes: list[z3.ExprRef]) -> None:
        """Every data type *nodes* reach that is not known yet, declared as
        one group, since any may hold any other."""
        found: list[z3.DatatypeSortRef] = []
        seen: set[int] = set()
        for node in nodes:
            if z3.is_app(node):
                decl = node.decl()
                todo = [decl.range(),
                        *(decl.domain(i) for i in range(decl.arity()))]
            elif z3.is_var(node):
                todo = [node.sort()]
            else:
                q = cast(z3.QuantifierRef, node)
                todo = [q.var_sort(i) for i in range(q.num_vars())]
            while todo:
                sort = todo.pop()
                if sort.get_id() in seen or sort.get_id() in self.sorts:
                    continue
                seen.add(sort.get_id())
                self.held.append(sort)
                if sort.kind() == z3.Z3_DATATYPE_SORT:
                    found.append(sort)
                    todo.extend(
                        c.domain(j) for c in _constructors(sort)
                        for j in range(c.arity()))
                elif sort.kind() == z3.Z3_ARRAY_SORT:
                    todo.extend((sort.domain(), sort.range()))
                elif sort.kind() == z3.Z3_SEQ_SORT and not sort.is_string():
                    todo.append(sort.basis())
        if not found:
            return
        builders = {s.get_id(): z3.Datatype(s.name(), ctx=self.ctx)
                    for s in found}
        for sort in found:
            for i, c in enumerate(_constructors(sort)):
                builders[sort.get_id()].declare(c.name(), *(
                    (sort.accessor(i, j).name(),
                     builders.get(c.domain(j).get_id())
                     or self._sort(c.domain(j)))
                    for j in range(c.arity())))
        made = z3.CreateDatatypes(*(builders[s.get_id()] for s in found))
        for sort, new in zip(found, made):
            self._stands_for_sort(sort, new)
        for sort, new in zip(found, made):
            for i, c in enumerate(_constructors(sort)):
                self._stands_for(c, new.constructor(i))
                self._stands_for(sort.recognizer(i), new.recognizer(i))
                for j in range(c.arity()):
                    self._stands_for(sort.accessor(i, j), new.accessor(i, j))

    # -- declarations --------------------------------------------------

    def _declare_function(self, decl: z3.FuncDeclRef) -> None:
        """A constant or a function the source declared by name."""
        src, n = decl.ctx_ref(), decl.arity()
        self._stands_for(decl, z3.FuncDeclRef(z3.Z3_mk_func_decl(
            self.ctx.ref(),
            self._symbol(src, z3.Z3_get_decl_name(src, decl.ast)), n,
            (z3.Sort * n)(*(self._sort(decl.domain(i)).ast
                            for i in range(n))),
            self._sort(decl.range()).ast), self.ctx), self._name(decl.name()))

    def _declare_operators(self, operators: list[z3.FuncDeclRef]) -> None:
        """Z3's own operators.  Its interface makes one only through the
        operator's own constructor, so each is read from one application of
        it to constants of its domain.  The operators over every sort are
        applied here (:data:`_OVER_ANY_SORT`).  The rest, which are over
        Z3's own sorts, are written as SMT-LIB text, read in a context that
        holds nothing else, and translated from it: Z3's parser does not
        stand a data type called `List`, or a sort's name twice."""
        rest: list[z3.FuncDeclRef] = []
        for decl in operators:
            make = _OVER_ANY_SORT.get(decl.kind())
            if make is None:
                rest.append(decl)
                continue
            args = [z3.Const(f"{_OPERAND}{i}", self._sort(decl.domain(i)))
                    for i in range(decl.arity())]
            app = z3.ExprRef(make(
                self.ctx.ref(), self._sort(decl.range()),
                [a.as_ast() for a in args]), self.ctx)
            self._stands_for(decl, app.decl())
        if not rest:
            return
        relay = _Carrier(z3.Context())
        relay.inverse = _Carrier(self.ctx)
        lines: list[str] = []
        operands: dict[str, z3.ExprRef] = {}
        for decl in rest:
            args = []
            for i in range(decl.arity()):
                name = f"{_OPERAND}{len(operands)}"
                operands[name] = z3.Const(name, relay._sort(decl.domain(i)))
                args.append(z3.Const(name, decl.domain(i)))
            app = z3.ExprRef(z3.Z3_mk_app(
                decl.ctx_ref(), decl.ast, len(args),
                (z3.Ast * len(args))(*(a.as_ast() for a in args))), decl.ctx)
            lines.append(f"(assert (= {app.sexpr()} {app.sexpr()}))")
        read = z3.parse_smt2_string(
            "\n".join(lines), decls=operands, ctx=relay.ctx)
        if len(read) != len(rest):
            raise CannotCarry("an operator read as none")
        for decl, equation in zip(rest, read):
            if equation.num_args() != 2 or not z3.is_app(equation.arg(0)):
                raise CannotCarry(f"the operator {decl.sexpr()}")
            self._stands_for(
                decl, equation.arg(0).decl().translate(self.ctx))

    def _stands_for(
        self, decl: z3.FuncDeclRef, made: z3.FuncDeclRef,
        name: str | None = None,
    ) -> None:
        """Record *made* for *decl*, once shown the same declaration: its
        name (*name*, where the target gives it another), kind, parameters,
        domain and range."""
        if (made.kind() != decl.kind()
                or made.name() != (decl.name() if name is None else name)
                or made.arity() != decl.arity()
                or not self._same_sort(decl.range(), made.range())
                or not all(self._same_sort(decl.domain(i), made.domain(i))
                           for i in range(decl.arity()))
                or not self._same_parameters(decl, made)):
            raise CannotCarry(f"the declaration {decl.sexpr()}")
        self._record_decl(decl, made)

    def _same_sort(self, sort: z3.SortRef, made: z3.SortRef) -> bool:
        return bool(self._sort(sort).eq(made))

    def _same_parameters(
        self, decl: z3.FuncDeclRef, made: z3.FuncDeclRef,
    ) -> bool:
        theirs, ours = decl.params(), made.params()
        return len(theirs) == len(ours) and all(
            self._same_parameter(a, b) for a, b in zip(theirs, ours))

    def _same_parameter(self, theirs: object, ours: object) -> bool:
        if isinstance(theirs, z3.SortRef):
            return (isinstance(ours, z3.SortRef)
                    and self._same_sort(theirs, ours))
        if isinstance(theirs, z3.FuncDeclRef):
            known = self.decls.get(theirs.get_id())
            return known is not None and known.eq(ours)
        if isinstance(theirs, z3.AstRef):
            return False
        return type(theirs) is type(ours) and bool(theirs == ours)


def _is_value(node: z3.ExprRef) -> bool:
    """Whether *node* is a literal `_Carrier._value` builds."""
    kind = node.decl().kind()
    return (kind in (z3.Z3_OP_ANUM, z3.Z3_OP_BNUM) or kind in _FP_VALUES
            or bool(z3.Z3_is_string(node.ctx_ref(), node.as_ast())))


def _is_element(node: z3.ExprRef) -> bool:
    """Whether *node* is an element of an opaque sort as a model names it:
    unlike a constant a program declares, its declaration has parameters."""
    return (node.num_args() == 0
            and node.sort().kind() == z3.Z3_UNINTERPRETED_SORT
            and bool(node.decl().params()))


def _constructors(sort: z3.DatatypeSortRef) -> list[z3.FuncDeclRef]:
    return [sort.constructor(i) for i in range(sort.num_constructors())]


def _patterns(q: z3.QuantifierRef) -> list[list[z3.ExprRef]]:
    """The terms of each pattern of *q*."""
    return [q.pattern(i).children() for i in range(q.num_patterns())]


def _in_order(roots: list[z3.ExprRef]) -> list[z3.ExprRef]:
    """Every node *roots* reach, once each, a node after its parts, in an
    order that reads only the terms' shape."""
    done: set[int] = set()
    order: list[z3.ExprRef] = []
    stack = [(root, False) for root in reversed(roots)]
    while stack:
        node, opened = stack.pop()
        if node.get_id() in done:
            continue
        if opened:
            done.add(node.get_id())
            order.append(node)
            continue
        stack.append((node, True))
        if z3.is_quantifier(node):
            q = cast(z3.QuantifierRef, node)
            parts = [q.body(), *(t for terms in _patterns(q) for t in terms)]
        else:
            parts = node.children()
        stack.extend((part, False) for part in reversed(parts))
    return order
