"""Vera SMT translation layer — AST to Z3 bridge.

Translates Vera AST expressions into Z3 formulas for contract
verification.  Manages solver context, variable declarations,
De Bruijn slot resolution, and counterexample extraction.

See spec/06-contracts.md, Section 6.4 "Verification Conditions".
"""

from __future__ import annotations

import dataclasses
import enum
import hashlib

import contextlib
import itertools
import math
import os
import struct
import sys
import time
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import (
    TYPE_CHECKING, Any, Callable, ContextManager, Literal, NamedTuple,
    TypeAlias, cast,
)

import z3

from vera import ast, fold, naming, narrowing, patterns
from vera.monomorphize import mangle_type_name
from vera import carriers
from vera.crossing import CarriedModel, Crossing
from vera.regularity import RegularityIndex, adt_names_in
from vera.builtin_domains import CallContract, call_contract, contract_owed
from vera.builtins import constant_value
from vera.lowering import compare_desugar, handled_body_runs_to_its_end
from vera.slots import substitute_parameters
from vera.waiting import WatchedSolver
from vera.naming import EMPTY_ALIAS_ENV, AliasEnv
from vera import evaluate, literals
from vera.literals import NO_LITERAL
from vera.heap_layout import (
    MIN_ELEMENT_BYTES, element_bytes, is_pair_name, length_limit,
)
from vera.types import (
    AdtType,
    PrimitiveType,
    PureEffectRow,
    RefinedType,
    Type,
    TypeVar,
    base_type,
    erases_to_unit,
    may_not_return,
    yields_no_value,
    BOOL,
    BYTE,
    FLOAT64,
    INT,
    NAT,
    PRIMITIVES,
    STRING,
)

if TYPE_CHECKING:
    from vera.environment import AdtInfo


# IEEE-754 binary64 (double): 11 exponent bits, 53 significand bits (#797).
# `@Float64` maps to this FloatingPoint sort so Tier-1 verification respects the
# real machine semantics — NaN, +/-Inf, signed zero, and round-nearest-ties-to-
# even rounding — instead of Z3's exact, unbounded `Real` (which proved
# contracts the runtime then rejected).  Z3's overloaded operators on FP terms
# default to RNE, so `_translate_binary` needs no rounding-mode change.
_FLOAT64_SORT = z3.FPSort(11, 53)

# i64 range — the codegen target width for @Int and the trap boundary for
# float_to_int's `i64.trunc_f64_s` (#807).
_I64_MIN = -(2**63)
_I64_MAX = 2**63 - 1
# The largest value a @Nat holds: the top of the i64 it is (spec §2.2).
_NAT_MAX = _I64_MAX


def _wasm_fp_max(a: z3.FPRef, b: z3.FPRef) -> z3.FPRef:
    """Z3 model of WASM ``f64.max`` (#807).

    Z3's own ``z3.fpMax`` does NOT match WASM: SMT-LIB ``fp.max`` returns the
    *other* operand when one is NaN and leaves the ±0 case implementation-
    defined, whereas WASM ``f64.max`` PROPAGATES NaN and returns ``+0`` for any
    ``max(±0, ∓0)``.  Modeling ``float_clamp`` with ``z3.fpMax`` would therefore
    be unsound (it would prove ``!float_is_nan(clamp(NaN, …))``).  This builds
    the faithful WASM semantics explicitly:

      - either operand NaN → NaN;
      - strictly greater operand wins;
      - on a tie (includes ±0 and equal values): both ±0 → ``+0`` unless BOTH
        are ``-0`` (in which case ``-0``); otherwise the (equal) operand.
    """
    return z3.If(
        z3.Or(z3.fpIsNaN(a), z3.fpIsNaN(b)),
        z3.fpNaN(_FLOAT64_SORT),
        z3.If(
            z3.fpGT(a, b),
            a,
            z3.If(
                z3.fpGT(b, a),
                b,
                z3.If(
                    z3.And(z3.fpIsZero(a), z3.fpIsZero(b)),
                    z3.If(
                        z3.And(z3.fpIsNegative(a), z3.fpIsNegative(b)),
                        z3.fpMinusZero(_FLOAT64_SORT),
                        z3.fpPlusZero(_FLOAT64_SORT),
                    ),
                    a,
                ),
            ),
        ),
    )


def _wasm_fp_min(a: z3.FPRef, b: z3.FPRef) -> z3.FPRef:
    """Z3 model of WASM ``f64.min`` (#807) — the ``min`` dual of
    :func:`_wasm_fp_max`.  NaN propagates; on a ±0 tie WASM returns ``-0`` if
    EITHER operand is ``-0`` (otherwise ``+0``)."""
    return z3.If(
        z3.Or(z3.fpIsNaN(a), z3.fpIsNaN(b)),
        z3.fpNaN(_FLOAT64_SORT),
        z3.If(
            z3.fpLT(a, b),
            a,
            z3.If(
                z3.fpLT(b, a),
                b,
                z3.If(
                    z3.And(z3.fpIsZero(a), z3.fpIsZero(b)),
                    z3.If(
                        z3.Or(z3.fpIsNegative(a), z3.fpIsNegative(b)),
                        z3.fpMinusZero(_FLOAT64_SORT),
                        z3.fpPlusZero(_FLOAT64_SORT),
                    ),
                    a,
                ),
            ),
        ),
    )


# =====================================================================
# Slot environment — De Bruijn → Z3 variable mapping
# =====================================================================

@dataclass
class SlotEnv:
    """Maps Vera typed De Bruijn indices to Z3 variables.

    Maintains a stack per type name.  Index 0 = most recent binding
    (last element in the list), matching De Bruijn convention.

    Each binding says beside its term whether what it was bound to is a
    known form (spec §6.4.2, `SmtContext.known_form`).  It is said here once,
    by whoever binds, and no reader takes it from the term.  A binder that
    says nothing is not known.
    """

    _stacks: dict[str, list[z3.ExprRef]] = field(default_factory=dict)
    _known: dict[str, list[bool]] = field(default_factory=dict)

    def resolve(self, type_name: str, index: int) -> z3.ExprRef | None:
        """Look up @Type.index in the current scope."""
        stack = self._stacks.get(type_name, [])
        pos = len(stack) - 1 - index
        if 0 <= pos < len(stack):
            return stack[pos]
        return None

    def known(self, type_name: str, index: int) -> bool:
        """Whether @Type.index is bound to a known form (spec §6.4.2)."""
        stack = self._known.get(type_name, [])
        return index < len(stack) and stack[len(stack) - 1 - index]

    def bindings(self) -> Iterator[tuple[str, z3.ExprRef, bool]]:
        """Every binding in scope, by name and then oldest first, with
        whether it is known."""
        for name in sorted(self._stacks):
            for term, known in zip(
                    self._stacks[name], self._known[name], strict=True):
                yield name, term, known

    def push(
        self, type_name: str, expr: z3.ExprRef, *, known: bool = False,
    ) -> SlotEnv:
        """Return a new environment with *expr* pushed for *type_name*, which
        is *known* where the expression it is bound to is a known form."""
        new_stacks = {k: list(v) for k, v in self._stacks.items()}
        new_stacks.setdefault(type_name, []).append(expr)
        new_known = {k: list(v) for k, v in self._known.items()}
        new_known.setdefault(type_name, []).append(known)
        return SlotEnv(new_stacks, new_known)


# =====================================================================
# SMT result
# =====================================================================

@dataclass(frozen=True)
class Counterexample:
    """A refutation's model, read at the function's inputs (#1871).

    Two representations, kept apart: :attr:`values` is the data, the model's
    value of each input, which a decision reads
    (`ContractVerifier._discharging_clause`); :attr:`shown` and
    :attr:`result` are the display, each value written as the program would
    write it (`vera.literals`), which only a diagnostic prints.  A change to
    how a value is written moves no verdict.

    The inputs are the function's parameters, named by the slot references
    the source binds them to (#1767) and listed by name, or a refinement
    predicate's binder; a constant the context declared for
    itself (a call's stand-in, an array literal, a shadow) is none of them
    and appears in neither.  A zero-size input (`@Unit`) is not listed; one
    with no literal form is listed with :data:`vera.literals.NO_LITERAL`.
    """

    values: Mapping[str, z3.ExprRef]
    shown: tuple[tuple[str, str], ...]
    result: str | None = None
    #: #1785: the refutation's values could not be reproduced in a fresh
    #: context (:func:`solver_in_fresh_context`), so none is listed: the
    #: block says so in :data:`WITHHELD_COUNTEREXAMPLE`, and no value is
    #: read from the shared context's model, which the process's history
    #: chose.
    withheld: bool = False

    def value(self, name: str) -> z3.ExprRef | None:
        """The model's value of the input *name*."""
        return self.values.get(name)

    def lines(self, result_name: str | None = None) -> list[str]:
        """Each listed input as ``name = literal`` (or the no-literal note),
        then ``result_name = literal`` when a name is given; the one
        withheld sentence when the values were withheld."""
        if self.withheld:
            return [WITHHELD_COUNTEREXAMPLE]
        listed = list(self.shown)
        if result_name is not None and self.result is not None:
            listed.append((result_name, self.result))
        return [f"{name}: {text}" if text == NO_LITERAL else f"{name} = {text}"
                for name, text in listed]

    def as_dict(self) -> dict[str, str]:
        """The display, keyed by name (an obligation's record)."""
        out = dict(self.shown)
        if self.result is not None:
            out["@result"] = self.result
        return out


#: #1785: the counterexample block's one line when the fresh context did
#: not reproduce the refutation (a timeout there, or a query that cannot be
#: carried).  The verdict, code, location and status stand as found.
WITHHELD_COUNTEREXAMPLE = (
    "A counterexample was found; its values are withheld because they "
    "could not be reproduced.")


#: A pure call's result, and its symbol applied to the call's arguments.
_Call: TypeAlias = "tuple[z3.ExprRef, z3.ExprRef]"


def _is_operator(term: z3.ExprRef) -> bool:
    """Whether *term*, a number, is a numeral, an operator of the solver's
    arithmetic over other terms, or an `if` between two: whether what it
    reads says what it is."""
    kind = term.decl().kind()
    return bool(
        kind == z3.Z3_OP_ITE
        or z3.Z3_OP_ANUM <= kind <= z3.Z3_OP_POWER
        or z3.Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN <= kind
        <= z3.Z3_OP_FPA_TO_IEEE_BV)


def _reads_a_bound_variable(term: z3.ExprRef) -> bool:
    """Whether *term* reads a variable a quantifier around it, or in it,
    binds."""
    seen: set[int] = set()
    stack = [term]
    while stack:
        cur = stack.pop()
        if z3.is_var(cur):
            return True
        if cur.get_id() not in seen:
            seen.add(cur.get_id())
            stack.extend(cur.children())
    return False


#: The stages of a question that reads two calls of one function
#: (`CallSolver._answer`), in the order they are asked, each with its share of
#: the question's one budget.  A stage may run until its share and those of
#: the stages before it are spent, so what one leaves goes to the next, and no
#: stage can use the share of a later one.
#:
#: "whole" has the last share because its answer is always the question's, so
#: it must be asked whatever the others do: with nothing kept for it, five
#: programs whose question is hard without the equations and takes some
#: milliseconds with them were refused.  "without" has the largest, because a
#: hard question that it proves is often harder with the equations.  The
#: points are asked only where "without" ended with a model, mostly early, and
#: take what it left.
#:
#: Measured at 2 s over 94 programs, 30 of them with hard premises: the rows
#: proved were 478 with "without" at 1/4 or 1/3, 483 at 1/2, 487 and 489 at
#: 2/3 and 485 at 3/4.  From 2/3 up, the rows that differ are answered at the
#: budget itself and differ between two runs of one division.  So this is the
#: division of those that keeps the most for "whole".
STAGE_SHARES: dict[str, Fraction] = {
    "without": Fraction(16, 24),
    "point": Fraction(1, 24),
    "apart": Fraction(1, 24),
    "point_apart": Fraction(1, 24),
    "whole": Fraction(5, 24),
}


class CallSolver(WatchedSolver):
    """A solver that is told of each pure call's result beside its
    assertions (`note_call`, #2107), and puts what it was told to a question
    only where the question needs it: THE one place that decides that.

    ``result == symbol(arguments)`` puts the arguments' terms in a question
    that reads the result, and the solver has to decide whether they are
    equal.  Three `Float64` divisions took a question from under a
    millisecond to its whole budget, and the question was of the results
    alone.  So the equations are not assertions, and `check` asks for less
    first.

    An equation can matter only where the question reads two results of one
    symbol (`_read`): a single one says what a constant is that nothing else
    limits.  Of those that can:

    1. The question is asked without them.  `unsat` is the answer, since
       they are premises, and fewer premises proved it.
    2. A model of that question is a model of the whole one where the
       results agree with some values of the arguments.  The question is
       asked with the equations at a point, or two: each input of the
       arguments' arithmetic (`_inputs_of`) is held to a value (`_point`,
       `_point_apart`), so that arithmetic is over constants.  `sat` is the
       answer, since a point only adds premises.
    3. Otherwise the whole question is asked, and its answer is the answer.

    A point is never left among the assertions, so no `unsat` rests on one.

    So an answer of `sat` or `unsat` is the one a solver that holds every
    equation as an assertion would give, and never the other.

    The stages are one question and share its budget (`set`'s `timeout`) as
    `STAGE_SHARES` says.  The whole question has at least the last share of
    it, less what the solver ran past the limit of the stage before, and no
    stage is given time past the budget.  An `unknown` says that the stages
    did not answer in their shares: a solver that holds every equation may
    answer that question in the same budget.
    """

    def __init__(self, ctx: z3.Context | None = None) -> None:
        super().__init__(ctx=ctx)
        #: Each symbol's calls, by the id of the symbol and of the result:
        #: the result, with the symbol applied to the call's arguments.
        self._calls: dict[int, dict[int, _Call]] = {}
        #: The constants a term reads (`_constants`), by its id, with it.
        self._constants_of: dict[
            int, tuple[z3.ExprRef, dict[int, z3.ExprRef]]] = {}
        #: The model of the last `sat`, where a scope `check` left held it.
        self._found: z3.ModelRef | None = None
        #: The budget of one question in milliseconds; None for no limit.
        self._budget_ms: int | None = None
        #: When the question being asked was put.
        self._asked_at = 0.0

    def set(self, *args: Any, **keys: Any) -> None:
        super().set(*args, **keys)
        given = {**dict(zip(args[::2], args[1::2], strict=True)), **keys}
        if "timeout" in given:
            self._budget_ms = given["timeout"]

    def note_call(
        self, result: z3.ExprRef, applied: z3.ExprRef,
    ) -> list[_Call]:
        """Record that *result*, a constant, is *applied*, a symbol applied
        to the terms of a call's arguments.  It holds at every point, and
        `reset` forgets it.  The calls whose equations this one makes
        premises (`assertions`): none at a symbol's first, both at its
        second."""
        calls = self._calls.setdefault(applied.decl().get_id(), {})
        if result.get_id() in calls:
            return []
        calls[result.get_id()] = (result, applied)
        return (list(calls.values()) if len(calls) == 2
                else [(result, applied)] if len(calls) > 2 else [])

    def reset(self) -> None:
        super().reset()
        self._calls.clear()
        self._constants_of.clear()
        self._found = None

    def noted_calls(self) -> list[_Call]:
        """Every call of a symbol that has two."""
        return [call for calls in self._calls.values() if len(calls) > 1
                for call in calls.values()]

    def own_assertions(self) -> z3.AstVector:
        """What was asserted, without the calls noted beside it."""
        return super().assertions()

    def assertions(self) -> z3.AstVector:
        """The premises: what was asserted, and the equation of every call
        that has a second beside it."""
        held = super().assertions()
        for result, applied in self.noted_calls():
            held.push(result == applied)
        return held

    def model(self) -> z3.ModelRef:
        return super().model() if self._found is None else self._found

    def check(self, *assumptions: z3.ExprRef) -> z3.CheckSatResult:
        self._asked_at = time.monotonic()
        try:
            return self._answer(assumptions)
        finally:
            if self._budget_ms is not None:
                super().set("timeout", self._budget_ms)

    def _answer(
        self, assumptions: Sequence[z3.ExprRef],
    ) -> z3.CheckSatResult:
        """`check`'s answer, by its stages."""
        self._found = None
        calls = self._read(assumptions)
        if not calls:
            return self._in_its_share("whole", assumptions)
        answer = self._in_its_share("without", assumptions)
        if answer == z3.unsat:
            return answer
        inputs = self._inputs_of(calls) if answer == z3.sat else []
        if inputs:
            point = self._point(inputs)
            if self._ask("point", calls, point, assumptions) == z3.sat:
                return z3.sat
            point = self._point_apart(inputs, assumptions)
            if point and self._ask(
                    "point_apart", calls, point, assumptions) == z3.sat:
                return z3.sat
        return self._ask("whole", calls, [], assumptions)

    def _in_its_share(
        self, stage: str, assumptions: Sequence[z3.ExprRef],
    ) -> z3.CheckSatResult:
        """The solver's answer in the time *stage* has: until the shares of
        the stages up to it, its own with them, are spent (`STAGE_SHARES`)."""
        if self._budget_ms is not None:
            share = Fraction(0)
            for name, part in STAGE_SHARES.items():
                share += part
                if name == stage:
                    break
            spent = (time.monotonic() - self._asked_at) * 1000
            left = int(float(share * self._budget_ms) - spent)
            if left < 1:
                return z3.unknown
            super().set("timeout", left)
        return super().check(*assumptions)

    def _ask(
        self, stage: str, calls: list[_Call], point: list[z3.ExprRef],
        assumptions: Sequence[z3.ExprRef],
    ) -> z3.CheckSatResult:
        """*stage*'s answer with the equations of *calls*, at *point*, and the
        model of a `sat`.  Neither is an assertion afterwards."""
        self.push()
        try:
            self.add(*(result == applied for result, applied in calls),
                     *point)
            answer = self._in_its_share(stage, assumptions)
            if answer == z3.sat:
                self._found = super().model()
            return answer
        finally:
            self.pop()

    def _read(self, assumptions: Sequence[z3.ExprRef]) -> list[_Call]:
        """The calls whose equations can matter to the question: those of a
        symbol two of whose results it reads.  An equation put to it brings
        the arguments' terms, which may read more results."""
        several = [c for c in self._calls.values() if len(c) > 1]
        if not several:
            return []
        read: set[int] = set()
        for term in (*super().assertions(), *assumptions):
            read.update(self._constants(term))
        while True:
            calls = [call for noted in several
                     if len(inside := noted.keys() & read) > 1
                     for at, call in noted.items() if at in inside]
            more = {at for _, applied in calls
                    for at in self._constants(applied)} - read
            if not more:
                return calls
            read |= more

    def _constants(self, term: z3.ExprRef) -> dict[int, z3.ExprRef]:
        """The uninterpreted constants *term* reads, by id, in the order
        they are met."""
        kept = self._constants_of.get(term.get_id())
        if kept is None:
            found: dict[int, z3.ExprRef] = {}
            seen: set[int] = set()
            stack = [term]
            while stack:
                cur = stack.pop()
                if cur.get_id() in seen:
                    continue
                seen.add(cur.get_id())
                if z3.is_quantifier(cur):
                    stack.append(cast(z3.QuantifierRef, cur).body())
                elif z3.is_const(cur):
                    if cur.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                        found[cur.get_id()] = cur
                else:
                    stack.extend(reversed(cur.children()))
            # Held with its term, so the id is no other's while it stands.
            kept = self._constants_of[term.get_id()] = (term, found)
        return kept[1]

    def _inputs_of(self, calls: list[_Call]) -> list[z3.ExprRef]:
        """The leaves of the arithmetic in the arguments of *calls*: every
        number they read that is not an operator applied to others
        (`_is_operator`).

        It is a rule of structure, and names no kind of leaf: a parameter, a
        field, an element, a length and another call's result are alike.
        None has to be named.  Holding any term to a value only adds a
        premise, so a `sat` with it held is a `sat` of the question without,
        whatever the term is; and one that is missed costs time alone.

        The arguments are read as the solver simplifies them, where a field
        of a value built in place is what the value was built from.  A term
        over a variable a quantifier binds has no one value to hold."""
        found: dict[int, z3.ExprRef] = {}
        seen: set[int] = set()
        stack = [z3.simplify(argument) for _, applied in reversed(calls)
                 for argument in reversed(applied.children())]
        while stack:
            cur = stack.pop()
            if cur.get_id() in seen or z3.is_var(cur):
                continue
            seen.add(cur.get_id())
            if z3.is_quantifier(cur):
                stack.append(cast(z3.QuantifierRef, cur).body())
                continue
            if (cur.sort_kind() in (
                    z3.Z3_FLOATING_POINT_SORT, z3.Z3_INT_SORT)
                    and not _is_operator(cur)
                    and not _reads_a_bound_variable(cur)):
                found[cur.get_id()] = cur
            stack.extend(reversed(cur.children()))
        return list(found.values())

    def _point(self, inputs: list[z3.ExprRef]) -> list[z3.ExprRef]:
        """*inputs* at the model just found.  One it leaves free is held to
        a number of its own, a square from 4 up: the sums, differences and
        quotients of these in pairs differ, and results may differ where
        their arguments do."""
        model = super().model()
        held = []
        for n, term in enumerate(inputs, 2):
            value = model.eval(term)
            held.append(term == (
                value if z3.is_int_value(value) or z3.is_fp_value(value)
                else term.sort().cast(n * n)))
        return held

    def _point_apart(
        self, inputs: list[z3.ExprRef], assumptions: Sequence[z3.ExprRef],
    ) -> list[z3.ExprRef]:
        """*inputs* at a model that gives no two of one sort one value, for a
        question whose own premises limit them; empty where none is found."""
        self.push()
        try:
            for kind in (z3.Z3_FLOATING_POINT_SORT, z3.Z3_INT_SORT):
                alike = [c for c in inputs if c.sort_kind() == kind]
                if len(alike) > 1:
                    self.add(z3.Distinct(*alike))
            if self._in_its_share("apart", assumptions) != z3.sat:
                return []
            return self._point(inputs)
        finally:
            self.pop()


class FreshSolver(CallSolver):
    """A solver in a context of its own, and the crossing its assertions came
    by, which reads a model it finds in the context they came from."""

    crossing: Crossing

    def model_here(self, model: z3.ModelRef) -> CarriedModel:
        """*model*, one of this solver's, read at the source's terms."""
        return CarriedModel(self.crossing, model)


def _forms(equation: z3.ExprRef) -> list[z3.ExprRef]:
    """The ways a premise may write *equation*, of a term and its value.

    Either may be its first operand: Python asks a numeral, whose class is
    the narrower, for `term == numeral`.  Z3 keeps the two as two terms."""
    left, right = equation.children()
    forms = [equation, equation.decl()(right, left)]
    for term, value in ((left, right), (right, left)):
        if z3.is_true(value):
            forms.append(term)
        elif z3.is_false(value):
            forms.append(z3.Not(term))
    return forms


def solver_in_fresh_context(
    solver: z3.Solver, timeout_ms: int,
) -> FreshSolver:
    """A solver in a new `z3.Context` holding *solver*'s assertions, each
    built again there, with the budget *timeout_ms* (#1785), and told of the
    calls *solver* was told of, where it is a `CallSolver`.

    Z3 numbers each term from its context's id generator, which hands
    freed ids back first, so in the shared context the ids a query's terms
    take, and with them the model Z3 picks among the satisfying ones,
    depend on every term the process freed before.  A new context has
    freed none.  It also holds nothing but the query's own parts, which is
    why the assertions cross by `vera.crossing.Crossing` and not by Z3's
    ``translate``: that copies every data type the process ever declared,
    and the search took another path for them (#2098).  Its ids, and the
    model, are then a function of the query.  An assertion that cannot be
    built raises `vera.crossing.CannotCarry`, a `z3.Z3Exception`, and no
    solver is returned; each caller then answers that it does not know.  So
    every model a user is shown is read here: a refutation's
    (`SmtContext._check_refutation`) and the tester's input search
    (`vera.tester._generate_inputs_and_search`).  The `Float64` remainder
    search runs here too, verdict and all, since its rounds follow the
    model (`SmtContext._refined_in_fresh_context`, #2013)."""
    ctx = z3.Context()
    fresh = FreshSolver(ctx=ctx)
    fresh.set("timeout", timeout_ms)
    fresh.crossing = Crossing(solver.ctx, ctx)
    if not isinstance(solver, CallSolver):
        fresh.add(*fresh.crossing.there(solver.assertions()))
        return fresh
    fresh.add(*fresh.crossing.there(solver.own_assertions()))
    for call in solver.noted_calls():
        fresh.note_call(*fresh.crossing.there(call))
    return fresh


#: A model of the shared context, or one found in a fresh context and read
#: from the shared one.
AnyModel: TypeAlias = "z3.ModelRef | CarriedModel"


#: The uninterpreted symbol a `Float64` `%` over an operand the solver
#: cannot fold is stated through (#1978): ``vera_f64_rem(a, b)`` is the
#: Euclidean remainder, the value `float_euclidean_rem` gives at constants.
#: Nothing states its definition: the solver's exact ``fp.rem`` over a
#: symbolic operand does not finish in a query's budget.  Where it is read
#: (`float_rem_term`) only the case the other branches leave reaches it,
#: under a range every value there has, and a model that refutes a goal is
#: checked against the definition at the points it reads (`refined_check`).
FLOAT_REM_SYMBOL = "vera_f64_rem"

#: How many rounds of ground instances `refined_check` adds before it
#: calls a refutation undecided.
_FLOAT_REM_ROUNDS = 8


def float_euclidean_rem(a: z3.FPRef, b: z3.FPRef) -> z3.FPRef:
    """Float64 `%`, spec §4.4's Euclidean remainder rounded once (#1978).

    ``fp.rem`` is IEEE 754's remainder, exact: ``a - n * b`` for the
    integer ``n`` nearest ``a / b``, so it lies in ``[-|b|/2, |b|/2]``.
    The Euclidean remainder is the one in ``[0, |b|)`` congruent to it
    modulo ``|b|``: ``fp.rem`` itself where that is not negative, and
    ``fp.rem + |b|`` rounded once where it is.  The run time computes C's
    ``fmod`` exactly and adds ``|b|`` where that is negative
    (`vera/wasm/operators.py` ``_translate_f64_mod``); the two agree, since
    ``fmod`` and ``fp.rem`` differ by exactly ``|b|`` where their signs
    differ.  ``fp.rem`` gives NaN for a NaN operand, an infinite dividend
    and a zero divisor, and the dividend for an infinite divisor, where no
    ``|b|`` is added.  Folded by `z3.simplify` only where both operands are
    constants.
    """
    ctx = a.ctx
    rem = z3.fpRem(a, b, ctx=ctx)
    zero = z3.FPVal(0.0, fps=a.sort(), ctx=ctx)
    return z3.If(
        z3.And(z3.fpLT(rem, zero, ctx=ctx),
               z3.Not(z3.fpIsInf(b, ctx=ctx))),
        z3.fpAdd(z3.RoundNearestTiesToEven(ctx=ctx), rem,
                 z3.fpAbs(b, ctx=ctx), ctx=ctx),
        rem)


def float_rem_term(
    a: z3.FPRef, b: z3.FPRef, rem: z3.FPRef,
) -> tuple[z3.FPRef, z3.BoolRef]:
    """The term for ``a % b`` over `Float64` operands, and the fact its
    uninterpreted part *rem* (``vera_f64_rem(a, b)``) carries (#1978).

    Every case but one is stated exactly, each as the run time computes it
    (`vera/wasm/operators.py` ``_translate_f64_mod``: C's ``fmod``, then
    ``|b|`` added where that is negative and ``b`` is finite):

    - a NaN operand, an infinite dividend or a zero divisor: NaN;
    - an infinite divisor (the dividend finite): the dividend, its sign
      kept, since nothing is added;
    - ``|a| < |b|``: ``fmod`` is ``a`` itself, so the result is ``a`` where
      ``a`` is not negative (``-0.0`` included) and ``a + |b|`` rounded once
      where it is.

    The case left, finite ``a`` and ``b`` with ``|a| >= |b|``, reads *rem*,
    and the fact is what every value there has: ``fmod`` lies strictly
    inside ``(-|b|, |b|)``, so the result lies in ``[0, |b|]`` (``-0.0``
    where ``fmod`` is a negative zero, and ``|b|`` itself where a negative
    ``fmod`` added to ``|b|`` rounds up to it, spec §4.4).  Pure: the
    caller asserts the fact.
    """
    ctx = a.ctx
    zero = z3.FPVal(0.0, fps=a.sort(), ctx=ctx)
    abs_b = z3.fpAbs(b, ctx=ctx)
    nan_case = z3.Or(z3.fpIsNaN(a, ctx=ctx), z3.fpIsNaN(b, ctx=ctx),
                     z3.fpIsInf(a, ctx=ctx), z3.fpIsZero(b, ctx=ctx))
    below = z3.fpLT(z3.fpAbs(a, ctx=ctx), abs_b, ctx=ctx)
    general = z3.And(z3.Not(nan_case), z3.Not(z3.fpIsInf(b, ctx=ctx)),
                     z3.Not(below))
    fact = z3.Implies(
        general, z3.And(z3.fpGEQ(rem, zero, ctx=ctx),
                        z3.fpLEQ(rem, abs_b, ctx=ctx)))
    term = z3.If(
        nan_case, z3.fpNaN(a.sort()),
        z3.If(z3.fpIsInf(b, ctx=ctx), a,
              z3.If(below,
                    z3.If(z3.fpLT(a, zero, ctx=ctx),
                          z3.fpAdd(z3.RoundNearestTiesToEven(ctx=ctx),
                                   a, abs_b, ctx=ctx),
                          a),
                    rem)))
    return term, fact


def float_rem_apps(terms: Iterable[z3.ExprRef]) -> list[z3.ExprRef]:
    """Every ground ``vera_f64_rem`` application in *terms*, outside a
    quantifier (whose bound variables no model gives a value)."""
    found: list[z3.ExprRef] = []
    seen: set[int] = set()
    stack: list[z3.ExprRef] = list(terms)
    while stack:
        t = stack.pop()
        tid = t.get_id()
        if tid in seen:
            continue
        seen.add(tid)
        if z3.is_quantifier(t) or not z3.is_app(t):
            continue
        if t.decl().name() == FLOAT_REM_SYMBOL and t.num_args() == 2:
            found.append(t)
        stack.extend(t.children())
    return found


def _holds_a_quantifier(term: z3.ExprRef) -> bool:
    """Whether a quantifier stands anywhere in *term*."""
    seen: set[int] = set()
    stack: list[z3.ExprRef] = [term]
    while stack:
        t = stack.pop()
        if z3.is_quantifier(t):
            return True
        if t.get_id() not in seen:
            seen.add(t.get_id())
            stack.extend(t.children())
    return False


def _fp_float(value: z3.ExprRef) -> float:
    """The Python float a `Float64` model value is, bit for bit (a NaN's
    payload aside, which no model fixes)."""
    if z3.is_true(z3.simplify(z3.fpIsNaN(value, ctx=value.ctx))):
        return math.nan
    num = z3.simplify(z3.fpToIEEEBV(value, ctx=value.ctx))
    assert isinstance(num, z3.BitVecNumRef)  # noqa: S101 — a value
    return float(struct.unpack("<d", struct.pack("<Q", num.as_long()))[0])


def _float_at_least(x: Fraction) -> float:
    """The least `Float64` not below the real *x* (finite *x*)."""
    f = float(x)
    while Fraction(f) < x:
        f = math.nextafter(f, math.inf)
    while Fraction(math.nextafter(f, -math.inf)) >= x:
        f = math.nextafter(f, -math.inf)
    return f


def _float_below(x: Fraction) -> float:
    """The greatest `Float64` below the real *x* (finite *x*)."""
    f = float(x)
    while Fraction(f) >= x:
        f = math.nextafter(f, -math.inf)
    while Fraction(math.nextafter(f, math.inf)) < x:
        f = math.nextafter(f, math.inf)
    return f


def float_rem_band(
    a: z3.FPRef, b: z3.FPRef, rem: z3.FPRef, va: float, vb: float,
) -> z3.BoolRef | None:
    """The value of ``rem`` (``vera_f64_rem(a, b)``) over the whole band
    of dividends whose quotient is the one at the point ``(va, vb)``
    (#1978), or None where the point is not in the case *rem* is read for.

    For ``B = |vb|`` and ``n = floor(va / B)``, every finite ``a`` with
    ``n * B <= a < (n + 1) * B`` has the exact Euclidean remainder
    ``a - n * B``, in ``[0, B)``, and spec §4.4 rounds it once: that is
    ``fma(-n, B, a)``, one rounding of the exact product and sum.  A zero
    takes the dividend's sign, where the sum gives ``+0.0``.  The band is
    stated by its least and greatest `Float64`, so the implication holds of
    every value, which is what makes it a fact and not a guess.  None where
    ``n`` is not a `Float64` (a quotient past ``2^53`` with a gap at it) or
    a bound overflows.
    """
    if not (math.isfinite(va) and math.isfinite(vb)) or vb == 0:
        return None
    if abs(va) < abs(vb):
        return None
    big_b = Fraction(abs(vb))
    n = math.floor(Fraction(va) / big_b)
    try:
        n_float = float(n)
        lo = _float_at_least(n * big_b)
        hi = _float_below((n + 1) * big_b)
    except OverflowError:
        return None
    if Fraction(n_float) != n or not (math.isfinite(lo)
                                      and math.isfinite(hi)):
        return None
    ctx = a.ctx
    sort = a.sort()
    rne = z3.RoundNearestTiesToEven(ctx=ctx)
    exact = z3.fpFMA(rne, z3.FPVal(-n_float, fps=sort, ctx=ctx),
                     z3.FPVal(float(big_b), fps=sort, ctx=ctx), a, ctx=ctx)
    zero = z3.FPVal(0.0, fps=sort, ctx=ctx)
    value = z3.If(
        z3.And(z3.fpLT(a, zero, ctx=ctx), z3.fpIsZero(exact, ctx=ctx)),
        z3.fpMinusZero(sort), exact)
    in_band = z3.And(
        z3.fpAbs(b, ctx=ctx) == z3.FPVal(float(big_b), fps=sort, ctx=ctx),
        z3.fpGEQ(a, z3.FPVal(lo, fps=sort, ctx=ctx), ctx=ctx),
        z3.fpLEQ(a, z3.FPVal(hi, fps=sort, ctx=ctx), ctx=ctx))
    return z3.Implies(in_band, rem == value)


class _Met(NamedTuple):
    """An application of ``vera_f64_rem`` at the arguments a model gave it.
    The values are Python's: a term made during the search would move the
    ids Z3 gives the search's own, and with them its path."""

    app: z3.ExprRef
    a: float
    b: float
    #: Whether `float_rem_term` reads the symbol there.
    reads: bool


def _model_at_a_met_point(
    solver: z3.Solver, met: Sequence[Sequence[_Met]],
) -> tuple[z3.CheckSatResult, z3.ModelRef | None]:
    """The answer of a search that ran out (`refined_check`): `sat` with a
    model of *solver*'s assertions at one of the points it *met*, else
    `unknown`.

    Each application's arguments are held at the values a model gave them,
    and its value at the operator's own there (#2098).  So a model found
    agrees with the definition, and is one of the query with premises to
    spare.  No model there says nothing of the query, so nothing but `sat` is
    read of the answer, and each point is asked in a scope of its own."""
    for point in met:
        solver.push()
        try:
            for app, at_a, at_b, reads in point:
                a, b = (
                    z3.FPVal(v, app.sort(), ctx=app.ctx) for v in (at_a, at_b))
                solver.add(app.arg(0) == a, app.arg(1) == b)
                if reads:
                    solver.add(app == float_euclidean_rem(a, b))
            if solver.check() == z3.sat:
                return z3.sat, solver.model()
        finally:
            solver.pop()
    return z3.unknown, None


def refined_check(
    solver: z3.Solver, result: z3.CheckSatResult,
    apps: Sequence[z3.ExprRef] | None = None,
) -> tuple[z3.CheckSatResult, z3.ModelRef | None]:
    """*solver*'s verdict once every ``vera_f64_rem`` it reads has its
    value at the points its model reads (#1978).

    A model may give ``vera_f64_rem`` any value its range allows, so a
    `sat` is a refutation only once the model agrees with the definition
    (`float_euclidean_rem`) at every application whose arguments put it in
    the case the symbol is read for (`float_rem_term`).  Where it does not,
    the value over the band of dividends around the model's
    (`float_rem_band`), true of the operator, is added to the solver's
    current scope, and the solver asked again: `unsat` then is a proof,
    since every fact added is true.  Only a model that agrees everywhere it
    reads the symbol is returned `sat`.  Where the solver cannot say, or past
    `_FLOAT_REM_ROUNDS` rounds, the solver is asked for a model at the
    arguments met on the way, with the true value at each
    (`_model_at_a_met_point`): the answer is `unknown` where there is none.

    *apps* is every application the solver's assertions hold
    (`float_rem_apps`), for a caller that asks many times of one solver
    and adds only facts that hold none of their own (the tester's
    blocking clauses and seeds): walking the assertions is then done once,
    not at every check, whose cost grows with every clause the search
    adds.  None walks them here.  With no application, a model is returned
    as it is: nothing in it reads the symbol.
    """
    if result != z3.sat:
        return result, None
    model = solver.model()
    if apps is None:
        apps = float_rem_apps(solver.assertions())
    if not apps:
        return z3.sat, model
    met: list[list[_Met]] = []
    for _ in range(_FLOAT_REM_ROUNDS):
        wrong: list[z3.BoolRef] = []
        point: list[_Met] = []
        for app in apps:
            a = model.eval(app.arg(0), model_completion=True)
            b = model.eval(app.arg(1), model_completion=True)
            va, vb = _fp_float(a), _fp_float(b)
            reads = (math.isfinite(va) and math.isfinite(vb) and vb != 0
                     and abs(va) >= abs(vb))
            point.append(_Met(app, va, vb, reads))
            if not reads:
                continue  # `float_rem_term` reads another branch there
            want = z3.simplify(float_euclidean_rem(a, b))
            got = model.eval(app, model_completion=True)
            if z3.is_true(z3.simplify(got == want)):
                continue
            band = float_rem_band(app.arg(0), app.arg(1), app, va, vb)
            wrong.append(band if band is not None
                         else app.decl()(a, b) == want)
        if not wrong:
            return z3.sat, model
        met.append(point)
        solver.add(*wrong)
        result = solver.check()
        if result == z3.unsat:
            return result, None
        if result != z3.sat:
            break
        model = solver.model()
    return _model_at_a_met_point(solver, met)


class Point(NamedTuple):
    """Where a fact is learned, and the last point that may read it (#2074).

    Both are numbers of a body's evaluation order (`evaluation_order`).
    `SmtContext._enabled` is THE decision whether a query reads a fact, and
    the one reader of both; of a query's own point it reads `at` alone.
    """

    at: int
    #: The exit of the innermost node around the point that the code after
    #: it can run without its having finished (`_may_stop_early`), else
    #: :data:`_END`.
    until: int


#: The solver budget in milliseconds, capped by the run's own, of a question
#: whose undecided answer is safe: whether a body's premises have a model
#: (`verifier._PREMISE_CHECK_TIMEOUT_MS`), and whether a join has an exit
#: (`SmtContext._no_run_takes_another_arm`).  A contradiction that propagates
#: is refuted in single-digit milliseconds.
SCREEN_TIMEOUT_MS = 250

#: A number past every node of a body.
_END = sys.maxsize
#: Before a body, and read at every point: what a driver learns between
#: `SmtContext.open_entry` and `set_point_order`, and a fact true of every
#: value, which `assume_everywhere` says of it.
ENTRY = Point(0, _END)
#: After a body: what is learned while the contracts that run after it are
#: read, and what is learned by code that says no point for it.
AFTER_BODY = Point(_END, _END)


class Span(NamedTuple):
    """A node's place in its body's evaluation order."""

    enter: int
    exit: int
    #: `Point.until` of every point of the node.
    until: int

    def point(self, at: int) -> Point:
        return Point(at, self.until)


def _may_stop_early(node: ast.Node) -> tuple[ast.Node, ...]:
    """The children of *node* that the code after them can run without
    their having run to their end, so a fact learned in one is no fact there
    (#2074): a handled body that a `throw` leaves for the clause
    (`vera.lowering.handled_body_runs_to_its_end`), a handler's clause, which
    runs only if its operation is performed, and a closure's body, which runs
    when it is applied."""
    if isinstance(node, ast.AnonFn):
        return (node.body,)
    if not isinstance(node, ast.HandleExpr):
        return ()
    if handled_body_runs_to_its_end(node.effect):
        return node.clauses
    return (node.body, *node.clauses)


def evaluation_order(root: ast.Node) -> dict[int, Span]:
    """Each node under *root*, by identity, to its (enter, exit) numbers in
    the order the compiled code evaluates the nodes (#1925): one counter
    over a depth-first walk of `vera.fold.children`, so a node's operands,
    arguments and elements exit before it does, left to right, a statement
    exits before the next one is entered.  A fact learned at a node holds
    from its exit; a row at a node is asked before it (spec §6.4.3).

    A handler's clause stands where it runs.  Where an operation returns
    into the body (`vera.lowering.handled_body_runs_to_its_end`), that is at
    the operation, which may be the first thing the body does, so the
    clauses come before the body and read nothing it learns (#2083).  Any
    other clause comes after the body, as the fold visits it: an `Exn` one
    runs once the body has thrown, and every fact of the body has ended
    there.

    With them, the last point a fact learned at the node may be read at
    (`Span.until`, #2074): the exit of the innermost node around it that may
    stop early (`_may_stop_early`), the node itself included, else the end.

    The counter steps by three, so the two numbers below a node's exit
    belong to no other node: two below is its measure point, where a
    recursive call's measure is compared after its arguments
    (`at_measure`), and one below its run point, where a call's
    precondition is checked before the callee runs (`at_run_point`)."""
    #: Each node's enter and exit, and the innermost node around it that may
    #: stop early.
    found: dict[int, tuple[int, int, int | None]] = {}
    enters: dict[int, int] = {}
    counter = 0
    stack: list[tuple[ast.Node, int | None, bool]] = [(root, None, False)]
    while stack:
        node, scope, done = stack.pop()
        counter += 3
        if done:
            found[id(node)] = (enters[id(node)], counter, scope)
            continue
        enters[id(node)] = counter
        stack.append((node, scope, True))
        early = {id(child) for child in _may_stop_early(node)}
        children = fold.children(node)
        if (isinstance(node, ast.HandleExpr)
                and handled_body_runs_to_its_end(node.effect)):
            children = (*(c for c in children if c is not node.body), node.body)
        stack.extend(
            (child, id(child) if id(child) in early else scope, False)
            for child in reversed(children))
    return {
        node_id: Span(enter, leave,
                      _END if scope is None else found[scope][1])
        for node_id, (enter, leave, scope) in found.items()}


class Offered(enum.IntEnum):
    """Which facts an attempt to prove a goal is offered, each level with
    those before it (`SmtContext.check_valid`).  Only a proof from
    ``ESTABLISHED`` facts is Tier 1; the others are withheld from it."""

    #: The facts established at the query's point.
    ESTABLISHED = 0
    #: ... and those established before it, whose last point is past (#2074).
    ENDED = 1
    #: ... and those no run established (`_tainted_facts`, #1363).
    DISCLOSED = 2


#: What refutes a goal: some ``input`` (the counterexample's); every input,
#: ``always``, where the goal is false whatever anything else is (R4,
#: `SmtContext._check_refutation`), or is wrong in code the known values make
#: contradictory (`SmtContext._known_verdict`, #509).  Such code is
#: ``unreached`` where what every run establishes says so (`_never_reached`),
#: and the refutation is ``assumed`` where it does not and the function holds
#: an `assume`.  A diagnostic for each but the first says that no input makes
#: the code right, and for ``unreached`` alone that the code never runs.
Refuted = Literal["input", "always", "unreached", "assumed"]


@dataclass
class SmtResult:
    """Outcome of a Z3 validity check."""

    #: The six outcomes ``check_valid`` produces — its only constructor, so
    #: this list is exhaustive.  ``ended`` (#2074) and ``disclosed`` (#1363)
    #: mean the goal is provable ONLY by leaning on a withheld fact: one
    #: whose last point is past, or one the same run disclosed as neither
    #: proved nor guarded.  Both are honest as a Tier-3 outcome, never as
    #: Tier 1.  Consumers that map a status to user-facing
    #: text handle each by name and reject the rest (see
    #: ``ContractVerifier._undecided_reason``); another added here is a
    #: decision they have to make, not one to inherit.
    status: str  # "verified" | "violated" | "unknown" | "opaque" | "ended" | "disclosed"
    counterexample: Counterexample | None = None
    #: What refutes a ``violated`` goal (:data:`Refuted`).
    refuted: Refuted = "input"


#: A call that can owe a precondition at its site: of a function, by either
#: spelling, or of an effect operation the library defines (#1502).
CallNode = ast.FnCall | ast.ModuleCall | ast.QualifiedCall


@dataclass
class CallViolation:
    """Records a call site where a callee's precondition may not hold."""

    callee_name: str
    call_node: CallNode
    precondition: ast.Requires
    counterexample: Counterexample | None = None
    #: A precondition in the caller's entry terms that the solver confirmed
    #: discharges this one, asked where the violation was found, under its
    #: premises (#1858; :attr:`SmtContext._violation_clause_hook`).
    clause: str | None = None
    #: What refutes the precondition here (:data:`Refuted`).
    refuted: Refuted = "input"


def _digest(text: str) -> bytes:
    return hashlib.blake2b(text.encode("utf-8"), digest_size=16).digest()


@dataclass(frozen=True)
class Refutation:
    """One solver question a pass of the disclosure fixpoint answered with a
    model, and the answer its caller was given (#2013)."""

    #: Who asked (`SmtContext._refutation_scope`): the inputs a
    #: counterexample is read at and the term its result is, with their
    #: sorts.
    scope: bytes
    #: The goal, by its key (`SmtContext._term_key`: its s-expression and
    #: the signature of every declaration it applies).
    goal: bytes
    #: Every assertion on the solver beside the negated goal, each by its
    #: key: the premises the model satisfies.
    premises: frozenset[bytes]
    #: The constants the model gives a value: where a later context reads
    #: its stand-ins (#1696) in the model, as `_chosen_for_a_stand_in` does.
    reads: tuple[z3.ExprRef, ...]
    #: The stand-ins `SmtContext._chosen_for_a_stand_in` showed free (a
    #: refuting model with each at another value), by name; a stand-in the
    #: model reads and that is not here makes the lookup miss.
    shown_free: frozenset[str]
    result: SmtResult
    #: The pass of the fixpoint that asked (`RefutationStore.pass_no`).
    pass_no: int


class RefutationStore:
    """The questions earlier passes of one disclosure fixpoint answered with
    a counterexample, so a later pass is given the same answer without
    asking (#2013).

    The fixpoint verifies every declaration again while the disclosed set
    grows, and a later pass's solver may fail to find a counterexample an
    earlier pass found: it runs out of budget, or a search that follows the
    model takes another path.  Its answer replaced a refutation with "cannot
    decide".  Here the refutation is kept where it is decided, at the
    question: a model of the premises P1 and the negated goal ¬G satisfies
    every subset of P1, so a later question ¬G over premises P2 ⊆ P1 has the
    same model, and `SmtContext._check_refutation` returns the earlier
    answer, status and counterexample, without asking.  The verifier then
    records the obligation and emits its diagnostics as it does for any
    refutation; nothing is joined after the pass.

    Every condition is checked per question, never assumed, each term by
    its text and the signature of every declaration it applies (Z3 prints
    an application without its declaration, so two datatypes sharing a
    constructor name print alike): the same goal, every premise among the
    earlier question's, asked by a context that reads a counterexample at
    the same inputs, of the same sorts, the goal resting
    on no stand-in where the later context stands, and every constant the
    model reads that the later context counts a stand-in (#1696) one the
    model was shown free at (`SmtContext._chosen_for_a_stand_in`, which the
    later context would ask of the same model).  Only a refutation the model
    alone decides is stored.  A verdict reached by an unsat answer (a goal
    proved false for every value of a stand-in, a stand-in the premises
    pin, an `assert` proved false, an index proved out of bounds) rests on
    its premises, is never stored, and is asked again; so are `unknown`,
    a timeout and `unsat`.  A question that misses is asked as it always
    was.  So a hit can only give a later pass the `violated` an earlier one
    established, never a proof.

    Only an earlier pass's answers are read: the first pass asks every
    question, as a run with no fixpoint does."""

    def __init__(self) -> None:
        #: The pass under way, counted from 0 (`next_pass`).
        self.pass_no = 0
        self._by_goal: dict[tuple[bytes, bytes], list[Refutation]] = {}
        #: Every entry, in the order stored: what a warm slice stored is
        #: read back by position (`mark`, `since`).
        self._log: list[Refutation] = []

    def next_pass(self) -> None:
        self.pass_no += 1

    def asked_before(self, scope: bytes, goal: bytes) -> bool:
        """Whether an earlier pass refuted *goal* asked by *scope*."""
        return any(r.pass_no < self.pass_no
                   for r in self._by_goal.get((scope, goal), ()))

    def find(
        self, scope: bytes, goal: bytes, premises: frozenset[bytes],
        is_stand_in: Callable[[z3.ExprRef], bool],
    ) -> SmtResult | None:
        """The answer an earlier pass gave the same question over a superset
        of *premises*, whose model was shown free at every constant it reads
        that *is_stand_in* (the asking context's judgement); None where
        there is none."""
        for r in self._by_goal.get((scope, goal), ()):
            if (r.pass_no < self.pass_no and premises <= r.premises
                    and all(c.decl().name() in r.shown_free
                            for c in r.reads if is_stand_in(c))):
                return r.result
        return None

    def add(self, entry: Refutation) -> None:
        """Store *entry*; a question already stored keeps its first answer."""
        same = self._by_goal.setdefault((entry.scope, entry.goal), [])
        if any(r.premises == entry.premises for r in same):
            return
        same.append(entry)
        self._log.append(entry)

    def mark(self) -> int:
        return len(self._log)

    def since(self, mark: int) -> tuple[Refutation, ...]:
        """The entries stored after *mark*: what one warm slice stored, kept
        with it so a replay of the slice stores them again."""
        return tuple(self._log[mark:])

    def restore(self, entries: Iterable[Refutation]) -> None:
        """Store *entries*, a replayed slice's, as this pass's."""
        for entry in entries:
            self.add(dataclasses.replace(entry, pass_no=self.pass_no))


@dataclass
class CallDemotion:
    """Records a call site whose precondition obligation cannot be checked
    statically (#882).

    Emitted when a callee has a non-trivial ``requires`` but the call cannot
    be translated to Z3 — an argument or the precondition itself uses a
    construct outside the decidable fragment (e.g. an ADT field of a
    host-handle type like ``Map``).  The verifier turns this into a LOUD
    Tier-3 obligation (E532) rather than letting the precondition obligation
    silently not exist: DESIGN.md degrades loudly, and the runtime guard
    still enforces the contract.
    """

    callee_name: str
    call_node: CallNode
    precondition: ast.Requires
    #: The precondition holds, but only from a fact whose last point is past
    #: (`SmtResult`'s ``ended``, #2074).
    ended: bool = False


@dataclass
class CallDischarge:
    """A call site whose precondition was DISCHARGED, for a callee whose
    check sits at the call site (#1480).

    A user callee's `requires` is checked in the callee's own prologue, so a
    discharged call-site precondition leaves no record (Phase A records the
    undischarged ones).  A built-in's declared domain is different: the check
    is emitted inline, at the call, so the call site is where its runtime
    check is and where its obligation has to be — discharged or not.
    """

    callee_name: str
    call_node: CallNode
    precondition: ast.Requires


class AxiomKind(enum.Enum):
    """Which regime the premise screen may handle a quantified axiom under.

    The screen asks a satisfiability question about a function's premise set
    (#1451), and stage 2 of it asks about the QUANTIFIER-FREE part.  What it
    may do with a quantified premise depends on the SHAPE of the axiom, so the
    shape is recorded where the axiom is installed rather than inferred from
    its symbol's name downstream (#1457 review): a name test is a guess about
    a convention, and the direction it fails in is a false Tier 1.

    An axiom with NO tag is foreign to the screen, which is the fail-closed
    answer: the slice's premises are then outside Tier 1's decidable fragment
    and nothing in it is certified on a stage-2 `sat`.
    """

    RANK = "rank"
    """Relates one function's value at DIFFERENT points, so no finite set of
    ground instances captures it.

    `rank(accessor(x)) < rank(x)` is the shape.  Stage 2 drops these, and the
    screen gates any `sat` it gets on the two halves of the premise set
    sharing no uninterpreted symbol — the condition that makes a model of the
    quantifier-free part extend to the whole.
    """

    TOTALITY = "totality"
    """Constrains ONE application's value, pointwise: `length(x) >= 0`.

    A model of the quantifier-free premises together with this axiom's ground
    instances on the `f(t)` terms those premises mention extends to a model of
    the axiom itself, by choosing `f`'s value freely everywhere else.  Stage 2
    therefore CARRIES the instances instead of dropping the axiom, and keeps
    its refutation-completeness for the slice without needing disjointness.
    """

    ELEMENT = "element"  # pragma: no mutate — equivalent: members are compared by identity and no code reads a kind's value (grep: no `.value`, `.name` or `AxiomKind(...)` lookup); measured (W172): with the value None, "XXelementXX" or "ELEMENT", every obligation row and every stated fact over 361 programs is unchanged
    """Constrains each element of ONE sequence, pointwise, by ranges alone:
    `forall i. 0 <= i < length(s) => lo <= index(s, i) <= hi`, the range an
    `Array<Int>` or `Array<Nat>` parameter's type states of its elements
    (#1814), at any depth of a data type the element holds.

    Stage 2 carries its instances at every index term `index(_, t)` the kept
    premises read.  A model of the kept premises and those instances extends
    to the axiom: `index` is uninterpreted, so its value at a point no ground
    term names is free, and an element whose every `Int` position is `0`
    satisfies every range at once, whichever sequences share the point.  The
    symbol is the `index` function the instances are taken at.  Only a body
    of ranges qualifies: a refinement's predicate may have no value, and a
    nested array's quantifier is not ground once instantiated.
    """


@dataclass(frozen=True)
class QuantifiedAxiom:
    """One installed quantified axiom, and the regime it may be handled under."""

    kind: AxiomKind
    #: The uninterpreted symbol the axiom constrains — what the instantiation
    #: collects ground applications of.
    symbol: str


class CallKey(NamedTuple):
    """Which call a result, or a reading of a callee's contract, belongs to
    (:meth:`SmtContext._call_key`, #2097)."""

    #: The call's node (:func:`_identity`).
    node: Any
    #: The id of each argument's term, one for each argument the translation
    #: kept (`_translate_call_args`).
    args: tuple[int, ...]
    #: Whether each argument the call is written with is a known form
    #: (`known_form`): what the callee's contract reads of it differs.
    known: tuple[bool, ...]
    #: All there is to read, for a call in a contract that reads state.
    state: tuple[Any, ...] | None


class Weak(enum.IntEnum):
    """How little is known of a value no refutation may rest on (#1696, R4):
    the kinds `SmtContext._taint` records and
    `SmtContext._mentions_stand_in` reads, each outranking those before it.
    """
    #: A call's result, where a part of what its callee's `ensures` says is a
    #: value of some kind here.  The facts about it can prove what it owes
    #: (#2097).
    PROMISED = 1
    #: A pure callee's one result for its arguments, with nothing else said
    #: of it (`SmtContext._unmodelled_result`, #2137).
    TIED = 2
    #: Any other stand-in: nothing says what decides it.
    UNREAD = 3


@dataclass
class PureCalls:
    """One pure function's symbol (:meth:`SmtContext._one_result`, #2107).
    What it was applied to is told to the solver (`CallSolver.note_call`)."""

    #: The function, held so that its id, the key, is no other's.
    callee: Any
    #: The solver's symbol for it, of its arguments' sorts and its result's.
    symbol: z3.FuncDeclRef


@dataclass(frozen=True)
class CalleeScope:
    """How a callee's OWN contract has to be read (#1208, #1225).

    A ``requires`` / ``ensures`` is written in the module that DECLARED it, so
    reading it is two lookups against that module and not this one: its
    ``@T.n`` slots render against the module's alias env, and the bare names it
    CALLS resolve in the module's function registry.  Both live here, in one
    record, because they are one question — a translation that swapped the
    naming env alone interpreted the callee's precondition using the
    IMPORTER's same-named function's contract, reporting Tier-1 clean on a
    program whose run traps on the real precondition (#1225).

    Applied and restored as a pair by
    :meth:`SmtContext._callee_namespace`, whose saved record is also the
    fallback for a callee nothing pins — so an unpinned callee reads in the
    scope currently in force, never in a mix of two.

    The program the verifier reads is linked (#1694): a qualified call is a
    plain call of its target's link name, which names one declaration, so a
    call is looked up the same way whichever spelling the program wrote.
    """

    alias_env: AliasEnv
    fn_lookup: Callable[[str], Any] | None


# =====================================================================
# SMT context — solver and translation
# =====================================================================

# Z3 operator mapping for binary expressions
_ARITH_OPS: dict[ast.BinOp, str] = {
    ast.BinOp.ADD: "+",
    ast.BinOp.SUB: "-",
    ast.BinOp.MUL: "*",
    ast.BinOp.DIV: "/",
    ast.BinOp.MOD: "%",
}

_CMP_OPS: dict[ast.BinOp, str] = {
    ast.BinOp.EQ: "==",
    ast.BinOp.NEQ: "!=",
    ast.BinOp.LT: "<",
    ast.BinOp.GT: ">",
    ast.BinOp.LE: "<=",
    ast.BinOp.GE: ">=",
}

BOOL_OPS: set[ast.BinOp] = {ast.BinOp.AND, ast.BinOp.OR, ast.BinOp.IMPLIES}

#: What the name of a branch's condition begins with where nothing states
#: the condition (`SmtContext.stated`).
_UNSTATED = "_unstated_condition_"

#: The primitive bases whose refinement predicates a proof is told, and a
#: narrowing into which is asked of the solver (spec §2.6.4, cause 2): the one
#: list of them, which `ContractVerifier._base_slot_name` reads too.  A data
#: type or container base is modelled by its sort.  A predicate over another
#: base (`Byte`, `Unit`) is asked of a refutation alone
#: (`SmtContext._type_facts`).
MODELLED_BASES: tuple[PrimitiveType, ...] = (INT, NAT, BOOL, FLOAT64, STRING)


def byte_range(term: z3.ExprRef) -> list[z3.BoolRef]:
    """The range of a `Byte`, stated of *term*: the one place the solver's
    side writes it.

    It is a premise of a refutation, which has to name a `Byte`
    (`SmtContext._note_byte`), a fact of a refinement predicate's binder,
    which is any value of the base type (spec §2.6), and a bound on the
    inputs `vera test` tries.  It is a fact of no other value: a host can
    call an exported function with a number no `Byte` holds (#2136)."""
    return [term >= 0, term <= 255]


#: The word a stand-in's name carries for the kind of node it stands for
#: (`SmtContext._stand_in`): ``_opaque_call_12_7`` for a call at line 12,
#: column 7.  Any other node is a ``value``.
_STAND_IN_TAGS: Mapping[type[ast.Node], str] = {
    ast.FnCall: "call",
    ast.QualifiedCall: "op",
    ast.IfExpr: "if",
    ast.MatchExpr: "match",
    ast.HandleExpr: "handle",
    ast.Block: "block",
    ast.ArrayLit: "array",
    ast.IndexExpr: "index",
    ast.AnonFn: "closure",
}


# =====================================================================
# ADT type helpers
# =====================================================================

def strip_refinements(ty: Type) -> Type:
    """The type a refinement is REPRESENTED as — the WHOLE chain (#1421).

    The rule is stated in `_vera_type_to_z3_sort`: a refinement's Z3 sort is
    its base's sort, because the predicate constrains values, not the carrier
    set, and is enforced separately as an assumption or obligation.  What that
    rule needs and did not have is ONE implementation.  Two routes stripped
    refinements independently — the sort-key builder and the sort builder —
    and disagreed on a refinement OVER a refinement, which is the #1421
    disagreement one level further in (review of PR #1431, F1).

    It unwrapped ONE level for as long as a chain was unmodellable, and a
    chain therefore had no sort at all.  Stripping the whole chain makes the
    SORT succeed, and that is only right while the PREDICATE reaches the
    value too — otherwise the value becomes an unconstrained `Int` and a
    division by a payload the chain proves positive is reported
    `violated`/E526 on valid code.  Two things had to land first, and both
    have:

    * #1434 made `_translate_refined_predicate` read the whole chain and
      conjoin its levels, so `{ { @Int | P } | Q }` states `P && Q` rather
      than neither; and
    * #1403 made every obligation inside a `match` arm read the facts the
      arm establishes, which is how the conjoined predicate reaches a
      division over a bound payload — the measurement that kept this at one
      level was taken with the arm's facts absent, so the payload was
      unconstrained for a reason that no longer holds.

    Measured on the discriminator both ways round:
    `Option<Tuple<Small, Int>>` with `Small = { @Pos | @Pos.0 < 10 }` over
    `Pos = { @Int | @Int.0 > 0 }` reads `div_zero`/`tier3` while this
    unwraps one level and **verified** once it unwraps the chain, and a
    payload the chain does NOT exclude is still refused
    (`tests/test_verifier_refined_sort_derivation.py`).

    THE RULE THIS OBEYS (#1696): a refinement is represented as its base,
    and what its predicate states is a FACT about the value, stated over
    the term by `SmtContext._type_facts` — whole where the predicate
    translates, and in its translatable part where a sub-expression of it
    has no term, that sub-expression then standing in as a constant of its
    own.  A level of the chain that calls something outside the decidable
    fragment (spec §2.6.4 cause 3) therefore no longer leaves the value a
    bare `Int` with nothing said about it: `{ @L1 | int_to_float(@L1.0) >
    0.0 }` over `{ @Int | @Int.0 > 0 }` states `@Int.0 > 0` of the value,
    and `100 / @L2.0` proves.  Where the stated part does not exclude a
    value the type forbids, the solver may still choose it, so a value
    whose refinement is not fully stated is registered as one no refutation
    may rest on (`declared_facts`, #1470): a `sat` over it reports the
    obligation undecided, never a counterexample.  The earlier gate, which
    kept an unstatable refinement at the `?` key and the `None` sort
    (review of PR #1415, J1), is retired by that rule.  This function stays
    pure and unconditional; it says what a refinement is REPRESENTED as.
    """
    while isinstance(ty, RefinedType):
        ty = ty.base
    return ty


#: The operators whose `int_overflow` row asks the operation's own result to
#: be in range (#798).  Not `/`: a quotient's row asks of its operands
#: (`a == INT_MIN && b == -1`, #1598), so a division's stand-in carries the
#: range, which the value a division leaves always has.
_RANGED_OPS = frozenset({ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL})


def _is_arithmetic(node: object) -> bool:
    """Whether *node* is an operation whose exact integer result a row asks
    to be in range: `+ - *`, a negation, `abs` (#1814, #1875)."""
    if isinstance(node, ast.BinaryExpr):
        return node.op in _RANGED_OPS
    if isinstance(node, ast.UnaryExpr):
        return node.op == ast.UnaryOp.NEG
    return isinstance(node, ast.FnCall) and node.name == "abs"


def _holds_a_chosen_value(term: z3.ExprRef) -> bool:
    """Whether *term* holds a data value the solver chooses: a free
    constant of a datatype sort, a parameter's or an opaque result's, whose
    components the model states nothing of (#1814)."""
    stack: list[z3.ExprRef] = [term]
    seen: set[int] = set()
    while stack:
        item = stack.pop()
        if item.get_id() in seen:
            continue
        seen.add(item.get_id())
        if (z3.is_const(item)
                and item.decl().kind() == z3.Z3_OP_UNINTERPRETED
                and isinstance(item.sort(), z3.DatatypeSortRef)):
            return True
        if z3.is_app(item):
            stack.extend(item.children())
    return False


def _adt_sort_key(adt_name: str, type_args: tuple[Type, ...]) -> str:
    """Build a canonical key for an ADT sort, e.g. ``List<Int>``.

    ONE derivation of the sort a type argument contributes, wherever a term
    carrying it is built or rebuilt (#1421).  A key that two routes spell
    differently is two Z3 sorts for one Vera type, and Z3 raises rather than
    returning an error when they meet — the crash surfaced as an ``E699``
    internal compiler error on `match mk(x) { Some(@PosInt) -> Some(@PosInt.0),
    None -> None }`, where the arms' sorts have to join under a `z3.If`.

    A REFINEMENT contributes its BASE.  `{ @Int | @Int.0 > 0 }` is an `Int` at
    the representation level — its own type docstring says it behaves as its
    base, and the predicate is discharged as an obligation at every narrowing
    site rather than carried in the sort — so `Option<{ @Int | … }>` and
    `Option<Int>` are one sort.  Spelling the refinement `?` instead made it a
    DIFFERENT sort from the `Option<Int>` other routes derive for the same
    value, which is exactly the disagreement that crashed.  Unwrapped in a
    loop, so a refinement over a refinement lands on the same base.
    """
    if not type_args:
        return adt_name
    arg_strs = []
    for a in type_args:
        a = strip_refinements(a)
        if isinstance(a, PrimitiveType):
            # A `Nat` contributes `Int`: the two share one carrier, `Nat`
            # being `Int` with `>= 0`, a fact every binding of one states,
            # so they are one sort as a refinement and its base are (#1594).
            arg_strs.append("Int" if a.name == "Nat" else a.name)
        elif isinstance(a, AdtType):
            arg_strs.append(_adt_sort_key(a.name, a.type_args))
        else:
            # A type variable or a shape the sort layer does not model: the
            # key stays un-nameable on purpose.
            arg_strs.append("?")
    return f"{adt_name}<{', '.join(arg_strs)}>"


class SortKind(enum.Enum):
    """What a sort a :class:`SmtContext` mints models."""

    #: A data type's datatype sort: a declared or built-in data type, or a
    #: ``Tuple``.
    DATA = "data"
    #: An ``Array<T>``'s uninterpreted carrier, ``Array_<element>``.
    ARRAY = "array"
    #: A ``Map``'s or ``Set``'s uninterpreted carrier (#1430).
    COLLECTION = "collection"


@dataclass(frozen=True)
class MintedSort:
    """A sort a context minted: its kind and, for a carrier, the sorts of
    its elements (an array's one, a map's key and value)."""

    kind: SortKind
    elements: tuple[z3.SortRef, ...] = ()


def _cache_key(kind: SortKind, name: str) -> tuple[SortKind, str]:
    """The key a context caches a sort of *kind* called *name* under.

    Tagged with the kind, so a data type's key is never a carrier's,
    whatever the program names its types: a ``data Array_Int`` and an
    ``Array<Int>`` both spell ``Array_Int`` (#1502 review)."""
    return (kind, name)


def _same_call_site(a: ast.Node, b: ast.Node) -> bool:
    """Whether two call nodes are one call site: by span, and by identity for
    a node with no span (#727's key, shared by every call-outcome list)."""
    if a.span is not None and b.span is not None:
        return a.span == b.span
    return a is b


@dataclass(frozen=True)
class PatternCondition:
    """When a `match` pattern matches a value (`SmtContext._pattern_condition`).

    *condition* is every test the pattern makes, to its full depth
    (`vera.patterns.tests`), that the SMT layer can state, and *exact* says
    it states them all, so that the condition holds of exactly the values
    the pattern matches.  A test it cannot state — a `String` literal, which
    no pattern condition has modelled, or a test on a value of a sort it
    does not model — is left out, so an inexact condition holds of every
    value the pattern matches and of some it does not: it may be assumed
    where the arm is known to be taken, and it never selects one arm over
    the next (#1562).  ``None`` where no test can be stated.
    """

    condition: z3.ExprRef | None
    exact: bool


def _sorts_agree(a: z3.ExprRef, b: z3.ExprRef) -> bool:
    """Whether two terms share a Z3 sort, so an ``If`` can join them (#1360)."""
    try:
        return bool(a.sort().eq(b.sort()))
    except (AttributeError, z3.Z3Exception):
        return False


def _ctor_accepts(ctor: z3.FuncDeclRef, args: list[z3.ExprRef]) -> bool:
    """Whether *ctor* can be applied to *args* without a Z3 sort mismatch.

    Asked before applying a resolved constructor, because the sort a
    constructor was resolved to and the sorts its arguments were BUILT as are
    derived by different routes and can disagree (#1360).  Z3 raises rather
    than returning an error for that, and the raise escaped `vera verify` as a
    bare traceback.

    Its own accessors are wrapped for the same reason, mirroring
    :func:`_sorts_agree` above: a predicate written to intercept Z3's raises
    must not be able to raise itself, or the traceback it exists to prevent
    comes from the guard.  ``False`` — "does not accept" — is the conservative
    answer, and routes to the decline path rather than to an application that
    would raise anyway.
    """
    try:
        if ctor.arity() != len(args):
            return False
        return all(ctor.domain(i).eq(a.sort()) for i, a in enumerate(args))
    except (AttributeError, z3.Z3Exception):
        return False


def _z3_sort_name(key: str) -> str:
    """Derive a Z3-legal datatype name from a canonical sort key (#881, #884).

    Single choke point for the ``key -> z3.Datatype`` name transformation that
    was previously inlined at each ``z3.Datatype(...)`` site (#881, centralised
    so mutually-recursive group members and tuples name themselves
    identically).  The transform MUST be **injective** in the type key: Z3's
    per-context datatype cache conflates same-named sorts (last ``create()``
    wins and retroactively mutates earlier ones), so a lossy collision (e.g.
    ``Box<Int>`` and a flat user ADT ``Box_Int`` both sanitizing to
    ``Box_Int``) makes one sort adopt the other's constructors — a false E500
    counterexample on valid code (#884).  Route through the injective #775
    mangler rather than the old lossy ``<``/``>``/``", "`` replacement.
    """
    return mangle_type_name(key)


def _substitute_type(ty: Type, subst: dict[str, Type]) -> Type:
    """Substitute ``TypeVar`` names in *ty* using *subst*."""
    if isinstance(ty, TypeVar):
        return subst.get(ty.name, ty)
    if isinstance(ty, AdtType):
        new_args = tuple(_substitute_type(a, subst) for a in ty.type_args)
        return AdtType(ty.name, new_args)
    return ty


DEFAULT_Z3_TIMEOUT_MS = 10_000
"""Per-query Z3 budget, in milliseconds, when nothing overrides it (#1350)."""

Z3_TIMEOUT_ENV = "VERA_Z3_TIMEOUT_MS"


class Z3BudgetError(ValueError):
    """An explicit Z3 budget that is not a positive integer (#1350).

    Raised rather than silently falling back, because a mistyped budget
    that quietly reverts to the default would be indistinguishable from
    the very host-sensitivity this knob exists to remove.
    """


def resolve_timeout_ms(explicit: int | str | None = None) -> int:
    """The per-query Z3 budget, by the documented precedence (#1350).

    ``explicit`` argument > ``VERA_Z3_TIMEOUT_MS`` > ``DEFAULT_Z3_TIMEOUT_MS``.
    ``explicit`` may be an unparsed string (the CLI flag's raw argument),
    which is validated on the same path as the environment variable.

    The budget decides more than how long a run takes: an obligation whose
    proof lands near it is Tier 1 on a fast host and Tier 3 on a slow one,
    so the tier becomes a property of the machine rather than the program.
    Making the budget settable is what lets a measurement say which it is —
    raise it and a Tier 3 that becomes Tier 1 only needed more time.
    """
    if explicit is not None:
        return _validated_budget(explicit, "timeout_ms")
    raw = os.environ.get(Z3_TIMEOUT_ENV)
    if raw is None:
        return DEFAULT_Z3_TIMEOUT_MS
    # An empty or whitespace-only value is SET, so it is malformed rather
    # than absent: defaulting there would be exactly the silent fallback
    # this function refuses everywhere else.  `int('')` raises, so the
    # ordinary validator already reports it as a non-integer.
    return _validated_budget(raw.strip(), Z3_TIMEOUT_ENV)


def _validated_budget(value: int | str, source: str) -> int:
    try:
        parsed = int(value)
    except (TypeError, ValueError):
        raise Z3BudgetError(
            f"{source}: expected a positive integer number of "
            f"milliseconds, got {value!r}"
        ) from None
    if parsed <= 0:
        raise Z3BudgetError(
            f"{source}: expected a positive integer number of "
            f"milliseconds, got {parsed}"
        )
    # Z3 takes the budget as a C unsigned int, so a larger value would wrap
    # silently (2**32 + 1 is a budget of 1 ms) rather than be refused (#1872).
    if parsed > Z3_MAX_TIMEOUT_MS:
        raise Z3BudgetError(
            f"{source}: expected at most {Z3_MAX_TIMEOUT_MS} milliseconds "
            f"(the solver's limit), got {parsed}"
        )
    return parsed


#: The largest budget Z3's unsigned 32-bit `timeout` parameter holds.
Z3_MAX_TIMEOUT_MS = 2**32 - 1


@dataclass
class RangedValue:
    """A data value whose type's ranges are stated of it as one fact, or
    read at it (#1731, ``ContractVerifier._note_ranges``)."""

    #: The value, held so its id is not reused while the record stands.
    term: z3.ExprRef
    #: The index variables of the element quantifiers it stands under.
    bound: tuple[z3.ExprRef, ...]
    #: Whether its own level can be read out of the fact.
    read: bool = False
    #: The keys of the types the fact is written of it at.
    written: set[str] = field(default_factory=set)


class SmtContext:
    """Z3 solver context with AST-to-Z3 expression translation."""

    def __init__(
        self,
        timeout_ms: int = DEFAULT_Z3_TIMEOUT_MS,
        fn_lookup: Callable[[str], Any] | None = None,
        alias_env: AliasEnv = EMPTY_ALIAS_ENV,
    ) -> None:
        self.solver = CallSolver()
        # #1208: the naming environment this context renders slot names and
        # State/Exn families against.  Defaulted empty for the WARM session,
        # which builds one context before any program is known and rebinds
        # this per program exactly as it rebinds `_fn_lookup`.
        self._alias_env = alias_env
        # #1208/#1225: given a callee's registered info and the scope currently
        # in force, the :class:`CalleeScope` that callee's OWN contract is read
        # in — its module's naming env and its module's function registry.
        # Bound by the verifier to `ContractVerifier._callee_scope`; ``None``
        # (a bare SmtContext, or a driver with a single namespace) reads every
        # callee's contract in this context's own scope.
        self._callee_scope_lookup: (
            Callable[[Any, CalleeScope], CalleeScope] | None
        ) = None
        self.solver.set("timeout", timeout_ms)
        # Retained so reset() can re-apply it on warm-session reuse.
        self._timeout_ms = timeout_ms
        self._vars: dict[str, z3.ExprRef] = {}
        #: #1871: the inputs a counterexample lists: each name, its constant
        #: and its Vera type
        #: (:meth:`declare_input`).  Not ``_vars``, which also holds every
        #: constant the context declares for itself.
        self._inputs: list[tuple[str, z3.ExprRef, Type]] = []
        self._result_var: z3.ExprRef | None = None
        #: Whether `@T.result` is bound to a known form, said with the term
        #: (`set_result_var`), as a slot's binding says it (`SlotEnv`).
        self._result_known = False
        #: Whether each translated block's last expression is a known form
        #: where the block's statements leave it (`last_is_known`).
        self._known_lasts: dict[int, bool] = {}
        # Uninterpreted functions for length (constrained >= 0), keyed by
        # the domain sort itself, never its name (#1502 review): the seeded
        # one is the `Int` symbol an array with no sort of its own is
        # modelled at.
        self._length_fns: dict[z3.SortRef, z3.FuncDeclRef] = {
            z3.IntSort(): z3.Function("length", z3.IntSort(), z3.IntSort()),
        }
        # Uninterpreted index functions for `arr[i]` translation
        # (#667), keyed by the array sort, so each `Array<T>` gets its own
        # typed signature `Array_<T> × Int → <T>`.
        self._index_fns: dict[z3.SortRef, z3.FuncDeclRef] = {}
        # #1502 review: what each sort this context minted models, and a
        # carrier's element sorts, keyed by the sort.  The one record of a
        # sort's kind: no reader recovers it from the sort's name, which a
        # data type can share with a carrier (`data Array_Int`).
        self._minted: dict[z3.SortRef, MintedSort] = {}
        # Callee contract verification
        self._fn_lookup = fn_lookup
        # #1468: given a generic callee's info and its call, the info of the
        # clone the call calls (`ContractVerifier._generic_callee_info`).
        self._generic_callee_hook: Callable[[Any, Any], Any] | None = None
        # #2158: whether a check guards a value of a refined type
        # (`ObligationTable.refinement_guard`).
        self._guarded_type_hook: Callable[[Type], bool] | None = None
        # #1858: given a refuted call's callee info (None for a built-in's
        # domain, whose predicate comes already substituted), the
        # precondition checked, the call, its goal, the caller's env at the
        # call and the counterexample, a clause in the caller's entry terms
        # that discharges it, or None
        # (`ContractVerifier._call_violation_clause`).  Asked where the
        # violation is found, so the solver holds the call's premises.
        self._violation_clause_hook: Callable[..., str | None] | None = None
        # #2145: given a precondition and the call it is asked at, the scope
        # that says the solver is being asked about it
        # (`ContractVerifier._about_call`).  None when no verifier is driving.
        self._about_call_hook: (
            Callable[[ast.Contract, ast.Node], ContextManager[None]] | None
        ) = None
        #: #1763 / #1858: the function entry this context verifies — the
        #: slot environment its parameters make and their (name, constant)
        #: pairs — in which a fix's `requires` is read.  Recorded by the
        #: verifier for a function's context and cleared by :meth:`reset`,
        #: so it lives and ends with the context it describes: a context no
        #: function entry was recorded on (a declaration check, a reset
        #: warm context) has none, and a fix offers no clause there.
        self.entry_scope: tuple[
            SlotEnv, tuple[tuple[str, object], ...]] | None = None
        #: The facts the function's proof assumes of its parameters, as
        #: they reached its premises (#1928): asserted into the base context
        #: and held by every query the function asks.  Recorded by the
        #: verifier beside :attr:`entry_scope` and cleared by :meth:`reset`;
        #: a call's guard omits a fact this holds (`A and (A implies F)` is
        #: `A and F`).
        self.standing_premises: tuple[z3.ExprRef, ...] = ()
        #: The premises `_standing_keys` was built from, and their keys
        #: (`holds_as_premise`).
        self._standing_keys: tuple[
            tuple[z3.ExprRef, ...], frozenset[int]] = ((), frozenset())
        #: Each term `alpha_key` has read, by id, held beside its key so the
        #: id is not freed and reused while the key stands; and the number
        #: of each form that holds a quantifier.
        self._alpha_keys: dict[int, tuple[z3.ExprRef, int]] = {}
        self._alpha_forms: dict[tuple[object, ...], int] = {}
        #: By sort: the data types whose ranges are stated of a value of it,
        #: and those values by id (#1731, ``ContractVerifier._note_ranges``).
        self.range_types: dict[int, dict[str, Type]] = {}
        self.range_values: dict[int, dict[int, RangedValue]] = {}
        #: The values a call's argument was followed through to the ranges
        #: it earns, by id, type and whether they were asked of it
        #: (``ContractVerifier._earn_ranges``), each held beside its id.
        self.range_earned: dict[tuple[int, str, bool], z3.ExprRef] = {}
        #: The elements an array literal was written with, by the id of the
        #: constant that stands for it, held beside its id: the axioms that
        #: relate the two are not read back out of the solver.
        self.literal_elements: dict[
            int, tuple[z3.ExprRef, tuple[z3.ExprRef, ...]]] = {}
        #: The function's parameters, each constant with its declared type
        #: (#1928): a call's guard also omits what the caller's premise
        #: states of a component of one, read off the parameter's type.
        #: Recorded and cleared with :attr:`standing_premises`.
        self.standing_parameters: tuple[tuple[z3.ExprRef, Type], ...] = ()
        self._call_violations: list[CallViolation] = []
        # #1696: the stand-ins this function's model holds, one per node the
        # translation has no term for (`_stand_in`), keyed by the node's
        # identity, what it reads (`_reads_digest`) and its sort, so every
        # pass over the node sees one term.  The names given out are counted
        # per spelling (`_named`), so a second key at one span takes a suffix
        # rather than the first key's constant; a call's result and a
        # literal's constant are named through the same table.
        # Each is held with every point its type's facts are stated at.
        self._stand_ins: dict[
            tuple[Any, ...], tuple[z3.ExprRef, list[Point]]] = {}
        self._names: dict[str, dict[Any, str]] = {}
        #: The call whose contract is being read, set by
        #: :meth:`_callee_contract_scope` alone; None while the function
        #: reads its own contract or its body (#2097).
        self._contract_call: CallKey | None = None
        #: Every term a key names by its id, held beside the id: Z3 gives a
        #: collected term's id to a later one, which would then answer to
        #: the first one's key (:meth:`_key_id`, #2097).
        self._key_terms: dict[int, z3.ExprRef] = {}
        #: The ast ids of the terms a refutation may not rest on (#1696, R4),
        #: each with its kind: every stand-in, a call result or literal built
        #: on one, and a declared value whose refinement holds one
        #: (`declared_facts`).  `_taint` writes it.
        self._tainted_ids: dict[int, Weak] = {}
        #: The text of each string term whose value is known, by the term's
        #: id (`_key_id` holds the term): a literal's, and a known call's.
        #: Read here, not back out of the solver, which spells a string one
        #: character at a time.
        self._known_texts: dict[int, str] = {}
        #: The stand-in of each pure built-in's call on known arguments, with
        #: the value the built-in returns, by the stand-in's id
        #: (`_known_call`, #509).
        self._known_values: dict[int, tuple[z3.ExprRef, z3.ExprRef]] = {}
        #: The ids of those a fact of the base context reads
        #: (`_note_known_in_base`).
        self._known_in_base: set[int] = set()
        # #2107: each pure callee's symbol and the calls read of it
        # (`_one_result`), by the callee and the sorts it is applied at.
        self._pure_calls: dict[Any, PureCalls] = {}
        #: Whether a query is being asked with no known value stated
        #: (`_values_withheld`).
        self._withholding = False
        #: The ids of those that have a term only because the value is known
        #: (`_known_call`): with it withheld, a query that reads one cannot
        #: be stated.
        self._known_only: set[int] = set()
        #: The conditions of the branches entered, innermost last
        #: (`branch`), and the function's `requires` (`note_required`): with
        #: the known values, what holds in every run (`_never_reached`).
        self._entered: list[z3.ExprRef] = []
        self._required: list[z3.ExprRef] = []
        #: What its type states of a value, by the id of its term, each fact
        #: by its own (`note_type_facts`), and whether no value meets each
        #: precondition asked about, by the id of the precondition
        #: (`_no_value_meets`).  Each holds the term the id is of.
        self._facts_of_type: dict[
            int, tuple[z3.ExprRef, dict[int, z3.ExprRef]]] = {}
        self._unmeetable: dict[int, tuple[z3.ExprRef, bool]] = {}
        #: Whether the function holds an `assume` (`note_assumed`).
        self._holds_an_assume = False
        #: The ast ids of the path conditions that are BRANCH premises: an
        #: `if`'s condition, a `match` arm's pattern and the earlier arms'
        #: negations, a short-circuit operand's premise (:meth:`branch`).
        #: An obligation under one of these runs only where the premise
        #: says, so a premise that reads a stand-in is a place a refutation
        #: rests (R4); a fact the verifier pushes beside them — a
        #: top-level `assert`'s, checked at run time — is not.
        self._branch_premise_ids: set[int] = set()
        #: The joins and calls, by identity, that no run gets past though the
        #: type does not say so (`_completed` and `_call_never_returns`
        #: decide, `_never_returns` reads).
        self._no_run_past: set[int] = set()
        #: The joins and calls of which nothing is stated: it would leave the
        #: function no run, by itself or with what is known of a built-in's
        #: call (`_would_contradict`, `_completed`).
        self._not_stated: set[int] = set()
        #: Whether a query is made at the exit of the node under translation,
        #: with the facts held there (`_leaves_no_run`).
        self._at_exit = False
        #: What is true of the run a refutation names and is told to no
        #: proof: every branch condition nothing states (`stated`), each true
        #: where the run enters its branch, and the range of every `Byte`
        #: (`_note_byte`).  `_attempt_refutation` reads them.
        self._unstated: list[z3.BoolRef] = []
        #: The ids of the terms whose range is among them.
        self._byte_ids: set[int] = set()
        #: The terms behind both id sets, held so that Z3 cannot collect
        #: one and give its id to a later term (CodeRabbit, PR #1833).
        self._id_holders: list[z3.ExprRef] = []
        # True once any such term entered this function's model: the cheap
        # gate `_check_refutation` asks before it walks a query's terms.
        self._opaque_tainted = False
        # #1978: whether a `Float64` `%` was stated through `vera_f64_rem`,
        # whose refutations `refined_check` checks.  Per function.
        self._float_rem_used = False
        # #882: call sites whose precondition obligation cannot be checked
        # statically (untranslatable ADT-argument, etc.) — demoted to a loud
        # Tier-3 by the verifier rather than silently dropped.
        self._call_demotions: list[CallDemotion] = []
        # #1480: discharged checks for a callee whose check sits at the call
        # site (a built-in's declared domain) — see `CallDischarge`.
        #: The terms of the arguments of the call whose built-in clause is
        #: being translated, by argument node (`_translate_clause`).
        self._clause_arguments: dict[int, z3.ExprRef | None] = {}
        self._call_discharges: list[CallDischarge] = []
        self._fresh_counter: int = 0
        # Path conditions accumulated from if/match branches so that
        # call-site precondition checks can see which branch is active.
        self._path_conditions: list[z3.ExprRef] = []
        # #1706: while a call's callee contract is translated, the facts the
        # call's arguments owe the callee's parameters, one entry per call
        # being modelled (a call inside a callee's `ensures` nests).  Every
        # fact the translation assumes about the call is assumed under them
        # (`_guard_fact`), so an obligation over an
        # argument cannot be discharged by the facts of the call it feeds.
        # Empty outside a call's translation, where nothing reads it.
        self._call_bindings: list[z3.ExprRef] = []
        # #1928: the one decision of which import a query sees.  A call's
        # binding holds what its arguments' types state of a value by
        # representation or by construction (ranges, a `Nat`'s `>= 0` inside
        # the type; never a refinement) under this constant (`_call_binding`), and
        # every query fixes it (`_premises`, from the *in_range* each query
        # passes): true for a query asking what a type states of a value
        # (`check_valid`'s *in_range*: an `int_overflow`, `nat_sub` or
        # `nat_bind` row's), false for every other.  One translation of the
        # call, one import, two guards.
        self._range_premise = z3.Bool(
            "$call_range_premise",  # pragma: no mutate — equivalent: the constant is read only through this attribute, so its name (or z3's own) changes no query; measured (full digest SAME)
        )
        # #1363: declared-type facts whose OWN obligation resolved
        # not-proved-not-guarded.  Held apart from the solver rather than
        # asserted into it, so a goal is first asked WITHOUT them: anything
        # that needs one is provable only from something this run admitted it
        # could not establish, which is a Tier-3 truth and not a Tier-1 proof.
        self._tainted_facts: list[tuple[z3.ExprRef, Point]] = []
        # #1897: the values a narrowing in this function gave a type whose
        # refinements below its head their own type does not state (the
        # verifier's `_narrowing_hook` records them as they translate).  A
        # fact read off such a value's declared type is published by the
        # narrowing's own obligation, so it is withheld like a disclosed
        # producer's (`ContractVerifier._established_facts`), and each fact
        # withheld for one is keyed here, by the fact's id, to the narrowed
        # values it rests on: the narrowing's own query never reads it
        # (`check_valid`'s *own*).
        self._narrowed_terms: list[z3.ExprRef] = []
        self._narrowed_ids: set[int] = set()
        # The narrowed values some unchecked narrowing row gave their type:
        # a fact over one is established only by that row's own proof.
        self._unestablished_ids: set[int] = set()
        # Each noted id to the narrowed ids it was made from (its lineage):
        # a term made from a narrowed value (an array literal holding it, a
        # `handle`'s stand-in whose leaves are it) holds that value by no
        # occurrence, so its facts are that narrowing's own by this link.
        self._narrowed_parents: dict[int, set[int]] = {}
        # The facts read off a type only checked narrowings gave the value:
        # established, so every query reads them but the narrowing's own.
        self._narrowed_facts: list[
            tuple[z3.ExprRef, frozenset[int], Point]] = []
        # Each walked term's id to the term and the narrowed ids under it
        # (`narrowed_ids_in`).
        self._narrowed_below: dict[int, tuple[Any, frozenset[int]]] = {}
        self._withheld_owners: dict[int, frozenset[int]] = {}
        self._own_excluded: frozenset[int] = frozenset()
        self._narrowing_hook: Any = None
        # #1480 review: what a placeholder's binder guarantees about it.  A
        # refined binder whose value does not translate is bound to a fresh
        # value, and codegen's §2.6.5 guard at the bind establishes the
        # binder's predicate before anything in its scope runs.  Each entry
        # pairs that value with the predicate over it, and a refutation reads
        # the predicate wherever the value occurs (`_check_refutation`).
        self._value_facts: list[tuple[z3.ExprRef, z3.ExprRef, Point]] = []
        # #1480 review: each guarded arm binder's fresh value, paired with the
        # projection it stands for (`record_guarded_value`).  An assumption
        # the solver holds is stated over the projections (`assume`), as it
        # is where no binder is fresh: a fresh value's fact reaches only a
        # query that reads it, so an assumption over the fresh value said
        # nothing about the projection — a callee's `ensures` and the
        # function's own `requires` lost what they state about a payload.
        self._guarded_values: list[tuple[z3.ExprRef, z3.ExprRef]] = []
        # Optional hook (injected by the verifier) answering whether a term
        # is, or embeds, a placeholder one of its walks bound for a `let`, a
        # destructure or a `match` binder whose value does not translate —
        # `ContractVerifier._contains_opaque_shadow`, which reads the live
        # `_opaque_shadows`.  Signature: (term) -> bool.  None when no
        # verifier is driving (pure-SMT tests).
        self._placeholder_hook: Any = None
        # #1406/#1407: the Z3 terms this function's DISCLOSED calls produced.
        # Disclosure is a property of the VALUE, not of the syntax that names
        # it: `let @T = mk(x); match @T.0 { … }` reaches the match as a slot
        # reference and a forwarding wrapper reaches it as a call to a
        # function carrying no obligation of its own, yet both hand the
        # caller the very value `mk` failed to establish.  Recording the term
        # lets the taint follow it through every binding, projection and
        # branch the SMT layer can see, without naming a single spelling.
        self._disclosed_terms: list[z3.ExprRef] = []
        # #1399 x #1406: the CITATION sites that came with each recorded term,
        # keyed by its Z3 ast id.  An imported disclosure names the module and
        # function the demotion should cite, and that name is known where the
        # value is PRODUCED, not where its facts are finally read — a
        # `let`-bound imported call is a slot reference by the time anything
        # asks.  Parking the site on the term is what lets the diagnostic
        # still name the culprit, and lets it name only the culprit: a site is
        # cited when the value carrying it is the one whose facts were
        # withheld, not merely because the function called something.
        self._disclosed_term_sites: dict[int, list[Any]] = {}
        # #2013: the refutations earlier passes of the disclosure fixpoint
        # found (`RefutationStore`), set by the verifier for a pass, None
        # outside one; and each premise's key, by its ast id, with the
        # premise held so the id is not reused while the key stands.
        self.refutations: RefutationStore | None = None
        self._premise_keys: dict[int, tuple[z3.ExprRef, bytes]] = {}
        # And the text of each declaration and sort a key reads, by id
        # (`_decl_text`, `_sort_text`), cleared with the keys.
        self._decl_texts: dict[int, tuple[z3.FuncDeclRef, str]] = {}
        self._sort_texts: dict[int, tuple[z3.SortRef, str]] = {}
        # Optional hook (injected by the verifier) answering whether a CALL
        # node targets a function this run disclosed — the verifier owns that
        # resolution (bare vs module-qualified, local shadows, and the
        # imported module's manifest), so this layer asks rather than
        # re-deriving it.  Signature: (call_node) -> (bool, [site, ...]);
        # the sites are the imported disclosures behind a True, handed over
        # for the term rather than left on the verifier's live list.
        # None when no verifier is driving (pure-SMT tests).
        self._disclosed_call_hook: Any = None
        # Optional hook (injected by the verifier) returning, for a call to a
        # user function, the facts each argument owes the callee's parameter
        # (#1706): what the callee's own proof assumed of that parameter,
        # stated over the argument's term.  The verifier owns the formal's
        # resolution (a refinement, a `@Nat`, a refinement nested in the
        # type), which its binding-obligation walk reads too.  Signature:
        # (call_node, callee_info, [term or None per argument], smt) ->
        # ([z3 fact], [z3 range fact]).  None when no verifier is driving
        # (pure-SMT tests).
        self._call_binding_hook: Any = None
        # Optional hook (injected by the verifier) told of each construction
        # the program writes, so that the ranges its type states can be read
        # of it (#1731, ``ContractVerifier._read_ranges``).  Signature
        # (smt, type, term).  None when no verifier is driving.
        self._construction_hook: Any = None
        # Optional hook (injected by the verifier) returning what a call's
        # declared return type says about its result beyond its head
        # refinement (#1706): the refinements written INSIDE it, an
        # `Option<PosInt>` payload, which the callee's return position was
        # obligated to establish as it was the head.  Through the verifier's
        # disclosure gate, which withholds them where the callee's own
        # obligation for them was disclosed.  Signature: (callee_info,
        # call_node, result_z3, smt) -> [z3 fact].  None when no verifier is
        # driving (pure-SMT tests).
        self._call_result_facts_hook: Any = None
        # Optional hook (injected by the verifier) that notes a call's fresh
        # result where an unchecked narrowing may have made it (#1897),
        # asked before the callee's facts about the result are read, which
        # follow that note.  Signature: (call_node, result_z3, smt) -> None.
        # None when no verifier is driving (pure-SMT tests).
        self._call_result_note_hook: Any = None
        # Optional hook (injected by the verifier) told when a callee's fact
        # about a call's result is withheld for the unchecked narrowings
        # the result is made from (#1897), so the demotion it may cause
        # names that narrowing as its reason, as a type fact the verifier
        # withholds does.  Signature: () -> None.  None when no verifier is
        # driving (pure-SMT tests).
        self._narrowed_withheld_hook: Any = None
        # #1925, #2074: each fact learned while a body is translated holds
        # from the point in evaluation order at which the compiled code
        # learns it to the last point that code can only reach having learned
        # it, and a query enables only the facts that hold at its own point
        # (`Point`, `_enabled`).
        # `_point_order` maps each node of the body by identity to its place
        # (`evaluation_order`); `_node_stack` holds the
        # ordered nodes under translation, innermost last; `_trackers` holds
        # one tracker literal per stamp, each fact asserted behind its own
        # (`assume`); a fact a query adds from a list rather than the base
        # context (the narrowed, the withheld and the values' facts) carries
        # its stamp in its entry, and `_latest_held` holds the latest point
        # each narrowed or withheld fact was learned at, keyed by the fact's
        # id beside the fact itself, so the id cannot be freed and reused
        # while the record stands (`_held_stamp`);
        # `_row_limit` is the point a walked row's queries are made at
        # (`at_row`); `_stamp_override` is the stamp of a fact learned by
        # code that is not translating the node it holds from (`stamped_at`).
        # `_expanding` counts the nodes outside the order under translation
        # inside an ordered one (a callee's contract, expanded at its call),
        # and `_at_run` is set while a call's precondition is checked at its
        # run point (`at_run_point`): a query an expansion makes outside a
        # precondition check is made after its call (`_query_limit`).
        self._point_order: dict[int, Span] | None = None
        self._node_stack: list[int] = []
        self._trackers: dict[Point, z3.BoolRef] = {}
        self._latest_held: dict[int, tuple[z3.ExprRef, int]] = {}
        self._row_limit: tuple[Point, bool] | None = None
        self._stamp_override: Point | None = None
        self._expanding = 0
        self._at_run = False
        # #1814: what a type states of a value at every position the head
        # and nested-refinement facts do not reach (an `Int`'s range, a
        # `Nat` component, an `Array` element, a recursive position), as
        # the verifier reads it (`ContractVerifier._type_invariant`).
        # Signature: (smt, type, term) -> list of facts.  None when no
        # verifier is driving.
        self._type_invariant_hook: Any = None  # pragma: no mutate — equivalent: the hook is read unset only in a context no verifier drives, the tester's, which translates `requires` alone and refuses one holding a destructure before a typed stand-in is minted (E701, #1229); measured (0 unset reads over 325 `vera test` runs)
        # #1928: the ranges alone of that walk (an `Int`'s i64 range, a
        # `Nat`'s), which hold of a value by representation whatever row
        # produced it.  Signature: (smt, type, term) -> list of facts.
        self._type_ranges_hook: Any = None  # pragma: no mutate — equivalent: the hook is read unset only in a context no verifier drives, the tester's, which translates `requires` alone and refuses one holding a destructure before a typed stand-in is minted (E701, #1229); measured (0 unset reads over 325 `vera test` runs)
        # #1928: whether a row that produces the value of a node has no
        # check (`ContractVerifier._produces_unchecked`), asked through the
        # obligation table.  Signature: (node) -> bool.  None when no
        # verifier is driving.
        self._unchecked_producer_hook: Any = None
        # Optional hook (injected by the verifier) returning the source-type
        # facts a constructor pattern's refined / @Nat sub-pattern bindings
        # carry, so a match arm body's call PRECONDITIONS see them (CR
        # PR-review).  Signature: (scrutinee_ast, scrutinee_z3, pattern, smt)
        # -> list[z3 fact].  None when no verifier is driving (pure-SMT tests).
        self._subpattern_fact_hook: Any = None
        # Optional hook (injected by the verifier) returning what a
        # destructure's binders of a recursive data type read of the level
        # their type states (#1930).  Signature: (value_ast, value_z3,
        # constructor index, smt) -> list[z3 fact].  None when no verifier
        # is driving.
        self._destructure_reading_hook: Any = None
        # Optional hook (injected by the verifier) returning the fresh values
        # a `match` arm binds its guarded refined binders to, keyed by the id
        # of the value each would otherwise receive, with each one's fact
        # recorded (`ContractVerifier._guarded_binder_values`, #1480 review).
        # Signature: (scrutinee_ast, scrutinee_z3, pattern, smt, taken) ->
        # dict[int, z3 term], *taken* being the conditions the arm's bind
        # runs under.  None when no verifier is driving (pure-SMT tests).
        self._guarded_binder_hook: Any = None
        # Optional hook (injected by the verifier) returning the checker's
        # recorded (instance-substituted) semantic ``Type`` for an expression
        # — the #747 side-table, via ``ContractVerifier._resolved_type_of``:
        # the sort of an opaque stand-in.  Signature: (expr_ast) -> Type |
        # None.  None when no verifier is driving.
        self._recorded_type_hook: Any = None
        # Optional hook (injected by the verifier) returning the type a
        # construction is modelled at, the type the checker gave it
        # (``ContractVerifier._constructed_type_of``, #1525), whose sort is
        # the construction's.  Signature: (expr_ast) -> Type | None.  None
        # when no verifier is driving: then no construction has a term.
        self._constructed_type_hook: Any = None
        # ADT support
        self._adt_registry: dict[str, AdtInfo] = {}
        self._adt_registry_version = 0
        self._regularity: tuple[int, RegularityIndex] | None = None
        # #1430: length symbols whose `>= 0` axiom is asserted in the CURRENT
        # base context.  Not derivable from `_length_fns` membership, which
        # `reset()` re-seeds rather than clears.
        self._length_axioms_asserted: set[z3.SortRef] = set()
        # The rank functions `get_rank_fn` mints, by datatype sort.  Cleared
        # on reset, as their axioms are.
        self._rank_fns: dict[z3.SortRef, z3.FuncDeclRef] = {}
        # #1457: every quantified axiom asserted into the CURRENT base
        # context, keyed by the quantifier's AST id, with the regime the
        # premise screen may handle it under.  Written only by
        # `register_axiom`, the one assembly point for asserting a quantified
        # axiom, so an axiom reaching the solver without a tag is a bug the
        # roster cell catches rather than a silently foreign premise.
        self._quantified_axioms: dict[int, QuantifiedAxiom] = {}
        # #1430 stage 2: minted `refines_<key>` predicates.  Axiom-free, so
        # no reset discipline: the cache is identity only.
        self._refines_fns: dict[tuple[str, z3.SortRef], z3.FuncDeclRef] = {}
        # #1430: minted carrier projections (`map_values_<sort>` and its
        # siblings), keyed by projection, carrier sort and element sort.
        # Cleared on reset beside `_index_fns`, whose Array sorts they range
        # over.
        self._projection_fns: dict[
            tuple[str, z3.SortRef, z3.SortRef], z3.FuncDeclRef] = {}
        # ctor-owner-exempt: declares the SMT ADT registry, which is
        # namespace-flat by design
        self._ctor_to_adt: dict[str, str] = {}  # ctor name → ADT name
        # Every sort minted, by `_cache_key(kind, name)`: `(DATA,
        # "List<Int>")`, `(ARRAY, "Array_Int")`, `(COLLECTION, "Map<Int,Int>")`.
        self._z3_sorts: dict[tuple[SortKind, str], z3.SortRef] = {}

    # -----------------------------------------------------------------
    # Variable management
    # -----------------------------------------------------------------

    def declare_int(self, name: str) -> z3.ArithRef:
        """Declare a Z3 integer variable."""
        v = z3.Int(name)
        self._vars[name] = v
        return v

    def declare_bool(self, name: str) -> z3.BoolRef:
        """Declare a Z3 boolean variable."""
        v = z3.Bool(name)
        self._vars[name] = v
        return v

    def declare_nat(self, name: str) -> z3.ArithRef:
        """Declare a Z3 integer variable holding a `@Nat`: the non-negative
        half of the i64 a `@Nat` is (spec §2.2), `0 .. 2^63 - 1`."""
        v = z3.Int(name)
        self._vars[name] = v
        # #1925: stamped at the point the value is made, the node under
        # translation, from which the value has its type (`assume`).
        self.assume(v >= 0, of_type=v)
        self.assume(v <= _NAT_MAX, of_type=v)
        return v

    def declare_string(self, name: str) -> z3.SeqRef:
        """Declare a Z3 string variable (sequence sort)."""
        v = z3.String(name)
        self._vars[name] = v
        return v

    def declare_float64(self, name: str) -> z3.FPRef:
        """Declare a Z3 FloatingPoint variable (IEEE-754 binary64, #797)."""
        v = z3.FP(name, _FLOAT64_SORT)
        self._vars[name] = v
        return v

    # -----------------------------------------------------------------
    # Array support (#667 — IndexExpr / ArrayLit / Float64 contract
    # predicates).  Pre-#667 `Array<T>` parameters fell through to
    # `declare_int` and the Array-element/Index/Lit constructs in
    # contracts returned None from `translate_expr`, dropping every
    # affected predicate to Tier 3 (runtime check).  The model here
    # is the same uninterpreted-function shape the existing `length`
    # function uses: an `Array<T>` slot is a constant of a fresh
    # `Array_<elt>` uninterpreted sort; `arr[i]` is `index_<elt>(arr,
    # i)`.  Sound but partial — the verifier can prove relational
    # facts ("if `i < length(arr)` and `arr[i] > 0` then ...") but
    # not anything that requires knowing element structure (e.g.
    # "for all valid i, arr[i] > 0").  Quantified contracts are
    # tracked separately as part of #427 (Tier 2 verification).
    # -----------------------------------------------------------------

    def _get_array_sort(self, element_sort: z3.SortRef) -> z3.SortRef:
        """Get-or-create an uninterpreted ``Array_<elt>`` sort
        keyed by the element sort's string name, recorded as an array
        sort of that element (``_minted``)."""
        name = f"Array_{element_sort}"
        key = _cache_key(SortKind.ARRAY, name)
        if key in self._z3_sorts:
            return self._z3_sorts[key]
        sort = z3.DeclareSort(name)
        self._z3_sorts[key] = sort
        self._minted[sort] = MintedSort(SortKind.ARRAY, (element_sort,))
        return sort

    def sort_kind(self, sort: z3.SortRef) -> SortKind | None:
        """What *sort* models, if this context minted it: the one place a
        sort's kind is read, from the record made when it was minted."""
        minted = self._minted.get(sort)
        return None if minted is None else minted.kind

    def _get_index_fn(
        self, array_sort: z3.SortRef, element_sort: z3.SortRef,
    ) -> z3.FuncDeclRef:
        """Get-or-create the uninterpreted ``index_<sort>(arr, idx)
        → elt`` function for the given (array, element) pair."""
        fn = self._index_fns.get(array_sort)
        if fn is None:
            fn = z3.Function(
                f"index_{array_sort}", array_sort, z3.IntSort(), element_sort,
            )
            self._index_fns[array_sort] = fn
        return fn

    def refines_predicate(
        self, type_key: str, sort: z3.SortRef,
    ) -> z3.FuncDeclRef:
        """``(predicate, is_new)`` for "this value satisfies the nested
        refinements of *type_key*" (#1430, stage 2).

        Keyed on the caller's structural type key, which includes the
        refinement PREDICATE, never on ``_adt_sort_key``: that key maps a
        refinement to its carrier on purpose — the sort is the carrier and the
        predicate is discharged elsewhere — so `Option<{ @Int | @Int.0 > 0 }>`
        and `Option<{ @Int | @Int.0 < 0 }>` collapse onto one sort.  A
        predicate sharing that key would let a value satisfying one refinement
        discharge an obligation stated with the opposite one, by identity
        (PR #1447 design review, concern 9).

        The symbol carries no axioms of its own: its definition (#1930) is
        stated by the verifier as ground instances at the terms a program
        names, a binder's reading and a construction's earning, each a fact
        or a premise of the context that states it, so nothing is lost when
        ``reset()`` drops the base context and the cache needs no reset
        discipline: the symbol is pure identity, and identity is exactly what
        must stay stable for a goal and its source fact to meet.
        """
        digest = hashlib.sha256(type_key.encode("utf-8")).hexdigest()[:16]
        name = f"refines_{digest}"
        key = (name, sort)
        fn = self._refines_fns.get(key)
        if fn is None:
            fn = z3.Function(name, sort, z3.BoolSort())
            self._refines_fns[key] = fn
        return fn

    # -----------------------------------------------------------------
    # Carrier projections (#1430)
    # -----------------------------------------------------------------
    # Every container whose ELEMENTS can carry a refinement projects to an
    # array of those elements (:py:mod:`vera.carriers`): an `Array` is the
    # identity, and `Map` / `Set` project through `map_keys` / `map_values` /
    # `set_to_array`, each a real built-in and, in the backend, a host import
    # returning an array's `(ptr, len)` pair.  So one uninterpreted projection
    # symbol per (carrier sort, projection) turns EVERY element-level goal
    # into the bounded index quantifier this module already models for
    # arrays, rather than giving each container a relation and axioms of its
    # own — which is the shape #1430 is an instance of.
    #
    # The projections carry no axioms whatsoever.  An element goal over one
    # is therefore provable only by congruence with a term whose facts were
    # asserted — the forwarding case, where a parameter's assumed element
    # fact and the argument's obligation name the same symbol — and
    # unprovable otherwise.  That is the whole soundness argument, and it
    # claims nothing about `Map` semantics: `map_values_M` is SOME function
    # from maps to arrays, and nothing here concludes which one.

    def type_is_regular(self, ty: Type | None) -> bool:
        """Whether a walk through *ty*'s constructor fields has a fixed point.

        The same derivation :py:meth:`_collect_adt_group` asks before
        modelling a datatype (#1429), exposed for the verifier's TYPE walks —
        which recurse through the same fields and terminate on the same rule.

        A walk keyed on the INSTANTIATED type (`Nest<Int>`, then
        `Nest<Option<Int>>`, then `Nest<Option<Option<Int>>>`, …) has no fixed
        point for a NON-REGULAR declaration: every level's key is new, so a
        `seen` set never closes and the recursion does not return.  Keying on
        the ADT's NAME instead would terminate and be wrong — `Option` occurs
        at two depths in ordinary regular types, and stopping there would drop
        facts silently.  So the walk declines by the RULE, exactly as the sort
        construction does, rather than by a bound on how far it may go.

        Every name mentioned anywhere in the type is asked, not just the head:
        an `Array<Nest<Int>>` element descends into `Nest` all the same.  A
        name this context has no declaration for is regular by default — it is
        a built-in carrier or an import, and neither recurses through fields
        here.
        """
        if ty is None:
            return True
        names: set[str] = set()
        adt_names_in(strip_refinements(ty), names)
        declared = [n for n in names if n in self._adt_registry]
        if not declared:
            return True
        index = self._regularity_index()
        return all(index.is_regular(n) for n in declared)

    def carrier_elements(
        self, term: z3.ExprRef, projection: str | None, element_ty: Type,
    ) -> tuple[
        z3.ExprRef, z3.FuncDeclRef, z3.FuncDeclRef, z3.SortRef,
    ] | None:
        """``(sequence, index_fn, length_fn, element_sort)`` for one element
        position of *term* — THE seam every element-level fact goes through.

        *projection* None means the term already IS the sequence (an
        ``Array``); otherwise the named built-in's uninterpreted symbol is
        applied first and the array observers are taken on its result.  Either
        way the caller receives the same four things and states the same
        quantifier, which is what makes an element fact over a ``Map`` value
        identical in shape to one over an ``Array``.

        The observers handed back are the ones this module already uses for
        array literals and for ``arr[i]``.  Returning the same ``index_``
        symbol that :py:meth:`_translate_index_expr` produces is the whole
        point: a fact stated over it is one an ordinary indexing read can
        discharge, not a symbol only literals ever touch.

        None when the term is not in a carrier sort — the fallback paths that
        model a container as a plain Int reach here too, and there is nothing
        to project in one — or when the element type has no Z3 sort.
        """
        try:
            sort = term.sort()
        except (AttributeError, z3.Z3Exception):  # pragma: no cover
            return None
        if projection is None:
            sequence = term
            element_sort = self._get_element_sort_for_array(sort)
            if element_sort is None:
                return None
        else:
            # A projection is taken only of a term in a carrier sort THIS
            # context minted.  A `Map` or `Set` that fell through to
            # `declare_int` is an unconstrained integer, and projecting one
            # would mint `map_values_Int` — a symbol with no carrier behind
            # it, shared by every such fallback whose element sorts happen to
            # agree, so a fact about one map's values could meet a goal about
            # another's (CodeRabbit, PR #1447).  Declining leaves the
            # obligation honestly unstated.
            if self.sort_kind(sort) is not SortKind.COLLECTION:
                return None
            element_sort = self._vera_type_to_z3_sort(element_ty)
            if element_sort is None:
                return None
            sequence = self._get_projection_fn(
                sort, projection, element_sort)(term)
        seq_sort = sequence.sort()
        return (
            sequence,
            self._get_index_fn(seq_sort, element_sort),
            self._get_length_fn(seq_sort),
            element_sort,
        )

    def _get_projection_fn(
        self, coll_sort: z3.SortRef, projection: str, element_sort: z3.SortRef,
    ) -> z3.FuncDeclRef:
        """Get-or-create ``<projection>_<coll_sort>(c) -> Array_<elt>``.

        Keyed on the projection AND the carrier sort, so a map's keys and its
        values stay different symbols even where their element sorts coincide
        (``Map<String, String>``) — one symbol would conflate two sequences
        and let a fact about the keys discharge a goal about the values.
        """
        # Keyed on the element sort as well as the projection and the
        # carrier: one carrier sort can be asked for two different element
        # sorts through an alias or a refinement chain, and a cached symbol
        # of the wrong range is a sort error waiting for the second caller
        # (CodeRabbit, PR #1447).
        key = (projection, coll_sort, element_sort)
        fn = self._projection_fns.get(key)
        if fn is None:
            fn = z3.Function(
                f"{projection}_{coll_sort}->{element_sort}", coll_sort,
                self._get_array_sort(element_sort))
            self._projection_fns[key] = fn
        return fn

    def collection_sort_name(
        self, kind: str, element_sorts: tuple[z3.SortRef, ...],
    ) -> str:
        """The carrier sort's name — ``Map<k,v>`` / ``Set<v>``.

        Named from the element SORTS, exactly as ``Array_<elt>`` is, so a
        refinement and its base share one carrier: the sort is the carrier set
        and the predicate is discharged separately.

        Written the way the TYPE is written, with angle brackets and a comma,
        because an underscore is a character a Vera identifier may contain and
        joining on one is not injective: ``Map<Int, Map_Int_Int>`` and
        ``Map<Int, Map<Int, Int>>`` both render ``Map_Int_Map_Int_Int``, so
        two different carriers would share one sort and a fact about either
        could meet a goal about the other.  A user ADT may be called
        ``Map_Int_Int``, so this is reachable rather than theoretical
        (CodeRabbit, PR #1447).  Neither ``<``, ``>`` nor ``,``
        can occur in an identifier, so the rendering is injective over the
        sorts this layer mints.
        """
        if len(element_sorts) == 1:
            return f"{kind}<{element_sorts[0]}>"
        return f"{kind}<{','.join(str(s) for s in element_sorts)}>"

    def _get_collection_sort(
        self, kind: str, element_sorts: tuple[z3.SortRef, ...],
    ) -> z3.SortRef:
        """Get-or-create the uninterpreted carrier sort of a *kind*
        (``Map`` or ``Set``) of *element_sorts*, recorded as a collection
        sort (``_minted``).  A projection is taken only of a term in one of
        these: the fallback `declare_int` shape is not a carrier, and
        projecting it would mint a symbol with nothing behind it."""
        name = self.collection_sort_name(kind, element_sorts)
        key = _cache_key(SortKind.COLLECTION, name)
        cached = self._z3_sorts.get(key)
        if cached is not None:
            return cached
        sort = z3.DeclareSort(name)
        self._z3_sorts[key] = sort
        self._minted[sort] = MintedSort(SortKind.COLLECTION, element_sorts)
        return sort

    def declare_collection_var(
        self, name: str, kind: str, element_sorts: tuple[z3.SortRef, ...],
    ) -> z3.ExprRef:
        """Declare a ``Map``/``Set``-typed constant in its carrier sort.

        Before this a ``Map`` or ``Set`` slot reached no sort branch at all
        and fell through to :py:meth:`declare_int` — an unconstrained integer,
        with no elements to quantify over, which is why an element refinement
        on one could only ever be disclosed (#1430).
        """
        sort = self._get_collection_sort(kind, element_sorts)
        var = z3.Const(name, sort)
        self._vars[name] = var
        return var

    def declare_array_var(
        self, name: str, element_sort: z3.SortRef,
    ) -> z3.ExprRef:
        """Declare an Array-typed Z3 constant.  The constant lives
        in the ``Array_<elt>`` uninterpreted sort created by
        ``_get_array_sort``; this matches the rest of the SMT
        layer's pattern of opaque carrier sorts + uninterpreted
        observer functions (length, index)."""
        array_sort = self._get_array_sort(element_sort)
        v = z3.Const(name, array_sort)
        self._vars[name] = v
        return v

    def declare_input(self, name: str, var: z3.ExprRef, ty: Type) -> None:
        """Record *var*, declared under *name*, as an input of type *ty*: a
        parameter of the function this context verifies, or the binder of
        the refinement predicate it checks.  A counterexample lists exactly
        these (#1871)."""
        self._inputs.append((name, var, ty))

    def set_result_var(
        self, var: z3.ExprRef | None, *, known: bool = False,
    ) -> None:
        """Set the term `@T.result` references read, which is *known* where
        the expression it is bound to is a known form."""
        self._result_var = var
        self._result_known = known

    def get_var(self, name: str) -> z3.ExprRef | None:
        """Look up a declared variable by name."""
        return self._vars.get(name)

    def _fresh_name(self, prefix: str) -> str:
        """Generate a unique Z3 variable name."""
        self._fresh_counter += 1
        return f"_call_{prefix}_{self._fresh_counter}"

    def drain_call_violations(self) -> list[CallViolation]:
        """Return accumulated call-site violations and clear the list."""
        violations = list(self._call_violations)
        self._call_violations.clear()
        return violations

    def drain_call_demotions(self) -> list[CallDemotion]:
        """Return accumulated call-site Tier-3 demotions and clear the list
        (#882)."""
        demotions = list(self._call_demotions)
        self._call_demotions.clear()
        return demotions

    def drain_call_discharges(self) -> list[CallDischarge]:
        """Return the discharged call-site checks recorded since the last
        drain, and clear the list (#1480).

        A site that ALSO has a violation or a demotion pending is left out:
        the same call is translated by more than one walk, and the record a
        site keeps is its worst outcome, never a discharge beside a failure.
        """
        failed = [
            *(v.call_node for v in self._call_violations),
            *(d.call_node for d in self._call_demotions),
        ]
        kept = [
            ok for ok in self._call_discharges
            if not any(_same_call_site(ok.call_node, n) for n in failed)
        ]
        self._call_discharges.clear()
        return kept

    @contextlib.contextmanager
    def call_outcomes_discarded(self) -> Iterator[None]:
        """Translate without keeping a call-site outcome (#1480).

        For a translation that re-reads code another walk has already
        obligated under the right facts: the recursive-call walk re-reads a
        function's body to find its calls, and the arguments of a tail call
        it found.  Whatever it finds at a call is a repeat, so every
        violation, demotion and discharge recorded inside the block is
        dropped on exit.  Outcomes already pending when the block is entered
        are kept.
        """
        marks = (len(self._call_violations), len(self._call_demotions),
                 len(self._call_discharges))
        try:
            yield
        finally:
            del self._call_violations[marks[0]:]
            del self._call_demotions[marks[1]:]
            del self._call_discharges[marks[2]:]

    @contextlib.contextmanager
    def branch(self, condition: z3.ExprRef | None) -> Iterator[None]:
        """Enter code a run can skip, a branch of an `if`, an arm of a
        `match` or the right operand of `&&`, `||` or `==>`: *condition*, when
        a run enters it, is a path condition for the block.

        The one way in, for the translation and for every walk the verifier
        makes, because `_path_conditions` is the one record of where a fact
        learned below holds (`_guard_fact`): a branch entered another way
        gives what it learns to the code beside it and after it (#2072).  So
        None, a condition with no term, holds one nothing states
        (`stated`) and never holds nothing.

        A branch premise is one a refutation rests on where it reads a
        stand-in (#1696, R4; `_branch_premise_ids`).  What a block
        establishes for its own rest (an `assert`, a `let`'s predicate) is a
        path condition that is not one, and is no way into a branch."""
        condition = self.stated(condition)
        depth = len(self._path_conditions)
        self._path_conditions.append(condition)
        self._branch_premise_ids.add(condition.get_id())
        self._id_holders.append(condition)
        self._entered.append(condition)
        try:
            yield
        finally:
            self._entered.pop()
            del self._path_conditions[depth:]

    def stated(self, condition: z3.ExprRef | None) -> z3.ExprRef:
        """*condition*, or where it has no term a fresh Boolean that says
        the run enters the branch.

        Nothing states the Boolean's value, so inside the branch, where it
        is a premise, a goal is asked as it would be with none, and proved
        or refuted alike.  A fact learned there holds only where the Boolean
        does, which outside the branch nothing says, so it proves nothing
        there.  Nor may a refutation rest on the branch's not being entered:
        `_attempt_refutation` asks it with every one of these true.  A
        refinement's predicate that no proof is told is held under one for
        the same reason (`_type_facts`)."""
        if condition is not None:
            return condition
        self._fresh_counter += 1
        entered = z3.Bool(f"{_UNSTATED}{self._fresh_counter}")
        self._unstated.append(entered)
        return entered

    def side_conditions(
        self, condition: z3.ExprRef | None,
    ) -> tuple[z3.ExprRef, z3.ExprRef]:
        """When each side of an `if` runs, `then` first: *condition* and its
        negation.

        Where it has no term, each side has a `stated` condition of its own,
        since a refutation is asked with every side entered, and the negation
        of the first would say that `else` is not.  The second also holds
        wherever the first does not, since one side runs, so what both
        sides teach is proved after the `if`, as it is where the condition
        has a term."""
        if condition is not None:
            return condition, z3.Not(condition)
        then_runs = self.stated(None)
        return then_runs, z3.Or(self.stated(None), z3.Not(then_runs))

    def right_operand_condition(
        self, op: ast.BinOp, left: z3.ExprRef | None,
    ) -> z3.ExprRef:
        """When the right operand of `left op right` is evaluated, `op`
        being `&&`, `||` or `==>` (§4.6, #1501): where the left operand holds
        for `&&` and `==>`, and where it does not for `||`."""
        if left is None:
            return self.stated(None)
        return z3.Not(left) if op == ast.BinOp.OR else left

    def right_operand_condition_in(
        self, expr: ast.BinaryExpr, env: SlotEnv,
    ) -> z3.ExprRef:
        """:meth:`right_operand_condition` for a walk that descends *expr*'s
        operands itself.  The left operand is translated here only to state
        the condition: the walk's own descent of it obligates what it
        evaluates, so no call-site outcome of this translation is kept."""
        with self.call_outcomes_discarded():
            left = self.translate_expr(expr.left, env)
        return self.right_operand_condition(expr.op, left)

    def arm_condition(
        self, readings: Sequence[PatternCondition], index: int,
    ) -> z3.ExprRef:
        """When arm *index* of a `match` runs, its patterns read as
        *readings*, in order: its own pattern matches and no earlier one did,
        because the compiled `match` tries its arms in order.

        Only an exact earlier condition is negated: an inexact one holds of
        values its arm does not take, and its negation would leave out runs
        that reach this arm.  Where that, or this arm's own pattern, leaves
        something unsaid, the rest is stood for (`stated`) beside what is
        known: the known part alone holds on runs that take another arm."""
        own, earlier = readings[index], readings[:index]
        parts = [z3.Not(r.condition) for r in earlier
                 if r.exact and r.condition is not None]
        if own.condition is not None:
            parts.append(own.condition)
        if not own.exact or not all(r.exact for r in earlier):
            parts.append(self.stated(None))
        return parts[0] if len(parts) == 1 else z3.And(*parts)

    def _record_call_demotion(
        self,
        callee_info: Any,
        callee_name: str,
        call_node: ast.FnCall | ast.ModuleCall,
    ) -> None:
        """Record a Tier-3 demotion for an untranslatable call argument (#882).

        The representative precondition is the callee's first non-trivial
        ``requires`` — its expression text and the call-site span locate the
        obligation.  A guard on ``has_nontrivial_pre`` at the call site
        guarantees one exists.
        """
        contract = next(
            (
                c for c in callee_info.contracts
                if isinstance(c, ast.Requires)
                and not (isinstance(c.expr, ast.BoolLit) and c.expr.value)
            ),
            None,
        )
        if contract is None:  # pragma: no cover — guarded by has_nontrivial_pre
            return
        self._record_call_demotion_for(callee_name, call_node, contract)

    def _record_call_demotion_for(
        self,
        callee_name: str,
        call_node: CallNode,
        contract: ast.Requires,
        *,
        ended: bool = False,
    ) -> None:
        """Record one Tier-3 call-pre demotion, deduped by (precondition,
        call-site span) exactly like :class:`CallViolation` (#882).

        The same call site is translated more than once per function (the
        primitive-op / @Nat walkers re-translate RHSes and operands), so this
        keeps a single demotion per site regardless of how many passes visit
        it.  A demoted site must also not double-count as a violation, so the
        two lists share the same span key.
        """
        already = any(
            d.precondition is contract
            and (
                d.call_node.span == call_node.span
                if (
                    d.call_node.span is not None
                    and call_node.span is not None
                )
                else d.call_node is call_node
            )
            for d in self._call_demotions
        )
        if not already:
            self._call_demotions.append(CallDemotion(
                callee_name=callee_name,
                call_node=call_node,
                precondition=contract,
                ended=ended,
            ))

    # -----------------------------------------------------------------
    # ADT support
    # -----------------------------------------------------------------

    def register_adt(self, adt_info: AdtInfo) -> None:
        """Register an ADT definition for Z3 sort creation."""
        self._adt_registry[adt_info.name] = adt_info
        # #1429: the regularity index is a snapshot of the registry, so a new
        # declaration invalidates it.  A version counter rather than a size
        # comparison: this is the one site that writes the registry, so the
        # counter detects a same-name REPLACEMENT too, which a length check
        # could not.
        self._adt_registry_version += 1
        for ctor_name in adt_info.constructors:
            # ctor-owner-exempt: the SMT ADT registry is namespace-flat, and a
            # `ConstructorCall` carries no owner to qualify by — only the
            # NULLARY path is owner-first (#1436)
            self._ctor_to_adt[ctor_name] = adt_info.name

    def _regularity_index(self) -> RegularityIndex:
        """This context's regularity index, rebuilt only when the ADT
        registry has changed (#1429).

        Every sort request asks whether its root is regular.  Deriving that
        from scratch each time re-walked the whole declaration graph per
        request, which is where `vera check` went super-quadratic — 73 s on a
        thousand-declaration chain against 0.5 s before the rule existed
        (PR #1432 re-verification).
        """
        version = self._adt_registry_version
        cached = self._regularity
        if cached is None or cached[0] != version:
            index = RegularityIndex(self._adt_registry)
            self._regularity = (version, index)
            return index
        return cached[1]

    def declare_adt(
        self, name: str, ty: Type,
    ) -> z3.ExprRef | None:
        """Declare a Z3 constant of an ADT sort.

        Unwraps a refinement OVER an ADT base (`{ @Box | P }`) to its base
        sort, so a refined-ADT param/return is declared with the ADT sort
        rather than falling to ``declare_int`` (which would make a
        pattern-match / projection see an Int term — a false Tier-3 or a Z3
        sort failure; CR d338946).  Mirrors the array path's internal unwrap."""
        ty = strip_refinements(ty)
        z3_sort = self._vera_type_to_z3_sort(ty)
        if z3_sort is None:
            return None
        v = z3.Const(name, z3_sort)
        self._vars[name] = v
        return v

    def _vera_type_to_z3_sort(
        self,
        ty: Type,
        *,
        builders: dict[str, z3.Datatype] | None = None,
    ) -> z3.SortRef | None:
        """Map a Vera Type to a Z3 sort.

        Returns None for unsupported types (Unit, TypeVar, function types).
        String maps to z3.StringSort(); Float64 maps to z3.FPSort(11, 53) (#797).

        *builders* holds the in-progress ``z3.Datatype`` objects for every ADT
        instantiation currently being constructed together as one mutually-
        recursive group (#881).  A field whose type is one of those keys
        resolves to its builder — Z3 stitches the forward reference at
        ``CreateDatatypes`` time.  The self-recursive case (``Cons(Int, Self)``)
        is just the singleton-group instance of this; before #881 it was a
        dedicated ``self_ref_key``/``self_ref_dt`` pair that could not span two
        types, so a mutual pair (``A`` field ``B``, ``B`` field ``A``) recursed
        unboundedly into fresh sort creation and raised a raw ``RecursionError``
        on a check-green program.
        """
        # A refinement's Z3 SORT is its base's sort — the predicate
        # constrains values, not the carrier set, and is enforced separately
        # (as an assumption / obligation).  Unwrapped HERE, not only at the
        # `declare_adt` call site, so a refined type nested as a tuple
        # component or constructor field (`Tuple<PosInt, Int>`, `Box(PosInt)`)
        # resolves to its base sort instead of None — which would otherwise
        # fail the enclosing tuple / datatype sort creation and silently
        # degrade the whole structure to a weaker model (CR PR-review).
        # Through the shared helper, and through it in a CHAIN: a single
        # unwrap here disagreed with the sort key's loop on a refinement over
        # a refinement (#1431 review, F1).  Whatever the predicate states is
        # a fact over the value, not a property of the sort (#1696;
        # `strip_refinements` states the rule).
        ty = strip_refinements(ty)
        if isinstance(ty, PrimitiveType):
            if ty.name in ("Int", "Nat"):
                return z3.IntSort()
            if ty.name == "Bool":
                return z3.BoolSort()
            if ty.name == "String":
                return z3.StringSort()
            if ty.name == "Float64":
                return _FLOAT64_SORT
            return None
        if isinstance(ty, AdtType):
            key = _adt_sort_key(ty.name, ty.type_args)
            # In-progress member of the current mutually-recursive group:
            # hand back its builder so Z3 resolves the forward reference.
            if builders is not None and key in builders:
                return builders[key]
            return self._get_or_create_adt_sort(ty.name, ty.type_args)
        return None

    def _collect_adt_group(
        self, root_name: str, root_args: tuple[Type, ...],
    ) -> dict[str, list[tuple[str, tuple[Type, ...] | None]]] | None:
        """Collect every datatype instantiation reachable from the root via
        constructor-field types, skipping ones already cached (#881).

        This is the closure that must be handed to ``z3.CreateDatatypes`` as a
        single group so mutually-recursive datatypes (``A`` references ``B``,
        ``B`` references ``A``) are declared together.  Returns an insertion-
        ordered map ``key -> [(ctor_name, concrete_field_types), ...]``, or
        ``None`` if the root itself is not a registered ADT.  Each member's
        field types are already concrete (type params substituted), so
        construction can resolve them against the shared builder map directly.

        A ``Tuple`` instantiation whose components carry a back-reference to a
        group member (``data C { MkC(Tuple<C, Int>) }``, or a pair ``A``/``B``
        cross-referencing through a ``Tuple`` field) is itself a member of the
        group — modelled as a single-constructor ``Tuple`` datatype whose
        fields are its concrete components.  Building it *inside* the group
        rather than via a fresh ``_get_or_create_adt_sort`` call is what lets
        the back-reference stitch to the in-progress builder; the fresh call
        re-entered sort creation for the still-uncached member and recursed
        unboundedly into the same raw ``RecursionError`` #881 exists to
        eliminate.

        The worklist is deduplicated on the INSTANTIATED key, and that is what
        terminates it: `List<Int>`'s field is `List<Int>` again, so the second
        level's key repeats and the walk stops.  It terminates for EVERY
        declaration this layer can be handed, because a NON-REGULAR one —
        `data Nest<T> { N(Nest<Option<T>>), Z }`, whose argument grows at every
        level so no two keys are ever equal — is refused at check time with
        `E129` (#1429), and verification runs only on check-clean programs.

        The regularity rule is what makes that true, not a bound here, and
        this function asks it directly rather than trusting the caller to have
        run the checker.  A member-count bound was tried and is the wrong
        instrument: it is a cliff rather than a rule, it demotes a legitimate
        large-but-finite closure (a five-parameter declaration whose
        constructor PERMUTES its parameters reaches 610 members and would lose
        a Tier-1 proof), and it never even fires for `Ne<Tuple<T, T>>`, where
        the key doubles in SIZE per level rather than in count.
        """
        root_info = self._adt_registry.get(root_name)
        if root_info is None:
            return None
        if not self._regularity_index().is_regular(root_name):
            # DECLINE TO MODEL a non-regular recursion (#1429).  The checker
            # refuses such a declaration (`E129`), so a program that reached
            # here through `vera verify` cannot carry one — but `verify()` is
            # a public entry point, and its "must already have passed type
            # checking" precondition is a library caller's to keep.  Measured
            # when it is not: `verify()` called directly on a check-refused
            # program did not come back within 60 s, because the closure below
            # has no fixed point to reach (PR #1432 review).
            #
            # Declining returns the sort-unavailable answer every caller
            # already handles, so the walk terminates by the RULE rather than
            # by any bound on how far it may go.  `is_regular` is the
            # checker's own derivation, imported rather than restated: two
            # copies could drift into one consumer refusing what the other
            # models.
            return None
        group: dict[str, list[tuple[str, tuple[Type, ...] | None]]] = {}
        worklist: list[tuple[str, tuple[Type, ...]]] = [(root_name, root_args)]
        while worklist:
            name, args = worklist.pop()
            key = _adt_sort_key(name, args)
            if (key in group
                    or _cache_key(SortKind.DATA, key) in self._z3_sorts):
                continue
            info = self._adt_registry.get(name)
            if info is None:
                if name == "Tuple" and args:
                    # A Tuple reachable through a member's field is itself a
                    # group member: a single ``Tuple`` constructor whose fields
                    # are its (already-concrete) components.  Enqueue those
                    # components so any ADT back-reference they carry joins the
                    # group and stitches to a shared builder at create time.
                    group[key] = [("Tuple", args)]
                    for a in args:
                        self._enqueue_adt_types(a, worklist)
                    continue
                # Any other non-registered type (e.g. a nested type arg):
                # its own sort is built independently; only its type args may
                # carry further group members, enqueued below.
                for a in args:
                    self._enqueue_adt_types(a, worklist)
                continue
            subst: dict[str, Type] = {}
            if info.type_params:
                if len(args) != len(info.type_params):  # pragma: no cover
                    return None
                subst = dict(zip(info.type_params, args))
            ctors: list[tuple[str, tuple[Type, ...] | None]] = []
            for ctor_name, ctor_info in info.constructors.items():
                if ctor_info.field_types is None:
                    ctors.append((ctor_name, None))
                    continue
                concrete = tuple(
                    _substitute_type(ft, subst)
                    for ft in ctor_info.field_types
                )
                ctors.append((ctor_name, concrete))
                for ft in concrete:
                    self._enqueue_adt_types(ft, worklist)
            group[key] = ctors
        return group

    @staticmethod
    def _enqueue_adt_types(
        ty: Type, worklist: list[tuple[str, tuple[Type, ...]]],
    ) -> None:
        """Push every ``AdtType`` occurring in *ty* (itself and nested type
        args) onto *worklist* for group discovery (#881)."""
        if isinstance(ty, RefinedType):
            SmtContext._enqueue_adt_types(ty.base, worklist)
        elif isinstance(ty, AdtType):
            worklist.append((ty.name, ty.type_args))
            for a in ty.type_args:
                SmtContext._enqueue_adt_types(a, worklist)

    def _get_or_create_adt_sort(
        self,
        adt_name: str,
        type_args: tuple[Type, ...],
    ) -> z3.SortRef | None:
        """Lazily create a Z3 ADT sort for a concrete type instantiation.

        Datatypes reachable from *adt_name* through constructor fields are
        declared together via ``z3.CreateDatatypes`` (#881), so a mutually-
        recursive group (``A`` referencing ``B`` and vice versa) resolves in a
        single pass instead of recursing unboundedly into fresh sort creation.
        A self-recursive datatype is the singleton-group case.
        """
        key = _adt_sort_key(adt_name, type_args)
        cached = self._z3_sorts.get(_cache_key(SortKind.DATA, key))
        if cached is not None:
            return cached

        adt_info = self._adt_registry.get(adt_name)
        if adt_info is None:
            # #747: Tuple is variadic and never registered as an ADT, so it
            # would otherwise fall back to a scalar Int.  Synthesise a
            # single-constructor datatype on demand so its components are
            # projectable (non-literal tuple-destructure obligations).
            if adt_name == "Tuple" and type_args:
                return self._get_or_create_tuple_sort(key, type_args)
            return None

        group = self._collect_adt_group(adt_name, type_args)
        if group is None:  # pragma: no cover — guarded by adt_info check above
            return None

        # One builder per group member, all referenceable while resolving
        # fields so cross-references (mutual or self, direct or Tuple-mediated)
        # stitch at create time (#881).  Each builder's Z3-visible name comes
        # from `_z3_sort_name`, which is injective in the type key (#884): a
        # lossy collision (e.g. `Box<Int>` vs a flat `Box_Int`) would make Z3's
        # per-context datatype cache conflate the two sorts and adopt one's
        # constructors for the other — a false E500 on valid code.
        builders: dict[str, z3.Datatype] = {
            member_key: z3.Datatype(_z3_sort_name(member_key))
            for member_key in group
        }
        for member_key, ctors in group.items():
            dt = builders[member_key]
            for ctor_name, field_types in ctors:
                if field_types is None:
                    dt.declare(ctor_name)
                    continue
                fields: list[tuple[str, Any]] = []
                for i, ft in enumerate(field_types):
                    z3_sort = self._vera_type_to_z3_sort(
                        ft, builders=builders)
                    if z3_sort is None:
                        # A field's sort is unsupported: abandon the whole
                        # group uncached (matches the pre-#881 single-sort
                        # None return; a later obligation may retry).
                        return None
                    fields.append((f"{ctor_name}_{i}", z3_sort))
                dt.declare(ctor_name, *fields)

        ordered_keys = list(group)
        created = z3.CreateDatatypes(*(builders[k] for k in ordered_keys))
        # CreateDatatypes returns one sort per builder, in the same order.
        for member_key, sort in zip(ordered_keys, created):
            self._mint_data(member_key, sort)
        return self._z3_sorts[_cache_key(SortKind.DATA, key)]

    def _mint_data(self, key: str, sort: z3.SortRef) -> None:
        """Cache *sort* as the data type keyed *key* (``_adt_sort_key``)."""
        self._z3_sorts[_cache_key(SortKind.DATA, key)] = sort
        self._minted[sort] = MintedSort(SortKind.DATA)

    def _get_or_create_tuple_sort(
        self, key: str, type_args: tuple[Type, ...],
    ) -> z3.SortRef | None:
        """#747: synthesise a Z3 datatype for a concrete ``Tuple`` instance.

        The variadic ``Tuple`` type is never in the ADT registry, so without
        this it falls back to a scalar ``Int``.  One ``Tuple`` constructor
        with a field per component makes the components projectable via
        accessors — needed for non-literal tuple-destructure narrowing
        obligations.  Cached like any other ADT sort.
        """
        dt = z3.Datatype(_z3_sort_name(key))
        fields: list[tuple[str, Any]] = []
        for i, ft in enumerate(type_args):
            z3_sort = self._vera_type_to_z3_sort(ft, builders={key: dt})
            if z3_sort is None:
                return None
            fields.append((f"Tuple_{i}", z3_sort))
        dt.declare("Tuple", *fields)
        sort = dt.create()
        self._mint_data(key, sort)
        return sort

    def _get_length_fn(self, sort: z3.SortRef) -> z3.FuncDeclRef:
        """Get or create a length function for the given domain sort.

        The symbol carries its own invariant: ``forall a. length(a) >= 0`` is
        asserted here rather than at the ``array_length()`` builtin, which is
        the only place it used to be added (#1430).  A function that never
        calls ``array_length`` therefore left the symbol unconstrained, and a
        model was free to give it a negative value — which makes a bounded
        element quantifier ``0 <= i < length(a)`` VACUOUS in that model.  As a
        goal that produces no false proof (validity also quantifies over the
        models with a positive length), but as an assumed source fact it
        silently supplies nothing, and a green cell cannot be told apart from
        a real one.  A length is never negative; the symbol should say so
        wherever it is minted.

        Asserted through ``_length_axioms_asserted`` rather than keyed on the
        cache's own membership, because ``reset()`` RE-SEEDS ``_length_fns``
        with its ``"Int"`` entry instead of clearing it: a mint-time-only
        assertion would be skipped for that entry after every reset, and warm
        and cold runs would disagree.  The tracking set is cleared on reset, so
        the first request after one re-asserts.
        """
        fn = self._length_fns.get(sort)
        if fn is None:  # pragma: no cover
            fn = z3.Function(f"length_{sort}", sort, z3.IntSort())
            self._length_fns[sort] = fn
        if sort not in self._length_axioms_asserted:
            self._length_axioms_asserted.add(sort)
            some = z3.Const(f"_len_arg_{len(self._length_axioms_asserted)}", sort)
            # #1502: and below the length no array of the sort's elements
            # reaches, the allocator's own bound (`length_limit`).
            limit = length_limit(self._element_bytes_of(sort))
            # TOTALITY: one application's value, pointwise, so stage 2 carries
            # its ground instances rather than dropping it (#1457).
            self.register_axiom(
                z3.ForAll([some], z3.And(fn(some) >= 0, fn(some) < limit)),
                AxiomKind.TOTALITY, fn.name(),
            )
        return fn

    def _element_bytes_of(self, sort: z3.SortRef) -> int:
        """The bytes one element of an array of *sort* takes, as far as the
        sort tells: the smallest :func:`vera.heap_layout.element_bytes` of
        any element type whose arrays are modelled at *sort*, so the bound
        :meth:`_get_length_fn` states is true of every one of them (#1502).

        An ``Array_<elt>`` sort's element is a nested array (a pair), or a
        primitive whose sort is *elt* (``Int`` and ``Nat`` share one), or a
        data type's or a container's sort.  A data type's is given the
        smallest size any element takes: a ``Future<T>``'s sort is a data
        type's, and its cells are its payload's, so a sort does not say how
        large they are.  So is every sort that is not an ``Array_`` one: the
        seeded ``Int`` symbol, which an array of an element with no sort
        (``Byte``, ``Unit``, a type variable, a function) is modelled at.

        Each kind is read from the record made when the sort was minted
        (:meth:`sort_kind`), never from its name: a data type may be named
        ``Array_Int`` (#1502 review).
        """
        element = self._get_element_sort_for_array(sort)
        if element is None:
            return MIN_ELEMENT_BYTES
        if self.sort_kind(element) is SortKind.ARRAY:
            return element_bytes("Array", pair=is_pair_name("Array"))
        sizes = [
            element_bytes(name, pair=is_pair_name(name))
            for name, ty in PRIMITIVES.items()
            if self._vera_type_to_z3_sort(ty) == element
        ]
        return min(sizes, default=MIN_ELEMENT_BYTES)

    def register_axiom(
        self, axiom: z3.BoolRef, kind: AxiomKind, symbol: str,
    ) -> None:
        """Assert a quantified axiom AND record the regime it belongs to.

        The one place a quantified axiom enters the base context, so the tag
        cannot be forgotten by a site that remembered only to assert (#1457
        review).  The premise screen reads the tag; an untagged quantified
        premise is foreign to it, which is the fail-closed answer rather than
        the convenient one.

        An axiom states what a function is at every point, wherever the
        translation first meets the function, so it is asserted by
        `assume_everywhere` (#1925).
        """
        self.assume_everywhere(axiom)
        self._quantified_axioms[axiom.get_id()] = QuantifiedAxiom(
            kind=kind, symbol=symbol,
        )

    def tag_axiom(
        self, axiom: z3.ExprRef, kind: AxiomKind, symbol: str,
    ) -> None:
        """Record the regime of a quantified fact the verifier asserts
        itself, through the gate its facts pass (an element range, #1814).
        The term is held, so its id names it until the next reset."""
        self._quantified_axioms[axiom.get_id()] = QuantifiedAxiom(
            kind=kind, symbol=symbol,
        )
        self._id_holders.append(axiom)

    def registered_axiom(self, fact: object) -> QuantifiedAxiom | None:
        """The axiom record for *fact*, or ``None`` if this context did not
        install it as a tagged quantified axiom."""
        return self._quantified_axioms.get(
            cast("z3.AstRef", fact).get_id(),
        )

    def get_rank_fn(self, sort: z3.SortRef) -> z3.FuncDeclRef | None:
        """Get or create a rank function for structural ordering on an ADT.

        Adds axioms: ``rank(x) >= 0`` and for each constructor with
        recursive fields, ``is_Ctor(x) ==> rank(field_i(x)) < rank(x)``.

        Returns None if the sort is not a Z3 DatatypeSortRef.
        """
        if not isinstance(sort, z3.DatatypeSortRef):  # pragma: no cover
            return None
        cached = self._rank_fns.get(sort)
        if cached is not None:  # pragma: no cover
            return cached
        rank = z3.Function(f"_rank_{sort}", sort, z3.IntSort())
        self._rank_fns[sort] = rank
        # Add axioms via a universally-quantified variable
        x = z3.Const("_rank_x", sort)
        # RANK, not TOTALITY, although this one axiom IS pointwise: it shares
        # its symbol with the structural-decrease axiom below, which relates
        # `rank` at two points and no finite instantiation captures.  One
        # symbol is handled under one regime, and the weaker one governs.
        self.register_axiom(
            z3.ForAll([x], rank(x) >= 0), AxiomKind.RANK, rank.name(),
        )
        # For each constructor, add structural decrease axioms
        for i in range(sort.num_constructors()):
            ctor = sort.constructor(i)
            recognizer = sort.recognizer(i)
            for j in range(ctor.arity()):
                accessor = sort.accessor(i, j)
                if accessor.range() == sort:
                    # Recursive field: rank(field) < rank(parent)
                    # RANK: relates `rank` at `x` and at `accessor(x)`, so
                    # it is not pointwise-extensible and must not be
                    # instantiated (#1457).
                    self.register_axiom(
                        z3.ForAll(
                            [x],
                            z3.Implies(
                                recognizer(x),
                                rank(accessor(x)) < rank(x),
                            ),
                        ),
                        AxiomKind.RANK, rank.name(),
                    )
        return rank

    # -----------------------------------------------------------------
    # Expression translation
    # -----------------------------------------------------------------

    def translate_expr(
        self, expr: ast.Expr, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate a Vera AST expression to a Z3 term.

        Each class's translation is its arm in ``_SMT_ARMS``, a
        ``vera.fold.dispatch`` table, so every `Expr` class has one.  SMT
        translation is intentionally narrow: contracts permit a subset of
        expression shapes, so the classes outside it answer ``None`` there,
        each with its reason.

        An expression the arm has no term for is a STAND-IN (#1696, R1):
        one constant of the sort of its checked type, named by the node and
        seen as one term by every pass, carrying what its type states
        (`_stand_in`).  The context then translates around it — an `if`
        under the condition's stand-in, a call with a stand-in argument, a
        literal with a stand-in element, a `match` on a stand-in scrutinee —
        and a refutation that rests on it reports the obligation undecided
        (`_check_refutation`).  Returns None only for a node whose type has
        no sort (a closure, a `Unit`), or when no verifier drives this
        context, and for a slot or result reference that does not resolve:
        a scope the walk entered without its values is read as it was, not
        as an unknown value of each reference.

        A node of the body in evaluation order (`set_point_order`) is the
        innermost ordered node while it is translated, so a fact learned
        under it is stamped with its point and a query made under it is
        made at its point (#1925).

        An argument of the call whose clause is being read is the term it
        was translated to before the clause (`_check_builtin_clause`).
        """
        if id(expr) in self._clause_arguments:
            return self._clause_arguments[id(expr)]
        ordered = (self._point_order is not None
                   and id(expr) in self._point_order)
        expanding = not ordered and bool(self._node_stack)
        if ordered:
            self._node_stack.append(id(expr))
        elif expanding:
            self._expanding += 1
        try:
            arm = _SMT_ARMS.get(type(expr))
            term = None if arm is None else arm(self, expr, env)
            if term is None and not isinstance(
                    expr, (ast.SlotRef, ast.ResultRef)):
                term = self._stand_in(expr, env)
            if term is not None:
                self._note_byte(expr, term)
            if term is not None and self._narrowing_hook is not None:
                self._narrowing_hook(expr, term, env, self)
            return term
        finally:
            if ordered:
                self._node_stack.pop()
            elif expanding:
                self._expanding -= 1

    # -----------------------------------------------------------------
    # Per-point facts (#1925)
    # -----------------------------------------------------------------

    def set_point_order(self, order: dict[int, Span]) -> None:
        """Take *order*, the body's nodes by identity to their places in
        evaluation order (`evaluation_order`), as the points the facts
        learned from now on are stamped with."""
        self._point_order = order
        self._stamp_override = None

    def open_entry(self) -> None:
        """Say that what is learned from now until `set_point_order` is
        learned at the function's entry, so it holds at every point of the
        body: its parameters' types, and what its `requires` and the first
        evaluation of its measure establish.  A driver that does not say so
        has it read after the body alone."""
        self._stamp_override = ENTRY

    def _point_of(self, node: object) -> Span | None:
        if self._point_order is None:
            return None
        return self._point_order.get(id(node))

    @contextlib.contextmanager
    def at_row(self, node: object, *, inclusive: bool) -> Iterator[None]:
        """Make the queries in the block at *node*'s point: with the facts
        learned before *node* finishes (an operation's row, which runs as
        its node does: *inclusive* False), or up to and including it (a
        binding's row, which holds of the value its initialiser leaves:
        *inclusive* True).

        A node outside the body's evaluation order (a contract's, a
        measure's) leaves the point the block is already at, so a row of
        an `ensures` reads every fact of the body, and a measure's row at a
        recursive call reads the facts before the call."""
        saved = self._row_limit
        found = self._point_of(node)
        if found is not None:
            self._row_limit = (found.point(found.exit), inclusive)
        try:
            yield
        finally:
            self._row_limit = saved

    @contextlib.contextmanager
    def stamped_at(self, node: object, *, entry: bool) -> Iterator[None]:
        """Stamp the facts learned in the block at *node*'s entry or exit,
        for a fact learned by code that is not translating *node*: a `match`
        arm's facts hold from where the arm's body starts (*entry*), which
        is before any row inside it and after every row of an arm before
        it; a destructure's component facts from its value's exit."""
        saved = self._stamp_override
        found = self._point_of(node)
        if found is not None:
            self._stamp_override = found.point(
                found.enter if entry else found.exit)
        try:
            yield
        finally:
            self._stamp_override = saved

    @contextlib.contextmanager
    def at_run_point(self, node: object) -> Iterator[None]:
        """Stamp the facts learned in the block at *node*'s run point, the
        number below its exit (`evaluation_order`): after its last child
        and its measure, before it finishes.  A call's precondition is
        checked there, so a fact the check's own translation learns (a call
        written inside the precondition, its `ensures`) is read by the
        call's own row, which is asked before the exit, and by no row of an
        argument or of the call's measure.  A call outside the order (one
        written in a contract) leaves the point the block is already at."""
        saved = self._stamp_override, self._at_run
        found = self._point_of(node)
        if found is not None:
            self._stamp_override = found.point(found.exit - 1)
            self._at_run = True
        try:
            yield
        finally:
            self._stamp_override, self._at_run = saved

    @contextlib.contextmanager
    def at_measure(self, node: object) -> Iterator[None]:
        """Make the block the walk of a recursive call *node*'s measure:
        its facts are stamped at the call's measure point, two below its
        exit (`evaluation_order`), after the arguments the measure reads,
        and its queries read the facts up to that point, so a later operand
        of the measure reads an earlier one's facts and no query reads the
        facts of the call's precondition check, made after the measure."""
        saved = self._stamp_override, self._row_limit
        found = self._point_of(node)
        if found is not None:
            self._stamp_override = found.point(found.exit - 2)
            self._row_limit = (found.point(found.exit - 2), True)
        try:
            yield
        finally:
            self._stamp_override, self._row_limit = saved

    def _current_stamp(self) -> Point:
        """The stamp of a fact learned now: the one `open_entry` or
        `stamped_at` gives, else the exit of the innermost ordered node
        under translation, else the point of the walked row whose check
        learns it (`at_row`), else after the body, so no row of the body
        reads it (#2074): an `ensures`' callee's promise is one, and so is
        any fact learned by code that says no point for it.  Every fact has
        a stamp.  One that is true at every point is assumed by
        `assume_everywhere`, which says so."""
        if self._stamp_override is not None:
            return self._stamp_override
        if self._node_stack and self._point_order is not None:
            span = self._point_order[self._node_stack[-1]]
            return span.point(span.exit)
        return AFTER_BODY if self._row_limit is None else self._row_limit[0]

    def _query_limit(self) -> tuple[Point, bool]:
        """The point a query is made at: inside the translation of an
        ordered node (a call's precondition, checked as its call is
        translated), before that node's own facts; inside a callee's
        contract expanded there outside a precondition check (its `ensures`
        assumed after the call, a call written in it checked), after the
        call, with the facts its exit holds; else the walked row's
        (`at_row`); else after the body, with every fact still held there."""
        if self._node_stack and self._point_order is not None:
            span = self._point_order[self._node_stack[-1]]
            return (span.point(span.exit),
                    self._at_exit
                    or (bool(self._expanding) and not self._at_run))
        return (AFTER_BODY, True) if self._row_limit is None else self._row_limit

    @staticmethod
    def _enabled(stamp: Point, limit: tuple[Point, bool],
                 offered: Offered = Offered.ESTABLISHED) -> bool:
        """THE decision whether a query made at *limit* reads a fact
        stamped *stamp* (#1925, #2074), for every fact however it is held:
        it was learned before the query's point (or at it, where the limit
        is inclusive), and the query is not past the last point the fact
        holds at, unless the attempt is *offered* the ended facts."""
        point, inclusive = limit
        learned = (stamp.at <= point.at if inclusive
                   else stamp.at < point.at)
        return learned and (offered >= Offered.ENDED
                            or point.at <= stamp.until)

    def _enabled_trackers(
        self, offered: Offered = Offered.ESTABLISHED,
    ) -> list[z3.BoolRef]:
        """The trackers of the facts a query made now may read."""
        limit = self._query_limit()
        return [t for s, t in self._trackers.items()
                if self._enabled(s, limit, offered)]

    def _any_ended(self) -> bool:
        """Whether a fact learned before the point of a query made now has
        ended by it (#2074): one the first attempt is not offered."""
        limit = self._query_limit()
        return any(
            self._enabled(s, limit, Offered.ENDED)
            and not self._enabled(s, limit)
            for s in (*self._trackers,
                      *(stamp for _f, _o, stamp in self._narrowed_facts),
                      *(stamp for _v, _f, stamp in self._value_facts)))

    def all_trackers(self) -> list[z3.BoolRef]:
        """Every tracker: what a check of the whole premise set enables
        (#1451's, which reads every fact wherever it was learned)."""
        return list(self._trackers.values())

    def base_assertions(self) -> list[z3.ExprRef]:
        """The base context, each fact in the form it was assumed: a
        stamped one without the tracker it is asserted behind.  What the
        premise screens (#1451) read in place of `solver.assertions()`."""
        ids = {t.get_id() for t in self._trackers.values()}
        out: list[z3.ExprRef] = []
        for a in self.solver.assertions():
            if (ids and z3.is_implies(a)
                    and a.children()[0].get_id() in ids):
                out.append(a.children()[1])
            else:
                out.append(a)
        return out

    def _held_stamp(self, fact: z3.ExprRef) -> Point:
        """The stamp of *fact*, about to be held in a list a query reads
        rather than in the base context.

        Each entry of such a list has its own, since one fact can be held in
        a handled body and again after the `handle`, which are two scopes
        (#2074).  A fact held again at a later point of the body is read
        from that point alone, in every entry (`_latest_held`, #1925), as
        `_held_enabled` applies.  The record holds the fact beside its id, so
        the id is not freed and reused while the record stands."""
        stamp = self._current_stamp()
        found = self._latest_held.get(fact.get_id())
        if stamp != AFTER_BODY and (found is None or found[1] < stamp.at):
            self._latest_held[fact.get_id()] = (fact, stamp.at)
        return stamp

    def _held_enabled(self, fact: z3.ExprRef, stamp: Point,
                      limit: tuple[Point, bool], offered: Offered) -> bool:
        """Whether a query at *limit* reads *fact*, held with *stamp*."""
        found = self._latest_held.get(fact.get_id())
        if found is not None and found[1] > stamp.at:
            stamp = Point(found[1], stamp.until)
        return self._enabled(stamp, limit, offered)

    def withhold(self, fact: z3.ExprRef) -> None:
        """Hold *fact*, which this run did not establish, apart
        (`_tainted_facts`, #1363), stamped where it is read."""
        self._tainted_facts.append((fact, self._held_stamp(fact)))

    def _translate_slot_ref(
        self, ref: ast.SlotRef, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate @Type.n to the corresponding Z3 variable."""
        # #1208: the ONE renderer, against this context's alias environment —
        # the same function over the same environment that keyed every push
        # into `env` (`_type_expr_to_slot_name`), so the verifier resolves the
        # SAME slot the checker did.  Nested composites stay fully qualified
        # (#914 finding 2: a one-level name collided `Option<Tuple<Int, Int>>`
        # with `Option<Tuple<Bool, Bool>>` into one `Option<Tuple>` stack).
        return env.resolve(
            naming.slot_ref_key(ref, self._alias_env), ref.index)

    def _translate_binary(
        self, expr: ast.BinaryExpr, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate binary operators.

        The right operand of `&&`, `||` and `==>` runs only where the left
        one does not decide the result (§4.6), so it is translated under that
        premise, as an `if` arm is under its condition (#1501): a call's
        precondition there is checked under it, and a fact learned there is
        assumed under it.  The value is still `And`, `Or` or `Implies`.
        """
        left = self.translate_expr(expr.left, env)
        if expr.op in BOOL_OPS:
            with self.branch(self.right_operand_condition(expr.op, left)):
                right = self.translate_expr(expr.right, env)
        else:
            right = self.translate_expr(expr.right, env)
        # #1870: a type with no WebAssembly value (`Unit`, a `Future` of
        # one, a refinement of one) has one value, so two values of it are
        # equal whatever their operands are; code generation evaluates both
        # and gives the same constant.  Decided before the operands' terms
        # are read: an operand with no sort has none, and one that has a
        # stand-in (a call's result) has a fresh one, which the solver may
        # choose unequal to the other side's.
        if (expr.op in (ast.BinOp.EQ, ast.BinOp.NEQ)
                and self._compares_two_zero_size_values(expr)):
            return z3.BoolVal(expr.op == ast.BinOp.EQ)
        if left is None or right is None:
            return None
        # #797 defense-in-depth: a binary op mixing an FP operand with a non-FP
        # one would raise a Z3 sort mismatch (there is no Int<->FP coercion).
        # The checker rejects mixed Float64/Int arithmetic (E141), equality
        # (E142), and ordering (E142), so this is unreachable on well-typed
        # input — but degrade to Tier 3 rather than crash if a checker gap ever
        # lets one through.
        if isinstance(left, z3.FPRef) != isinstance(right, z3.FPRef):
            return None

        op = expr.op

        # Arithmetic
        if op == ast.BinOp.ADD:
            return left + right
        if op == ast.BinOp.SUB:
            return left - right
        if op == ast.BinOp.MUL:
            return left * right
        if op == ast.BinOp.DIV:
            # #1978: Vera's integer `/` is Euclidean (spec §4.4), which is
            # SMT-LIB's own `div`: Z3's `/` on two `IntSort` terms.  Float64
            # (FP) division is IEEE division.  A zero divisor stays
            # uninterpreted, and the `div_zero` obligation (#680) is the
            # trap's guard.
            return left / right
        if op == ast.BinOp.MOD:
            if isinstance(left, z3.FPRef):
                # #1978: the Euclidean remainder (spec §4.4).  Two constants
                # fold exactly; otherwise every case but finite operands
                # with `|a| >= |b|` is stated exactly, and that one reads
                # `vera_f64_rem` under its range (`float_rem_term`), whose
                # refutations are checked against the definition at the
                # points they read (`refined_check`).  The exact `fp.rem`
                # over an operand the solver cannot fold does not finish in
                # a query's budget.
                dividend, divisor = z3.simplify(left), z3.simplify(right)
                if z3.is_fp_value(dividend) and z3.is_fp_value(divisor):
                    return z3.simplify(
                        float_euclidean_rem(dividend, divisor))
                rem_fn = z3.Function(
                    FLOAT_REM_SYMBOL, left.sort(), left.sort(), left.sort())
                term, fact = float_rem_term(left, right, rem_fn(left, right))
                self.assume_everywhere(fact)
                self._float_rem_used = True
                return term
            # #1978: Vera's integer `%` is Euclidean (spec §4.4), which is
            # SMT-LIB's `mod`: Z3's `%` on two `IntSort` terms, never
            # negative.
            return left % right

        # Comparison
        if op == ast.BinOp.EQ:
            # #797: Float64 `==` is IEEE equality (WASM `f64.eq`): `NaN != NaN`
            # and `+0.0 == -0.0`.  That is Z3's `fpEQ`, NOT the structural SMT
            # `=` that Python `==` emits on FP terms (under which `NaN = NaN` is
            # true — which would re-introduce the #797 unsoundness).  Ordering
            # ops (`<`/`>`/`<=`/`>=`) already lower to the IEEE `fp.*` predicates
            # via Z3's operator overloads; only `==`/`!=` need this.  #871: an
            # FP value nested in a datatype is a datatype term, so datatype
            # equality routes through `_datatype_value_eq` (per-field `fpEQ`
            # decomposition) instead of structural `=`.  Non-FP equality stays
            # structural.
            if isinstance(left, z3.FPRef):
                return z3.fpEQ(left, right)
            if isinstance(left.sort(), z3.DatatypeSortRef):
                if self._equates_two_types(expr, left, right):
                    return None
                return self._datatype_value_eq(left, right)
            return left == right
        if op == ast.BinOp.NEQ:
            if isinstance(left, z3.FPRef):
                return z3.fpNEQ(left, right)
            if isinstance(left.sort(), z3.DatatypeSortRef):
                if self._equates_two_types(expr, left, right):
                    return None
                eq = self._datatype_value_eq(left, right)
                if eq is None:
                    return None
                return z3.Not(eq)
            return left != right
        if op in (ast.BinOp.LT, ast.BinOp.GT, ast.BinOp.LE, ast.BinOp.GE):
            # #921 defense-in-depth: ordering (`<`/`>`/`<=`/`>=`) is defined
            # only on the orderable primitives (§4.5); a non-orderable operand is
            # a Z3 `DatatypeRef` (ADT) or `BoolRef` (Bool), on which Python's `<`
            # raises `TypeError` — a hard traceback out of the verifier.  The
            # checker rejects `compare` / `<` on a non-orderable type at check
            # time (E242 / E143), and an `Ord<T>` instance at a non-orderable
            # type at the call that chooses it (E613, #1679), and the verifier
            # reads only a checked program; so this is defense in depth: a
            # Bool or ADT operand degrades the ordering to Tier 3 rather than
            # crash.
            # (EQ/NEQ route datatypes through `_datatype_value_eq`; ordering has
            # no structural counterpart, so there is nothing to translate.)
            if (isinstance(left.sort(), (z3.DatatypeSortRef, z3.BoolSortRef))
                    or isinstance(right.sort(), (z3.DatatypeSortRef, z3.BoolSortRef))):
                return None
            if op == ast.BinOp.LT:
                return left < right
            if op == ast.BinOp.GT:
                return left > right
            if op == ast.BinOp.LE:
                return left <= right
            return left >= right
        # Boolean
        if op == ast.BinOp.AND:
            return z3.And(left, right)
        if op == ast.BinOp.OR:
            return z3.Or(left, right)
        if op == ast.BinOp.IMPLIES:
            return z3.Implies(left, right)

        return None  # pragma: no cover

    def _sort_contains_fp(
        self, sort: z3.SortRef, _seen: set[str] | None = None,
    ) -> bool:
        """True if *sort* is an FP sort or a datatype sort with a (transitively)
        FP-sorted field (#871).  Recursive datatypes terminate via *_seen*."""
        if isinstance(sort, z3.FPSortRef):
            return True
        if not isinstance(sort, z3.DatatypeSortRef):
            return False
        seen = _seen if _seen is not None else set()
        name = str(sort)
        if name in seen:
            return False
        seen.add(name)
        for i in range(sort.num_constructors()):
            ctor = sort.constructor(i)
            for j in range(ctor.arity()):
                if self._sort_contains_fp(sort.accessor(i, j).range(), seen):
                    return True
        return False

    def _compares_two_zero_size_values(self, expr: ast.BinaryExpr) -> bool:
        """Whether both operands of *expr* are of a type that erases
        (``erases_to_unit``), by the checker's types
        (``_recorded_type_hook``); with none, no (#1870)."""
        hook = self._recorded_type_hook
        if hook is None:
            return False
        left_type, right_type = hook(expr.left), hook(expr.right)
        return (left_type is not None and right_type is not None
                and erases_to_unit(left_type) and erases_to_unit(right_type))

    def _equates_two_types(
        self, expr: ast.BinaryExpr, left: z3.ExprRef, right: z3.ExprRef,
    ) -> bool:
        """Whether the `==` or `!=` *expr* compares two checked types, an
        `Option<Nat>` against an `Option<Int>`, over a data value the solver
        chooses (*left* and *right* are the operands' terms).

        The two types are one sort, as `Nat` and `Int` are (`_adt_sort_key`),
        but a data value the solver chooses, a parameter's or an opaque
        result's, states no `>= 0` of its `Nat` components (#1814), so the
        solver may meet the other side with an `Option<Nat>` holding
        `Some(-1)`, which no run holds.  Such a comparison has no term, and
        the obligation over it is a runtime check, as it was while the two
        were two sorts.  A comparison of terms built from their components
        (`Some(@Nat.0)` against `Some(@Nat.0 + 1)`) states each component as
        it is, and keeps its term.  The types are the checker's
        (``_recorded_type_hook``); with none, no type is told apart."""
        hook = self._recorded_type_hook
        if hook is None:
            return False
        left_type, right_type = hook(expr.left), hook(expr.right)
        if (left_type is None or right_type is None
                or base_type(left_type) == base_type(right_type)):
            return False
        return _holds_a_chosen_value(left) or _holds_a_chosen_value(right)

    def _datatype_value_eq(
        self,
        left: z3.ExprRef,
        right: z3.ExprRef,
        _expanding: frozenset[str] = frozenset(),
    ) -> z3.ExprRef | None:
        """Value equality for same-sorted terms, matching the runtime's ``==``.

        #871: Z3's structural datatype ``=`` agrees with the runtime's
        structural Eq (#870: tags first, then fields pairwise) EXCEPT on
        Float64 fields, where the runtime emits ``f64.eq`` (IEEE: ``NaN !=
        NaN``, ``+0.0 == -0.0``) but structural ``=`` is identity (``NaN =
        NaN``, ``+0.0 != -0.0``) — a false Tier-1 in both directions.  For a
        datatype sort that transitively contains FP, decompose per-field:
        same-constructor recognizers plus field-wise equality (``fpEQ`` for FP
        fields, recursing into nested FP-containing datatypes, structural ``=``
        for everything else — where it matches the runtime).  A RECURSIVE
        FP-containing datatype has no finite expansion; return None so the
        obligation demotes to an honest Tier-3 runtime check rather than a
        false proof (soundness over completeness — DESIGN.md tier row:
        "degrades gracefully where SMT is undecidable").
        """
        sort = left.sort()
        if sort != right.sort():
            # Defence-in-depth (#994 F1): a residual sort mismatch has no sound
            # structural equality (two differently-sorted terms can never be
            # equal, and the checker's E142 already rejects a genuine
            # cross-type comparison); every construction is a term of its
            # checked type's sort (#1525), so none is expected here.  Degrade
            # to an honest Tier-3 (None) rather than let ``left == right``
            # raise an uncaught ``z3 sort mismatch`` traceback out of
            # ``vera verify`` on a check-green program.
            return None
        if isinstance(left, z3.FPRef):
            return z3.fpEQ(left, right)
        if (not isinstance(sort, z3.DatatypeSortRef)
                or not self._sort_contains_fp(sort)):
            return left == right
        name = str(sort)
        if name in _expanding:
            return None  # recursive FP-containing datatype: no finite expansion
        expanding = _expanding | {name}
        arms: list[z3.ExprRef] = []
        for i in range(sort.num_constructors()):
            ctor = sort.constructor(i)
            conj: list[z3.ExprRef] = [
                sort.recognizer(i)(left), sort.recognizer(i)(right),
            ]
            for j in range(ctor.arity()):
                acc = sort.accessor(i, j)
                field_eq = self._datatype_value_eq(
                    acc(left), acc(right), expanding)
                if field_eq is None:
                    return None
                conj.append(field_eq)
            arms.append(z3.And(*conj))
        return arms[0] if len(arms) == 1 else z3.Or(*arms)

    def _translate_index_expr(
        self, expr: ast.IndexExpr, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """Translate `coll[idx]` to `index_<sort>(coll, idx)`
        where `index_<sort>` is an uninterpreted function
        specific to the collection's Z3 sort (#667).

        Returns None when either side fails to translate, when
        the collection's sort isn't a recognised Array sort, or
        when this context did not mint the collection's sort as an
        array's.
        """
        coll = self.translate_expr(expr.collection, env)
        idx = self.translate_expr(expr.index, env)
        if coll is None or idx is None:
            return None
        coll_sort = coll.sort()
        # Only Array_<elt> uninterpreted sorts created by
        # `_get_array_sort` are recognised here.  Other sorts
        # (e.g. an Int-fallback Array from a path that hasn't
        # been migrated to `_is_array_type`) fail cleanly.
        element_sort = self._get_element_sort_for_array(coll_sort)
        if element_sort is None:
            return None
        index_fn = self._get_index_fn(coll_sort, element_sort)
        element = index_fn(coll, idx)
        # #1695, the post-fact rule: the index's `index_bounds` row is
        # guarded wherever the access runs (the bounds trap), so the element
        # exists only for an index in range, and a query that reads the
        # element reads it there (#1696 m04).  The row's own obligation is
        # over the index and the length, never the element, so the fact
        # never proves the check it stands behind.  It holds only where the
        # read runs: under the branch conditions it is translated in, never
        # on a path the read is not on.
        if idx.sort() == z3.IntSort():
            length_fn = self._get_length_fn(coll_sort)
            self.assume_of_value(
                element, self._guard_fact(
                    z3.And(idx >= 0, idx < length_fn(coll))))
        return element

    def _get_element_sort_for_array(
        self, array_sort: z3.SortRef,
    ) -> z3.SortRef | None:
        """The element sort of *array_sort*, if this context minted it as
        an array's (``_get_array_sort``), else None.

        Read from the record made when the sort was minted, and from
        nothing else.  A sort's name is no evidence of its kind: a program
        may name a data type ``Array_Int`` (#1502 review).  A sort no
        record names declines, as the translation of an index into a
        collection the verifier does not model as an array does.
        """
        minted = self._minted.get(array_sort)
        if minted is None or minted.kind is not SortKind.ARRAY:
            return None
        return minted.elements[0]

    def _translate_array_lit(
        self, expr: ast.ArrayLit, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """Translate `[a, b, c]` to a fresh Array constant with
        `length(lit) == N` and `index(lit, i) == translate(elem_i)`
        asserted to the solver for each position (#667).

        The literal's element type is inferred from the first
        successfully-translated element's sort; if the elements
        translate to inconsistent sorts (shouldn't happen post-
        typecheck, but defensive against future relaxations), the
        first sort wins and subsequent elements that don't match
        fail the translation.

        Returns None on empty arrays (no element sort available)
        or on element translation failure.
        """
        if not expr.elements:
            return None
        raw_elements = [self.translate_expr(e, env) for e in expr.elements]
        if any(e is None for e in raw_elements):
            return None
        # Narrowed: every element translated successfully.
        element_z3s: list[z3.ExprRef] = [e for e in raw_elements if e is not None]
        element_sort = element_z3s[0].sort()
        # Defensive sort-consistency check: the type checker should
        # have rejected heterogeneous-element array literals upstream,
        # but if we receive one (e.g. due to a future relaxation in
        # the checker), bail to None rather than letting Z3 raise an
        # uncaught `Z3Exception: sort mismatch` on the per-element
        # axiom below.  See pr-review-toolkit silent-failure-hunter
        # review on PR #670.
        if any(e.sort() != element_sort for e in element_z3s[1:]):
            return None
        array_sort = self._get_array_sort(element_sort)
        # Named by the literal and its elements' terms (#1696, R1), so every
        # pass over one literal reads one constant.
        lit_name = self._named(
            "_lit", expr, tuple(self._key_id(e) for e in element_z3s))
        lit_const = z3.Const(lit_name, array_sort)
        self._vars[lit_name] = lit_const
        self.literal_elements[lit_const.get_id()] = (
            lit_const, tuple(element_z3s))
        if any(self._mentions_stand_in(e) for e in element_z3s):
            # An element the translation had no term for is a stand-in, and
            # the literal is built on it: a refutation over the literal's
            # elements rests on the stand-in as a refutation over the element
            # would (R4).  Its length is the literal's own, so a goal over
            # the length alone still proves (R3).
            self._taint(lit_const, element_z3s)
        # Length axiom: `length(lit) == N`.  This and the element axioms are
        # stamped at the literal's point, where its value is made (#1925).
        length_fn = self._get_length_fn(array_sort)
        self.assume(length_fn(lit_const) == len(expr.elements))
        # Per-element axioms: `index(lit, i) == element_i`.
        index_fn = self._get_index_fn(array_sort, element_sort)
        for i, elt in enumerate(element_z3s):
            self.assume(index_fn(lit_const, z3.IntVal(i)) == elt)
        # #1418 review F1: the literal's own constant is a STAND-IN — an
        # element's term is related to it only by the axioms above, which the
        # occurrence walk cannot see — so a disclosed element must be
        # inherited explicitly or indexing the value back out severs the
        # taint.
        self._inherit_disclosure(expr, lit_const)
        return lit_const

    def _translate_unary(
        self, expr: ast.UnaryExpr, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate unary operators."""
        operand = self.translate_expr(expr.operand, env)
        if operand is None:
            return None

        if expr.op == ast.UnaryOp.NOT:
            return z3.Not(operand)
        if expr.op == ast.UnaryOp.NEG:
            return -operand
        return None  # pragma: no cover

    def _translate_if(
        self, expr: ast.IfExpr, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate if-then-else to Z3 If.

        Tracks the branch condition in ``_path_conditions`` while
        translating each branch so that call-site precondition checks
        (via ``check_valid``) can see which branch is active.
        """
        cond = self.translate_expr(expr.condition, env)
        if cond is None:
            # A condition with no term at all (no verifier drives this
            # context): the branches are not read, since a fact learned in
            # one — a callee's `ensures` — would be assumed on the runs that
            # take the other (#1571).  Under a verifier the condition is a
            # stand-in `Bool` (#1696, R3), and each branch runs under it.
            return None

        # Translate then-branch with cond as path condition
        then_runs, else_runs = self.side_conditions(cond)
        with self.branch(then_runs):
            then = self.translate_expr(expr.then_branch, env)

        # Translate else-branch with Not(cond) as path condition
        with self.branch(else_runs):
            else_ = self.translate_expr(expr.else_branch, env)

        ends = [self._never_returns(branch)
                for branch in (expr.then_branch, expr.else_branch)]
        if any(ends):
            thrown = [taken for taken, end in
                      zip((cond, z3.Not(cond)), ends) if end]
            if not self._completed(expr, thrown, returning=not all(ends)):
                return None
            return else_ if ends[0] else then
        if then is None or else_ is None:
            return None
        if not _sorts_agree(then, else_):
            # #1360, second site: the two arms carry the same Vera type spelled
            # into DIFFERENT Z3 datatype sorts — a locally-built
            # `Tuple<Int, Int>` beside a callee's declared `Tuple<Int, Nat>`,
            # since `Nat` reads back as `Int` from a Z3 sort but types as `Nat`
            # on the declared side.  `z3.If` raises on that rather than
            # returning an error, which escaped `vera verify` as a bare
            # traceback.
            #
            # What declining does, measured rather than assumed (PR #1361
            # review): the enclosing `let` binds an OPAQUE value whose
            # DECLARED-type fact is still asserted at base level.  Nothing is
            # demoted to Tier 3 and nothing is warned — a postcondition over
            # that value can still discharge at Tier 1 while the compiled
            # program refutes it, which is #1363's class reached through this
            # route rather than through a disclosed obligation.  So this is a
            # crash removed, not a soundness guarantee added.
            return None
        return z3.If(cond, then, else_)

    def _has_type_never(self, expr: ast.Expr) -> bool:
        """Whether the checker recorded a type for *expr* that says it yields
        no value (`types.yields_no_value`)."""
        hook = self._recorded_type_hook
        found = hook(expr) if hook is not None else None
        return found is not None and yields_no_value(found)

    def _never_returns(self, expr: ast.Expr) -> bool:
        """Whether no run gets past *expr*, already translated: THE decision,
        for an arm of a join and for every expression inside one.

        Three things say so.  Its type is `Never`: a `throw`, an `IO.exit`,
        a block or a join that ends in one.  It is a join or a call that no
        run was found past (`_no_run_past`), whatever its type.  Or something
        it always evaluates never returns (`_always_evaluated`).  What
        follows such an expression is asked as what follows a `throw` is:
        nothing is learned from its not having returned.

        An arm that yields a value this translation cannot state is not one,
        and leaves the join untranslated."""
        stack: list[ast.Node] = [expr]
        while stack:
            node = stack.pop()
            if id(node) in self._no_run_past or (
                    isinstance(node, ast.Expr) and self._has_type_never(node)):
                return True
            stack.extend(_always_evaluated(node))
        return False

    def _completed(
        self, expr: ast.IfExpr | ast.MatchExpr, thrown: list[z3.ExprRef],
        *, returning: bool,
    ) -> bool:
        """Learn, at the exit of the join *expr*, that no arm that never
        returns was taken, each one's condition given in *thrown* (#2072).
        *returning* says that some other arm may return.

        The join's value is the other arms' alone, and this is what makes it
        so: a run has the value only past the join, and past it these
        conditions are false.  The fact is held as any other learned there
        is: under the branches and the call bindings around it
        (`_guard_fact`), from the join's exit to the last point that may read
        it.  A `throw` leaves the handled body it is in for the clause, so
        there the fact ends with that body, and neither the clause, the code
        after the `handle` nor the `ensures` reads it.  With no `handle`
        around the join the `ensures` does, and a run that threw never
        reaches one.

        False, and nothing learned, where no run is past the join: every arm
        never returns, or no arm that may return can run
        (`_no_run_takes_another_arm`).  The join then never returns either,
        and is recorded as such (`_never_returns`).  Its fact would say of
        every run that it is not there, a contradiction where nothing around
        the join is in doubt, and the premise screen (#1451) would report
        the function's own premises as contradicting (#2083).  Decided once
        for the function: the walks translate a join again, some without
        what an `assert` before it established, and what no run gets past
        on the path to it no run gets past in any of them.

        False, and nothing learned, where only a known built-in value (#509)
        leaves no run past the join and no branch around it avoids it.  The
        join is not recorded: what a known value may change is
        `_known_verdict`'s to say, so no fact learned here rests on one.

        False too where the fact cannot be held: the join has no point in
        the body (a contract's), or a condition reads a stand-in.  A
        refutation past such a join would rest on the stand-in letting the
        run through, and its value is not the solver's to choose (#1696,
        R4), so the join stays a stand-in of its type."""
        if self._point_of(expr) is None or id(expr) in self._no_run_past:
            return False
        if not returning:
            self._no_run_past.add(id(expr))
            return False
        if any(self._reads_a_stand_in(taken) for taken in thrown):
            return False
        if self._no_run_takes_another_arm(thrown):
            self._no_run_past.add(id(expr))
            return False
        if self._known_values and self._leaves_the_function_none(
                expr, [z3.Not(taken) for taken in thrown]):
            return False
        with self.stamped_at(expr, entry=False):
            for taken in thrown:
                self.assume(self._guard_fact(z3.Not(taken)))
        return True

    def _no_run_takes_another_arm(self, thrown: list[z3.ExprRef]) -> bool:
        """Whether the facts established at the exit of the join under
        translation, on the path to it, leave no run that took an arm other
        than those whose conditions are *thrown*.

        Asked of the solver, so it does not matter what decides the arm: a
        literal, a `requires`, an earlier `assert` or join, a constructor.
        The facts of the returning arms are among those read, so an arm
        whose own call never returns is left out too (`_leaves_no_run`)."""
        return self._leaves_no_run([z3.Not(taken) for taken in thrown])

    def _call_never_returns(
        self, callee_info: Any, call_node: ast.FnCall | ast.ModuleCall,
        facts: list[z3.ExprRef],
    ) -> bool:
        """Whether no run gets past the call *call_node*, *facts* being what
        its callee promises of a run that does (#2083), and if so records it
        for `_never_returns`: a guard that throws where `@Int.0 > 0`, before a
        call that returns only there.

        Asked only of a callee whose row lets it not return
        (`types.may_not_return`).  Any other returns, so promises that leave
        it no run contradict the function's premises, and the premise screen
        says so (E539, spec §6.8.2).  A call in a contract has no point in
        the body and is not asked about."""
        if self._never_returns(call_node):
            return True
        if (self._point_of(call_node) is None
                or not may_not_return(callee_info.effect)
                or not self._leaves_no_run(facts)):
            return False
        self._no_run_past.add(id(call_node))
        return True

    def _would_contradict(
        self, callee_info: Any, call_node: ast.FnCall | ast.ModuleCall,
        facts: list[z3.ExprRef],
    ) -> bool:
        """Whether stating *facts*, everything the callee promises of a run
        past the call, would leave the function no run at all, so that none
        of them is stated (#2083).  Asked once of them all: asked of some, it
        would let those be stated and make the answer turn on their order.

        Each is held under the branches around the call (`_guard_fact`).
        Where a run can avoid the call by one of those, the facts say that it
        does, which is true and is no contradiction, and the code beside and
        after the call in its arm is unreachable by them.  Where none can, they
        would contradict what is established of the runs before the call.
        Decided once, for the reason a join is (`_completed`).

        A call that only a known built-in value (#509) leaves no run past is
        not recorded as one that never returns, but where no run can avoid it
        its facts are not stated either."""
        if not (self._call_never_returns(callee_info, call_node, facts)
                or (self._known_values
                    and self._point_of(call_node) is not None
                    and may_not_return(callee_info.effect))):
            return False
        return self._leaves_the_function_none(call_node, facts)

    def _leaves_the_function_none(
        self, node: ast.Node, facts: list[z3.ExprRef],
    ) -> bool:
        """Whether *facts*, learned at the exit of the join or call *node*,
        leave the function no run whatever branch around it is taken, with
        the known values stated.  Decided once for each node."""
        if id(node) not in self._not_stated and self._leaves_no_run(
                facts, by_any_branch=True):
            self._not_stated.add(id(node))
        return id(node) in self._not_stated

    def _leaves_no_run(
        self, facts: list[z3.ExprRef], *, by_any_branch: bool = False,
    ) -> bool:
        """THE question whether an expression has an exit, for a join and a
        call alike: whether what is established at the exit of the node under
        translation, on the path to it, has no model with *facts*, which hold
        of every run past it.  An undecided answer is False.  With
        *by_any_branch* the branches around the node are left open, so a run
        that takes another is one.

        That question alone, whose yes states less, reads the known values
        (#509).  The other's yes makes an enclosing join learn that its arm
        was not taken, which a question asked with the values withheld would
        then read, so it is asked with them withheld itself.

        A call's facts are read under its arguments' whole premise
        (`in_range`), as a goal that any later query may rest on must be."""
        saved = self._at_exit, self._path_conditions
        self._at_exit = True
        if by_any_branch:
            self._path_conditions = list(itertools.takewhile(
                lambda pc: pc.get_id() not in self._branch_premise_ids,
                self._path_conditions))
        try:
            with (contextlib.nullcontext() if by_any_branch
                  else self._values_withheld()), self._premises(
                    z3.And(*facts), facts,
                    Offered.ESTABLISHED, in_range=True):
                self.solver.set(
                    "timeout", min(SCREEN_TIMEOUT_MS, self._timeout_ms))
                return bool(self.solver.check() == z3.unsat)
        finally:
            self.solver.set("timeout", self._timeout_ms)
            self._at_exit, self._path_conditions = saved

    def _translate_handle(
        self, expr: ast.HandleExpr, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """A `handle` whose every clause is `{ resume(x) }` has its body's
        value (#1696, R3): each operation resumes once, in tail position,
        so the handled block runs to its own value, with each operation's
        result a stand-in of its type (`get(())` under `handle[State<Nat>]`
        is a `Nat`).  A clause of any other shape — one that does not
        resume, the `Exn` handler's — can give the handle its own value, so
        such a handle is a stand-in of its type, as it was.

        An operation whose result type is a refinement returns what its
        clause resumes with, and a `resume` argument's refinement is not
        established by anything here: it is the clause's own obligation,
        unguarded at a `State` `get` (E506).  So a handle whose body
        performs such an operation is a stand-in carrying its type's base
        alone (R2): `handle[State<Pos>]` with `get` resuming `@Pos.0 - 1`
        proved its caller's `> 0` from `Pos`, and the run broke it.  A
        `Nat` result is a primitive's, its `resume` guarded."""
        if not expr.clauses or not all(
                _resumes_in_tail_position(clause) for clause in expr.clauses):
            return None
        if self._performs_a_refined_operation(expr):
            return self._stand_in(expr, env, base_only=True)
        return self.translate_expr(expr.body, env)

    def _performs_a_refined_operation(self, expr: ast.HandleExpr) -> bool:
        """Whether *expr*'s body calls one of its clauses' operations at a
        refined result type, by the checker's recorded type of the call;
        True where a call's type is unknown, the direction that claims
        less."""
        ops = {clause.op_name for clause in expr.clauses}
        hook = self._recorded_type_hook
        for node in fold.walk(expr.body):
            if (not isinstance(node, (ast.FnCall, ast.QualifiedCall))
                    or node.name not in ops):
                continue
            ty = hook(node) if hook is not None else None
            if ty is None or isinstance(ty, RefinedType):
                return True
        return False

    def _is_user_fn(self, name: str) -> bool:
        """True if a user (or module) function of this name is registered.

        Mirrors codegen's ``expr.name not in self._fn_sigs`` gate on the
        ability-op rewrite (#874): a `where`-helper may legitimately shadow a
        built-in ability-op name, in which case the call is an ordinary
        user-function call, not the built-in `eq` / `compare`.
        """
        return self._fn_lookup is not None and self._fn_lookup(name) is not None

    def _resolves_to_builtin(self, name: str) -> bool:
        """Whether a bare call to *name* reaches the BUILT-IN of that name.

        Not `not _is_user_fn(name)`: the lookup falls through to the flat
        registry, which holds the built-ins, so every built-in name "is
        registered".  A built-in's entry is the one with no declaration
        behind it — no span and no parameter type expressions — which is
        what a user or imported function's entry always has.
        """
        if self._fn_lookup is None:
            return True
        info = self._fn_lookup(name)
        return info is None or (
            getattr(info, "span", None) is None
            and not getattr(info, "param_type_exprs", ()))

    #: The names the two operands of a ``compare`` are bound under while
    #: its chain is translated; no program spells them, so the chain's
    #: references reach no binding the program wrote (code generation's
    #: ``CallsHandlersMixin._COMPARE_SLOTS`` is the same pair).
    _COMPARE_SLOTS: tuple[str, str] = ("$compare.left", "$compare.right")

    def _translate_compare(
        self, call: ast.FnCall, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """``compare(a, b)`` as the canonical Ordering if-chain's term.

        The chain is the one code generation lowers, built by the function
        both use (:func:`vera.lowering.compare_desugar`, #874): ``if a < b
        then Less else if a == b then Equal else Greater``, and on
        `Float64` operands the total order of spec §9.8.1, every NaN one
        value after every number (#1978), so the verifier reasons over the
        SAME function the runtime computes.  An operand is `Float64` where
        its term is of the FloatingPoint sort, the sort `@Float64` alone
        maps to.

        Each operand is translated once, left then right, in the
        environment it was written in, and the chain reads the two terms
        through slot references bound under :attr:`_COMPARE_SLOTS`, as
        code generation reads the two locals it evaluated them into
        (#2004).  A chain over copies of the operand expressions
        translated each operand once per test (five times for a `Float64`
        left operand), so an operand that itself holds a ``compare`` cost
        time exponential in the depth of the nesting.

        "Exactly" includes the constructors' OWNER (#1414): the chain
        stamps ``Less`` / ``Equal`` / ``Greater`` with ``Ordering`` so a
        user declaration sharing one of the names cannot capture them by
        bare name.
        """
        left, right = call.args[0], call.args[1]
        left_term = self.translate_expr(left, env)
        right_term = self.translate_expr(right, env)
        if left_term is None or right_term is None:
            return None
        inner = env
        refs: list[ast.SlotRef] = []
        for operand, term, slot in zip(
                (left, right), (left_term, right_term), self._COMPARE_SLOTS):
            ref = ast.SlotRef(type_name=slot, type_args=None, index=0,
                              span=operand.span)
            inner = inner.push(naming.slot_ref_key(ref, self._alias_env),
                               term)
            refs.append(ref)
        return self.translate_expr(compare_desugar(
            refs[0], refs[1], call.span,
            float64=isinstance(left_term, z3.FPRef),
        ), inner)

    def _translate_call(
        self, call: ast.FnCall, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate a function call.

        #1480, #1731: a built-in's declared precondition, its record's or
        its library declaration's, is checked here, at every call, the way a
        user callee's `requires` is.  The value is translated after it
        exactly as before: the check adds an obligation, not a model.

        THE one place that says which term a call has (#2158).  A call of a
        built-in has its model's (`_builtin_model`).  One the model has no
        term for is a stand-in, which no refutation may rest on, because it
        is a built-in: with a known value where its arguments are known
        (`_known_call`), and otherwise the built-in's one result for those
        arguments (`_builtin_result`).  The path for a function the program
        declares (`_translate_call_with_info`) mints a result the callee's
        contract describes, so a built-in, which has no contract there,
        never enters it.

        Where the result reads the arguments, each is translated once, for
        the clause, the model and the result: with one translation each, a
        nest of calls is translated several times as often at every level.
        A generic's record is the instance the call chooses, and None where
        the checker recorded none, which leaves the call a plain stand-in.
        """
        if self._resolves_to_builtin(call.name):
            contract = call_contract(call.name)
            arguments = ({} if contract is None
                         else self._check_builtin_clause(contract, call, env))
            info = self._fn_lookup(call.name) if self._fn_lookup else None
            if info is not None and info.forall_vars:
                info = self._instantiated_callee(info, call)
            for arg in call.args if info is not None else ():
                if id(arg) not in arguments:
                    arguments[id(arg)] = self.translate_expr(arg, env)
            # One after the other: each states what it says of its own term.
            with self._arguments_read(arguments):
                term = self._builtin_model(call, env)
                if term is None:
                    term = self._known_call(call, env, arguments)
                if term is None and info is not None:
                    term = self._builtin_result(info, call, env)
            return term
        info = self._fn_lookup(call.name) if self._fn_lookup else None
        if info is None:  # pragma: no cover — such a name is a built-in's
            return None
        return self._translate_call_with_info(
            info, call.name, call.args, call, env)

    def _builtin_result(
        self, info: Any, call: ast.FnCall, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """The stand-in of a built-in's call, tied to *info*, the built-in or
        the instance of it the call chooses, as any function's result is
        (`_unmodelled_result`, #2107, #2137), or None where an argument
        cannot be read.  Nothing else is stated of it: what its clause
        obligates is `_check_builtin_clause`'s."""
        if len(call.args) != len(info.param_types):
            return None
        z3_args = self._translate_call_args(
            call.args, env, self._zero_size_params(info))
        if z3_args is None:
            return None
        return self._unmodelled_result(info, z3_args, call, env)

    def _known_call(
        self, call: ast.FnCall, env: SlotEnv,
        arguments: Mapping[int, z3.ExprRef | None],
    ) -> z3.ExprRef | None:
        """The stand-in of a pure built-in's call on known arguments, with
        its value recorded (#509, spec §6.4.2), or None where an argument is
        not known or the call has no value (`vera.evaluate.value`).

        The term is the one every call the model cannot read has
        (`_stand_in`), and what is stated of a call whose value is withheld
        is what its type states.  It is not tied to the built-in's other
        calls (`_builtin_result`): its value says more, and the solver is
        slow where a function symbol is applied to known strings.  The value is one fact beside it,
        `stand-in == value`, which `known_facts` alone gives a query.  It is
        true at every point of every run, so nothing guards it.

        *arguments* are the terms the call's clause was read with, by
        argument node, so an argument is not translated a second time."""
        known = evaluate.signature(call.name)
        if known is None or len(known[0]) != len(call.args):
            return None
        term = self._stand_in(call, env)
        # A call the checker's types do not reach has no stand-in, and would
        # have no term if its value were not known.
        known_only = term is None
        if term is None:
            term = self._stand_in(call, env, ty=PRIMITIVES[known[1]])
        if term is None or term.get_id() in self._known_values:
            return term
        values: list[evaluate.Value] = []
        for arg in call.args:
            found = self._known_value(arg, env, arguments)
            if found is None:
                return None
            values.append(found)
        result = evaluate.value(call.name, tuple(values))
        stated: z3.ExprRef | None
        if result is None:
            return None
        if isinstance(result, bool):
            stated = z3.BoolVal(result)
        elif isinstance(result, int):
            stated = z3.IntVal(result)
        else:
            stated = literals.string_term(result)
        if stated is None or stated.sort() != term.sort():
            return None
        self._known_values[term.get_id()] = (term, stated)
        if known_only:
            self._known_only.add(term.get_id())
        if isinstance(result, str):
            self.note_text(term, result)
        return term

    def note_text(self, term: z3.ExprRef, text: str) -> None:
        """Record that the string *term* is *text* (`_known_texts`)."""
        self._known_texts[self._key_id(term)] = text

    def _known_value(
        self, node: ast.Expr, env: SlotEnv,
        arguments: Mapping[int, z3.ExprRef | None],
    ) -> evaluate.Value | None:
        """The one value *node* has in *env*, or None where it is not known.

        `known_form` is asked first, so nothing is translated to find out,
        and a term the call's clause left for *node* is not read as its
        value.  The term then says which value a known form has."""
        if not self.known_form(node, env):
            return None
        if isinstance(node, ast.StringLit):
            return node.value
        if id(node) in arguments:
            term = arguments[id(node)]
        else:
            # What a call inside *node* owes is recorded where the walk
            # reaches it (`check_call_site`).
            with self.call_outcomes_discarded():
                term = self.translate_expr(node, env)
        if term is None:
            return None
        if term.sort() == z3.StringSort():
            return self._known_texts.get(term.get_id())
        value = z3.simplify(self._with_known_values(term))
        if z3.is_int_value(value):
            return int(value.as_long())
        if z3.is_true(value) or z3.is_false(value):
            return bool(z3.is_true(value))
        return None

    def known_facts(self, terms: Sequence[z3.ExprRef]) -> list[z3.ExprRef]:
        """What is stated of the known calls that *terms*, or a fact of the
        base context, read; nothing where the values are withheld
        (`_values_withheld`).

        THE one way a known value reaches the solver, and THE one answer to
        whether a query reads one.  The fact is an equation of a constant and
        a value, so a query that does not read the constant has the same
        answer without it.  Each text a program holds, stated to every
        query, made the cost of verifying it the product of the two."""
        if self._withholding or not self._known_values:
            return []
        read = self._ids_in(list(terms), set(self._known_values))
        return [term == value for at, (term, value)
                in self._known_values.items()
                if at in read or at in self._known_in_base]

    @contextlib.contextmanager
    def _values_withheld(self) -> Iterator[None]:
        """Ask every query in the block with no known value stated: the
        known calls are then stand-ins that nothing ties to another call."""
        saved = self._withholding
        self._withholding = True
        try:
            yield
        finally:
            self._withholding = saved

    def _with_known_values(self, term: z3.ExprRef) -> z3.ExprRef:
        """*term* with the value of each known call in its place."""
        return z3.substitute(term, *self._known_values.values())

    def reads_unknown(self, term: z3.ExprRef) -> bool:
        """Whether *term* reads a stand-in that no known value is stated of,
        so that a model of it says nothing about a run."""
        return self._mentions_stand_in(self._with_known_values(term))

    def _known_verdict(
        self, goal: z3.ExprRef, assumptions: list[z3.ExprRef], *,
        in_range: bool, builtin_call: bool,
    ) -> SmtResult:
        """`check_valid`'s answer: THE one place that says what a known
        call's value may change (#509, spec §6.4.2).

        *goal* is asked with the values withheld first (`_values_withheld`),
        by the path every goal takes, and what is proved so is proved.
        Anything else is asked again with the values stated, and an answer
        that is not a proof is the answer.  Where the premises state every
        value themselves (`_premises_state`) there is one question, not two.

        A proof the values make is a proof where the premises hold together.
        Where they contradict each other, every goal is proved, and the
        proof stands only where no run reaches the goal (`_never_reached`)
        and the goal is not wrong whatever the known calls return: a goal
        the question asked without the values refutes, as it is written and
        with the known values put in, is refused there.  Where a run may
        reach it, the answer is the one the question asked without the
        values gives.  Whether the premises hold together may be left
        unanswered, and the goal is then neither.

        The precondition of a built-in's call (*builtin_call*) is asked one
        question before these.  One that no value of the call's arguments
        meets is refused wherever the call is written
        (`_no_value_meets`)."""
        def ask(of: z3.ExprRef) -> SmtResult:
            return self._offered_verdict(of, assumptions, in_range=in_range)

        if not self._known_values and not builtin_call:
            return ask(goal)
        at_values = self._with_known_values(goal)
        if builtin_call and self._no_value_meets(at_values):
            stated = ask(goal)
            return (stated if stated.status == "violated"
                    else self._wrong_in_dead_code())
        with self._premises(goal, assumptions, Offered.DISCLOSED,
                            in_range=in_range) as values:
            pass
        if not values:
            return ask(goal)

        with self._values_withheld():
            withheld = self._withheld_verdict(
                goal, assumptions, in_range=in_range)
        if withheld.status == "verified" or self._premises_state(
                values, goal, assumptions, in_range=in_range):
            return withheld
        stated = ask(goal)
        if stated.status != "verified":
            return stated
        with self._premises(goal, assumptions, Offered.ESTABLISHED,
                            in_range=in_range):
            together = self.solver.check()
        if together == z3.unknown:
            return SmtResult(status="unknown")
        if together == z3.sat:
            return stated

        with self._values_withheld():
            wrong = withheld.status == "violated" and (
                at_values.eq(goal) or self._withheld_verdict(
                    at_values, assumptions,
                    in_range=in_range).status == "violated")
            if wrong:
                with self._premises(at_values, assumptions,
                                    Offered.ESTABLISHED, in_range=in_range):
                    self.solver.add(at_values)
                    never_right = self.solver.check() == z3.unsat
        if not wrong:
            if self._never_reached():
                return stated
            # Refuted as it is written alone, it is right at the known
            # values for some input, so no text says that none makes it so.
            return (SmtResult(status="violated")
                    if withheld.status == "violated" else withheld)
        # Right for some input, were the code to run, it is refused with no
        # text that says none makes it right, and no input shown, since none
        # gets there.
        return (self._wrong_in_dead_code() if never_right
                else SmtResult(status="violated"))

    def _premises_state(
        self, values: list[z3.ExprRef], goal: z3.ExprRef,
        assumptions: list[z3.ExprRef], *, in_range: bool,
    ) -> bool:
        """Whether the established premises of *goal*, asked with the values
        withheld, hold each equation of *values* (`known_facts`) already: a
        branch's condition, an `assert` or a `requires` that says what the
        call returns.  Stating them then adds nothing to any question asked
        of the goal, and one that ran out of its budget would run out again.

        Read off the premises as they are written: the equation either way
        round, a `Bool` or its negation, alone or as a conjunct.  A premise
        that only implies a value is not one, and the goal is asked twice."""
        if any(side.get_id() in self._known_only
               for value in values for side in value.children()):
            return False
        with self._values_withheld(), self._premises(
                goal, assumptions, Offered.ESTABLISHED, in_range=in_range):
            stack = list(self.solver.assertions())
        enabled = {t.get_id() for t in self._enabled_trackers()}
        # Each term is held beside its id, which Z3 gives to a later term
        # once this one is collected.
        held: dict[int, z3.ExprRef] = {}
        while stack:
            fact = stack.pop()
            held[fact.get_id()] = fact
            if z3.is_and(fact):
                stack.extend(fact.children())
            elif z3.is_implies(fact) and fact.arg(0).get_id() in enabled:
                stack.append(fact.arg(1))
        return all(any(form.get_id() in held for form in _forms(value))
                   for value in values)

    def _no_value_meets(self, precondition: z3.ExprRef) -> bool:
        """Whether no value of a call's arguments meets *precondition*, a
        built-in's over them with the known values in place.

        The precondition is asked with what the types of the values it reads
        state (`note_type_facts`) and nothing else: no `requires`, branch,
        `assume` or contract, so the answer is the same wherever the call is
        written.  A question with no answer is no."""
        asked = self._unmeetable.get(precondition.get_id())
        if asked is None:
            simple = z3.simplify(precondition)
            none_does = z3.is_false(simple)
            if not (none_does or z3.is_true(simple)):
                run = WatchedSolver()
                run.set("timeout", self._timeout_ms)
                run.add(precondition, *self._facts_of_types(precondition))
                none_does = run.check() == z3.unsat
            asked = (precondition, none_does)
            self._unmeetable[precondition.get_id()] = asked
        return asked[1]

    def note_type_facts(
        self, term: z3.ExprRef, facts: Iterable[z3.ExprRef],
    ) -> None:
        """Record *facts* as what its type states of *term*, for
        `_no_value_meets`: of a parameter, all its declared type does, and
        of a value the program computes, what the base of its type does.  A
        refinement in a function's return type is that function's contract.
        THE one writer of the record.  A fact written where it is assumed is
        recorded there (`assume`'s *of_type*); a stand-in's and a
        parameter's are recorded as the one function that states them gives
        them (`_base_facts`, `ContractVerifier._declared_type_facts`).
        None is recorded of what a pattern binds, whose term may be read
        where another binder gives it another type.  A fact that is not
        recorded refuses no call."""
        self._facts_of_type.setdefault(term.get_id(), (term, {}))[1].update(
            (fact.get_id(), fact) for fact in facts)

    def _facts_of_types(self, term: z3.ExprRef) -> list[z3.ExprRef]:
        """The facts recorded of the values *term* reads, and of those the
        facts read, with the known values in place.  One over every element
        of a value is left out: a question that holds one is seldom
        answered."""
        facts: list[z3.ExprRef] = []
        read: set[int] = set()
        terms = [term]
        while terms:
            more = self._ids_in(terms, set(self._facts_of_type)) - read
            read |= more
            terms = [self._with_known_values(fact) for at in sorted(more)
                     for fact in self._facts_of_type[at][1].values()
                     if not _holds_a_quantifier(fact)]
            facts += terms
        return facts

    def _withheld_verdict(
        self, goal: z3.ExprRef, assumptions: list[z3.ExprRef], *,
        in_range: bool,
    ) -> SmtResult:
        """What `_values_withheld` answers of *goal*: the answer where no
        value is known.  A query that reads a term it would not have then
        (`_known_only`) is undecided."""
        if self._ids_in([goal, *assumptions, *self._path_conditions],
                        self._known_only):
            return SmtResult(status="opaque")
        return self._offered_verdict(goal, assumptions, in_range=in_range)

    def _wrong_in_dead_code(self) -> SmtResult:
        """The refusal of a goal no input makes right, which the premises
        prove since they contradict each other, with what its text may say
        of the code."""
        return SmtResult(status="violated", refuted=(
            "unreached" if self._never_reached()
            else "assumed" if self._holds_an_assume else "always"))

    def note_assumed(self) -> None:
        """Record that the function holds an `assume`, whose predicate no
        run checks: a refutation beside one asks its author to read it."""
        self._holds_an_assume = True

    def note_required(self, clause: z3.ExprRef) -> None:
        """Record *clause*, a `requires` of the function being verified,
        which every run that enters the body meets (`_never_reached`)."""
        self._required.append(clause)

    def _never_reached(self) -> bool:
        """Whether no run reaches the point a query is asked at (#509): the
        branches entered there, the function's `requires` and the known
        values contradict one another.

        Those hold in every run that is there.  Nothing else is read: a fact
        may rest on an `assume`, which no run checks, and one proved from
        such a fact says no more of a run than it does."""
        held = [*self._entered, *self._required]
        run = WatchedSolver()
        run.set("timeout", self._timeout_ms)
        run.add(*held, *self.known_facts(held))
        return bool(run.check() == z3.unsat)

    def known_form(self, node: ast.Expr, env: SlotEnv) -> bool:
        """Whether *node*, read in *env*, is a form whose value is known: THE
        one answer to that question (spec §6.4.2).

        A literal of a type a qualifying built-in takes is; a slot or
        `@T.result` is where it is bound to a known form, which its binding
        says; and a built-in's call or an operator is over those.
        Anything else is not, whatever its term folds to: an `if`, a block, or
        a user function's result, which is what its contract says and no
        more.  A binder asks this of the expression it binds, and records the
        answer (`SlotEnv.push`, `set_result_var`)."""
        return all(self._known_part(part, env) for part in fold.walk(node))

    def _known_part(self, part: ast.Node, env: SlotEnv) -> bool:
        """Whether the one node *part* of a form keeps it known."""
        if isinstance(part, ast.FnCall):
            return self._resolves_to_builtin(part.name)
        if isinstance(part, ast.SlotRef):
            return env.known(
                naming.slot_ref_key(part, self._alias_env), part.index)
        if isinstance(part, ast.ResultRef):
            return self._result_known
        return isinstance(part, (
            ast.StringLit, ast.IntLit, ast.BoolLit, ast.BinaryExpr,
            ast.UnaryExpr, ast.TypeExpr))

    def last_is_known(self, block: ast.Block) -> bool:
        """Whether the last expression of the translated *block* is a known
        form, read where its statements leave it: what `@T.result` is bound to
        where *block* is a function's body.  A block written as an argument
        is no known form itself (`known_form`)."""
        return self._known_lasts.get(id(block), False)

    def bind_let(
        self, stmt: ast.LetStmt, type_name: str, term: z3.ExprRef,
        env: SlotEnv,
    ) -> SlotEnv:
        """*env* past the `let` *stmt*, whose value's term is *term*.

        A refined binder reads the value the guard at the bind establishes
        (#1696; `guarded_binding`), whatever its value: the post-fact rule
        (#1695), so a refused or guarded bind's predicate holds for the rest
        of its scope (#1563), and an unguarded one's (no guard:
        `ContractVerifier._table_guards_refinement`) does not.  What the
        guard lets through is a value of its own, and is not known."""
        bound = self.guarded_binding(stmt.value, term, stmt.type_expr)
        return env.push(type_name, bound, known=(
            bound is term and self.known_form(stmt.value, env)))

    def _builtin_model(
        self, call: ast.FnCall, env: SlotEnv
    ) -> z3.ExprRef | None:
        """The term the model has for a call of a built-in; None where it
        has none, for a built-in or for these arguments.
        """
        # Built-in ability operations `eq` / `compare` (#874).  These are the
        # generic-programming spelling of `==` and the Ordering three-way
        # comparison (spec §9.8); a contract may use them directly
        # (`ensures(eq(@Int.result, 3))`).  They are semantically identical to
        # their operator form, so — one canonical form (#815) — desugar to the
        # SAME canonical AST node codegen's Pass 1.6 (`_rewrite_ability_ops`)
        # emits and re-translate, reusing this module's FP-correct `==` path
        # and the `Ordering` datatype encoding.  Without this the ability-op
        # `FnCall` matched no built-in, fell to the user-fn lookup (which has
        # no `eq` entry), returned None, and demoted the whole contract to
        # Tier 3 (E523) — a `vera check`-green postcondition never statically
        # proved.  A user function that legitimately shadows the name
        # (permitted for `where`-helpers) does not reach here
        # (`_translate_call`), mirroring codegen's
        # `expr.name not in self._fn_sigs` gate.
        if call.name == "eq" and len(call.args) == 2:
            desugared: ast.Expr = ast.BinaryExpr(
                left=call.args[0], op=ast.BinOp.EQ, right=call.args[1],
                span=call.span,
            )
            return self.translate_expr(desugared, env)
        if call.name == "compare" and len(call.args) == 2:
            # The desugar produces `Ordering` nullary ctors (`Less` / `Equal`
            # / `Greater`), stamped with their owner, so each is a term of
            # `Ordering`'s sort whatever the function names (#1414).
            return self._translate_compare(call, env)

        # Built-in: array_length(), and map_size() and set_size() below.  A
        # size is `>= 0` of every value at every point, so the fact is not
        # stamped with the point it is first met at (#1925).
        if call.name == "array_length" and len(call.args) == 1:
            arg = self.translate_expr(call.args[0], env)
            if arg is not None:
                length_fn = self._get_length_fn(arg.sort())
                result = length_fn(arg)
                self.assume_everywhere(result >= 0, of_type=result)
                return result
            return None  # pragma: no cover

        # Built-in: map_size() — uninterpreted, result >= 0
        if call.name == "map_size" and len(call.args) == 1:
            arg = self.translate_expr(call.args[0], env)
            if arg is not None:
                size_fn = z3.Function(
                    "map_size", arg.sort(), z3.IntSort(),
                )
                result = size_fn(arg)
                self.assume_everywhere(result >= 0, of_type=result)
                return result
            return None  # pragma: no cover

        # Built-in: map_contains() — returns Bool (uninterpreted)
        if call.name == "map_contains" and len(call.args) == 2:
            return None  # opaque to verifier

        # Built-in: set_size() — uninterpreted, result >= 0
        if call.name == "set_size" and len(call.args) == 1:
            arg = self.translate_expr(call.args[0], env)
            if arg is not None:
                size_fn = z3.Function(
                    "set_size", arg.sort(), z3.IntSort(),
                )
                result = size_fn(arg)
                self.assume_everywhere(result >= 0, of_type=result)
                return result
            return None  # pragma: no cover

        # Built-in: set_contains() — returns Bool (uninterpreted)
        if call.name == "set_contains" and len(call.args) == 2:
            return None  # opaque to verifier

        # Built-in: abs()
        if call.name == "abs" and len(call.args) == 1:
            arg = self.translate_expr(call.args[0], env)
            if arg is not None:
                import z3 as z3mod
                return z3mod.If(arg >= 0, arg, -arg)
            return None  # pragma: no cover

        # Built-in: min()
        if call.name == "min" and len(call.args) == 2:
            a = self.translate_expr(call.args[0], env)
            b = self.translate_expr(call.args[1], env)
            if a is not None and b is not None:
                import z3 as z3mod
                return z3mod.If(a <= b, a, b)
            return None  # pragma: no cover

        # Built-in: max()
        if call.name == "max" and len(call.args) == 2:
            a = self.translate_expr(call.args[0], env)
            b = self.translate_expr(call.args[1], env)
            if a is not None and b is not None:
                import z3 as z3mod
                return z3mod.If(a >= b, a, b)
            return None  # pragma: no cover

        # Built-in: nat_to_int() — identity (both IntSort in Z3)
        if call.name == "nat_to_int" and len(call.args) == 1:
            return self.translate_expr(call.args[0], env)

        # Built-in: string_length() (#802).  Vera's runtime string_length counts
        # UTF-8 *bytes*, but Z3's Length over z3.String counts Unicode *code
        # points* — they disagree on every multibyte character (e.g. "é" is 1
        # code point but 2 bytes), so z3.Length proved false contracts at Tier 1.
        # A string LITERAL's length is the number the built-in returns for it
        # (`vera.evaluate`), a plain numeral that no refutation is withheld
        # over; one with no value there (a lone surrogate, or a text past the
        # evaluator's limit) has no term.  For any other argument no
        # byte-length operator exists in Z3's string theory, so there is no
        # term here, and `_known_call` answers where the argument is known.
        if call.name == "string_length" and len(call.args) == 1:
            arg_node = call.args[0]
            if isinstance(arg_node, ast.StringLit):
                length = evaluate.value("string_length", (arg_node.value,))
                return None if length is None else z3.IntVal(length)
            return None

        # Built-ins: string_contains / string_starts_with / string_ends_with
        # Z3's native string theory encodes these exactly.
        # string_contains(haystack, needle) → Contains(haystack, needle)
        # string_starts_with(s, prefix)     → PrefixOf(prefix, s)
        # string_ends_with(s, suffix)       → SuffixOf(suffix, s)
        if call.name == "string_contains" and len(call.args) == 2:
            haystack = self.translate_expr(call.args[0], env)
            needle = self.translate_expr(call.args[1], env)
            if haystack is not None and needle is not None:
                return z3.Contains(haystack, needle)
            return None  # pragma: no cover

        if call.name == "string_starts_with" and len(call.args) == 2:
            s = self.translate_expr(call.args[0], env)
            prefix = self.translate_expr(call.args[1], env)
            if s is not None and prefix is not None:
                return z3.PrefixOf(prefix, s)
            return None  # pragma: no cover

        if call.name == "string_ends_with" and len(call.args) == 2:
            s = self.translate_expr(call.args[0], env)
            suffix = self.translate_expr(call.args[1], env)
            if s is not None and suffix is not None:
                return z3.SuffixOf(suffix, s)
            return None  # pragma: no cover

        # Built-ins: float_is_nan / float_is_infinite — soundly modelled now that
        # Float64 is a FloatingPoint sort (#797), via fpIsNaN / fpIsInf.  (Pre-
        # #797, Float64 was Z3 Real, which has no NaN/Inf, so returning a Boolean
        # would have been unsound and these were deferred to Tier 3.)
        if call.name == "float_is_nan" and len(call.args) == 1:
            x = self.translate_expr(call.args[0], env)
            # Guard on FPRef, not just non-None: z3.fpIsNaN raises on a non-FP
            # term, which would bypass the Tier-3 fallback.  The checker types
            # the arg as @Float64 (so a non-FP term is currently unreachable),
            # but this mirrors the FP-vs-non-FP guard in _translate_binary so
            # any non-FP term degrades to Tier 3 rather than crashing.
            return z3.fpIsNaN(x) if isinstance(x, z3.FPRef) else None
        if call.name == "float_is_infinite" and len(call.args) == 1:
            x = self.translate_expr(call.args[0], env)
            return z3.fpIsInf(x) if isinstance(x, z3.FPRef) else None

        # Built-ins: pi() / e() / nan() / infinity() — Float64 constants, each
        # the literal of the value its record holds, which is the one code
        # generation writes (#2158, #797).
        constant = constant_value(call.name)
        if constant is not None:
            return z3.FPVal(constant, _FLOAT64_SORT)

        # Built-in: float_clamp(v, lo, hi) → f64.min(f64.max(v, lo), hi) (#807).
        # Pure Float64, so modeled unconditionally — Z3 reasons reliably over the
        # FP sort here (unlike the Int↔Float conversions below).  Must mirror the
        # codegen ORDER exactly, max-then-min: within the declared domain
        # `lo <= hi` the order still decides a zero's sign (`lo = 0.0`,
        # `hi = -0.0` satisfies it, and max-then-min gives -0.0 where
        # min-then-max gives 0.0).  The domain is obligated above
        # (`_check_builtin_clause`, #1978) and NOT assumed here: outside it the
        # call traps, and this term is the value of no run.  Uses the faithful
        # WASM min/max helpers, NOT z3.fpMin/fpMax which diverge on NaN/±0.
        if call.name == "float_clamp" and len(call.args) == 3:
            v = self.translate_expr(call.args[0], env)
            lo = self.translate_expr(call.args[1], env)
            hi = self.translate_expr(call.args[2], env)
            if (isinstance(v, z3.FPRef)
                    and isinstance(lo, z3.FPRef)
                    and isinstance(hi, z3.FPRef)):
                return _wasm_fp_min(_wasm_fp_max(v, lo), hi)
            return None

        # Built-in: int_to_float(n) → f64.convert_i64_s (#807).  Modeled as
        # fpToFP(RNE, ToReal(n)) — round-nearest-ties-to-even, matching the
        # runtime conversion — but ONLY for a CONCRETE (constant-foldable)
        # argument.  Z3's symbolic Int↔Real↔FP reasoning is unreliable: it
        # returns spurious `sat` counterexamples that don't satisfy their own
        # constraints (non-deterministically across timeouts), so a symbolic
        # argument defers to a sound Tier 3 rather than risk a false
        # discharge/refutation.  (int_to_float is total — no trap — so no
        # obligation is needed; out-of-i64 n cannot occur at runtime, and the
        # over-approximation is sound for the concrete case we model.)
        if call.name == "int_to_float" and len(call.args) == 1:
            n = self.translate_expr(call.args[0], env)
            if not isinstance(n, z3.ArithRef) or n.sort() != z3.IntSort():
                return None
            ns = z3.simplify(n)
            if not z3.is_int_value(ns):
                return None  # symbolic → Tier 3
            return z3.simplify(
                z3.fpToFP(z3.RNE(), z3.ToReal(ns), _FLOAT64_SORT)
            )

        # Built-in: float_to_int(x) → i64.trunc_f64_s (#807).  Partial: traps on
        # NaN / ±Inf / out-of-i64-range, so the verifier ALSO emits a domain
        # obligation (E529) at each site.  Here we model only the VALUE, and only
        # for a CONCRETE, finite, in-range argument — computed exactly as the
        # truncated-toward-zero integer (Python int() on the exact rational of
        # the FP literal).  A symbolic argument (Z3's FP↔Real reasoning is
        # unreliable — see int_to_float above) or a NaN/Inf/out-of-range literal
        # (no integer value; the obligation flags it, the runtime traps) returns
        # None → Tier 3.
        if call.name == "float_to_int" and len(call.args) == 1:
            x = self.translate_expr(call.args[0], env)
            if not isinstance(x, z3.FPRef):
                return None
            xs = z3.simplify(x)
            if not z3.is_fp_value(xs):
                return None  # symbolic → Tier 3
            if (z3.is_true(z3.simplify(z3.fpIsNaN(xs)))
                    or z3.is_true(z3.simplify(z3.fpIsInf(xs)))):
                return None  # no integer value; obligation flags, runtime traps
            real = z3.simplify(z3.fpToReal(xs))
            if not z3.is_rational_value(real):
                return None  # pragma: no cover — finite FP → rational
            truncated = int(real.as_fraction())  # toward zero
            if not (_I64_MIN <= truncated <= _I64_MAX):
                return None  # out of range; obligation flags, runtime traps
            return z3.IntVal(truncated)

        # Built-in: byte_to_int() — identity (both IntSort in Z3)
        if call.name == "byte_to_int" and len(call.args) == 1:
            return self.translate_expr(call.args[0], env)

        return None

    def check_call_site(
        self, call: CallNode, env: SlotEnv,
    ) -> None:
        """Obligate *call*'s precondition at this site, in *env* (#1480 review).

        The verifier's primitive-operation walk calls this at every call it
        reaches, and it reaches every evaluated expression: an argument of a
        built-in the SMT layer does not model, a closure or quantifier body, an
        interpolated part, a `handle` body, an effect operation's argument, the
        statements after a `let` whose value does not translate, an arm under
        a scrutinee that does not.  Translation checks a call's precondition
        too, as a side effect of translating the call, but translation stops
        early at each of those, so it cannot be what obligates a call.

        The outcome goes to the three lists every call-site precondition uses,
        with their dedup, so a call both reach is one record: a built-in's
        declared clause (`_check_builtin_clause`), or a user callee's
        `requires` (`_check_callee_precondition`).  An effect operation the
        library defines owes its definition's clause (#1502), and only this
        check asks for it: translation gives the operation no term.  A call
        with neither — any other built-in or operation — obligates nothing
        here; its arguments are the walk's to reach.

        Every check made here is one #1480 records, so none of them refuses
        on a value the verifier cannot state (§6.4.2): over a placeholder
        for an effect operation's result, a `let` whose value does not
        translate or an arm's binder under a scrutinee that does not, a
        precondition that some value of the placeholder satisfies is the
        E532 demotion, with the callee's own check behind it
        (`_rests_on_unknown`), and an `assume` about the value discharges
        it.  A precondition false for every such value is E501.  E532 is
        also what an argument the walk cannot read at all gets: a binder of
        a closure, a quantifier's predicate or a handler clause, whose scope
        the walk enters without its values.
        """
        info: Any
        if isinstance(call, ast.QualifiedCall):
            contract = contract_owed(call)
            if contract is not None:
                self._check_builtin_clause(contract, call, env)
            return
        if not isinstance(call, ast.FnCall):
            return
        if self._resolves_to_builtin(call.name):
            contract = call_contract(call.name)
            if contract is not None:
                self._check_builtin_clause(contract, call, env)
            return
        if self._fn_lookup is None:  # pragma: no cover — resolved above
            return
        info = self._fn_lookup(call.name)
        if info is None:
            return
        self._check_callee_precondition(info, call.name, call.args, call, env)

    def _check_callee_precondition(
        self,
        callee_info: Any,
        callee_name: str,
        args: tuple[ast.Expr, ...],
        call_node: ast.FnCall | ast.ModuleCall,
        env: SlotEnv,
        *,
        for_result: bool = False,
    ) -> tuple[Any, list[z3.ExprRef]] | None:
        """The precondition half of `_translate_call_with_info`, for a call
        the walk reaches whether or not translation does.

        The same gates, in the same order, with the same records: a callee
        with only `requires(true)` obligates nothing; a generic callee with
        no clone to read, and an argument that does not translate (#882),
        demote (E532); otherwise each precondition is checked against the
        translated arguments.

        Returns the callee the call instantiates and its arguments' terms,
        or None where one of them cannot be read.  A callee with nothing to
        check is read only *for_result*, where the caller names the result
        by them (#2107).
        """
        has_nontrivial_pre = any(
            isinstance(c, ast.Requires)
            and not (isinstance(c.expr, ast.BoolLit) and c.expr.value)
            for c in callee_info.contracts
        )
        if not (has_nontrivial_pre or for_result):
            return None
        written = callee_info
        shown: dict[int, ast.Requires] | None = None
        if callee_info.forall_vars:
            # #1468: a generic callee's precondition is its clone's at the
            # call's instantiation (`vera.typed`), checked as a monomorphic
            # callee's is; with no clone to read, the call demotes.  Each
            # record names the precondition as the generic writes it, the
            # clause its runtime check is emitted for.
            concrete = self._instantiated_callee(callee_info, call_node)
            if concrete is None:
                if has_nontrivial_pre:
                    self._record_call_demotion(
                        callee_info, callee_name, call_node)
                return None
            if has_nontrivial_pre:
                shown = dict(zip(
                    (id(c) for c in concrete.contracts
                     if isinstance(c, ast.Requires)),
                    (c for c in callee_info.contracts
                     if isinstance(c, ast.Requires)), strict=True))
            callee_info = concrete
        if len(args) != len(callee_info.param_type_exprs):
            return None
        zero_size = self._zero_size_params(callee_info)
        z3_args = self._translate_call_args(args, env, zero_size)
        if z3_args is None:
            if has_nontrivial_pre:
                self._record_call_demotion(written, callee_name, call_node)
            return None
        if has_nontrivial_pre:
            with self.at_run_point(call_node):  # #1925
                self._check_call_preconditions(
                    callee_info, callee_name, z3_args, call_node, zero_size,
                    shown=shown, env=env,
                )
        return callee_info, z3_args

    def _instantiated_callee(
        self, generic: Any, call_node: ast.FnCall | ast.ModuleCall,
    ) -> Any:
        """The :class:`FunctionInfo` of the clone the generic call
        *call_node* calls, whose contract is *generic*'s at the call's
        instantiation (#1468), or ``None`` where no typed program names one
        (a generic's own template is verified with its calls uninstantiated).
        The verifier binds :attr:`_generic_callee_hook`."""
        hook = self._generic_callee_hook
        return hook(generic, call_node) if hook is not None else None

    def _violation_clause(
        self, callee_info: Any, precondition: ast.Expr | None,
        call_node: CallNode, goal: z3.ExprRef,
        env: SlotEnv | None, counterexample: Counterexample | None,
    ) -> str | None:
        """The E501 fix's clause for a refuted call (#1858), asked of
        :attr:`_violation_clause_hook` here, where the solver holds the
        caller's premises and the path conditions hold the call's branch;
        ``None`` with no hook, no env or no precondition."""
        hook = self._violation_clause_hook
        if hook is None or env is None or precondition is None:
            return None
        return hook(self, callee_info, precondition, call_node, goal, env,
                    counterexample)

    def _check_builtin_clause(
        self, contract: CallContract, call: ast.FnCall | ast.QualifiedCall,
        env: SlotEnv,
    ) -> dict[int, z3.ExprRef | None]:
        """Obligate *contract*, the clause a call of this built-in owes, at
        this call site (#1480).

        The clause is :func:`vera.builtin_domains.call_contract`'s, with the
        call's actual arguments substituted for its parameters and the
        result translated in the CALLER's scope — so a literal string's byte
        length is exact (#802) and a slot's facts are the caller's.  Each
        argument the clause names is translated once, before it, as a user
        callee's arguments are, and every reference to its parameter reads
        that term: translated where it is named, an argument named twice
        that calls such a built-in itself doubled the checks at each level
        of nesting (#1731).  An argument the clause does not name is not
        asked for, so one with no term does not demote the call.  The
        outcome goes to the same three lists every call-site precondition
        uses: a discharge (recorded, since the check is inline here), a
        violation (E501, on any outcome but a proof — as a user callee's),
        or a demotion when the clause cannot be stated (E532).

        Returns the term of each argument the clause names, by the
        argument's node.
        """
        if len(call.args) != len(contract.params):
            return {}
        callee_name = (f"{call.qualifier}.{call.name}"
                       if isinstance(call, ast.QualifiedCall) else call.name)
        predicate = substitute_parameters(
            contract.requires.expr, contract.params, call.args,
            contract.aliases, contract.forall_vars,
        )
        goal, terms = (self._translate_clause(predicate, call.args, env)
                       if predicate is not None else (None, {}))
        if goal is None or goal.sort() != z3.BoolSort():
            self._record_call_demotion_for(
                callee_name, call, contract.requires)
            return terms
        with self._about_call(contract.requires, call):
            result = self.check_valid(goal, [], builtin_call=True)
        if result.status == "verified":
            if not any(ok.precondition is contract.requires
                       and _same_call_site(ok.call_node, call)
                       for ok in self._call_discharges):
                self._call_discharges.append(CallDischarge(
                    callee_name=callee_name, call_node=call,
                    precondition=contract.requires,
                ))
            return terms
        if result.status in ("disclosed", "ended", "opaque"):
            # Holds only from a withheld fact (the #1363 rule
            # `_check_call_preconditions` applies to a user callee), or is
            # refuted only over a value the verifier cannot state
            # (`_check_refutation`'s ``opaque``): a demotion, never a proof
            # and never a violation.  The check at the call is the
            # guarantee, and an `assume` about the value still discharges
            # it.
            self._record_call_demotion_for(
                callee_name, call, contract.requires,
                ended=result.status == "ended")
            return terms
        if not any(v.precondition is contract.requires
                   and _same_call_site(v.call_node, call)
                   for v in self._call_violations):
            with self._about_call(contract.requires, call):
                clause = self._violation_clause(
                    None, predicate, call, goal, env, result.counterexample)
            self._call_violations.append(CallViolation(
                callee_name=callee_name, call_node=call,
                precondition=contract.requires,
                counterexample=result.counterexample,
                clause=clause,
                refuted=result.refuted,
            ))
        return terms

    def _translate_clause(
        self, predicate: ast.Expr, args: tuple[ast.Expr, ...], env: SlotEnv,
    ) -> tuple[z3.ExprRef | None, dict[int, z3.ExprRef | None]]:
        """*predicate*, a built-in's clause over the call's *args*, with each
        argument it names translated once, and those arguments' terms.  The
        substitution puts the argument's own node at every reference, so the
        node says which term a reference reads."""
        named = {id(node) for node in fold.walk(predicate)}
        terms = {id(arg): self.translate_expr(arg, env)
                 for arg in args if id(arg) in named}
        with self._arguments_read(terms):
            return self.translate_expr(predicate, env), terms

    @contextlib.contextmanager
    def _arguments_read(
        self, terms: Mapping[int, z3.ExprRef | None],
    ) -> Iterator[None]:
        """Read each argument node that *terms* holds as its term there, in
        place of a second translation."""
        outer = self._clause_arguments
        self._clause_arguments = {**outer, **terms}
        try:
            yield
        finally:
            self._clause_arguments = outer

    def _zero_size_params(self, callee_info: Any) -> tuple[bool, ...]:
        """Which of *callee_info*'s formals have NO runtime representation (#1214).

        A zero-size parameter — ``@Unit``, an alias of it, ``Future<Unit>`` —
        carries no information: there is exactly one value, so an argument in
        that position tells the summary nothing that the signature did not
        already say.  It also has no Z3 sort, so ``translate_expr`` returns
        None for it, and the call translator read that None as "this call
        cannot be modelled at all" and dropped the whole summary.  Two
        semantically identical spellings then produced different obligation
        strength: with ``mk(1)`` a refined destructure of the result was a
        provable E505 violation, and with ``mk(())`` — same function, zero-size
        parameter — the same obligation demoted to Tier-3.

        Resolved in the CALLEE's namespace (#1208): the formals are written in
        the module that declared them, so an alias of ``Unit`` there is
        zero-size whatever the importer's same-named alias happens to be.

        One derivation, computed once per call and threaded to both consumers,
        because the argument list and the callee's parameter stack have to drop
        the SAME positions — a mask computed twice could be computed in two
        scopes, and the two sides would then pair argument *i* with formal
        *i+1*.
        """
        with self._callee_namespace(callee_info):
            return tuple(
                erases_to_unit(naming.resolve_type_expr(pte, self._alias_env))
                for pte in callee_info.param_type_exprs
            )

    def _translate_call_args(
        self,
        args: tuple[ast.Expr, ...],
        env: SlotEnv,
        zero_size: tuple[bool, ...],
    ) -> list[z3.ExprRef] | None:
        """Translate every INFORMATIVE actual argument in the caller's env.

        Returns the Z3 argument list, or None if an argument in a non-zero-size
        position uses a construct outside the decidable fragment (#882).
        Shared by the precondition check and the call translator, each of
        which translates the arguments once: a construction is a term of the
        sort of its checked type (#1525), so no second attempt at another
        sort could change the answer.

        A zero-size position is dropped rather than failing the whole list
        (#1214) — see :meth:`_zero_size_params`.  Its argument is still
        translated first, and only its RESULT discarded: the walk is what
        records a nested call's own precondition obligation, and an argument
        that happens to be `Unit`-typed must not make one vanish.
        """
        z3_args: list[z3.ExprRef] = []
        for i, arg_expr in enumerate(args):
            z3_arg = self.translate_expr(arg_expr, env)
            if i < len(zero_size) and zero_size[i]:
                continue
            if z3_arg is None:
                return None
            z3_args.append(z3_arg)
        return z3_args

    @contextlib.contextmanager
    def _callee_contract_scope(
        self, callee_info: Any, call: CallKey,
    ) -> Iterator[None]:
        """Read *callee_info*'s contract for *call*, a call as
        :meth:`_call_key` names it (#2097): in the callee's module
        (:meth:`_callee_namespace`), and as that call's reading.

        `old(State<T>)` and `new(State<T>)` name the state around one call,
        so a clause of the callee's read for two calls is two values, and
        the text of the clause cannot say which.  This scope does, for every
        clause read in it, and :meth:`_reads_digest` is its one reader.  A
        function reading its own contract is in no such scope, so a
        recursive call's state is never the function's own.
        """
        saved = self._contract_call
        self._contract_call = call
        try:
            with self._callee_namespace(callee_info):
                yield
        finally:
            self._contract_call = saved

    @contextlib.contextmanager
    def _callee_namespace(self, callee_info: Any) -> Iterator[None]:
        """Read what *callee_info* wrote in ITS module (#1208, #1225).

        A callee's parameter list and its ``requires`` / ``ensures`` are written
        against the declarations of the module that DECLARED it (spec §8.4.1),
        so BOTH lookups the translation makes belong to that module:

        * its aliases, which name the parameter stack this obligation pushes
          and the ``@T.n`` references that read it.  Rendered against the
          IMPORTER's env instead, two modules that declare the same alias name
          over different bodies make the obligation attach to the wrong
          argument — it either merges two of the callee's parameter stacks (the
          precondition silently vanishes, a false Tier-1) or splits one (a
          spurious E501);
        * its functions, which the bare names the contract CALLS resolve
          through.  Resolved against the importer's registry instead, a
          `requires(@Int.0 < cap(0))` was read using the IMPORTER's ``cap`` —
          `vera verify` proved a precondition the callee does not have, and
          `vera run` trapped on the one it does.

        One record, applied and restored together, because a scope that swapped
        one of them and not the other is exactly the bug: the contract would be
        half in its own module and half in this one.  The saved record is the
        fallback too, so an unpinned callee reads in the scope in force here
        rather than reverting to the entry program's.

        Scoped exactly to the callee-contract translation: the ACTUAL arguments
        are translated before this is entered, in the caller's own env, because
        they are the caller's expressions.
        """
        if self._callee_scope_lookup is None:
            yield
            return
        saved = CalleeScope(self._alias_env, self._fn_lookup)
        scope = self._callee_scope_lookup(callee_info, saved)
        self._apply_scope(scope)
        try:
            yield
        finally:
            self._apply_scope(saved)

    def _apply_scope(self, scope: CalleeScope) -> None:
        """Put both halves of *scope* in force at once (#1208)."""
        self._alias_env, self._fn_lookup = scope.alias_env, scope.fn_lookup

    def _build_callee_env(
        self,
        callee_info: Any,
        z3_args: list[z3.ExprRef],
        zero_size: tuple[bool, ...],
        call_node: ast.FnCall | ast.ModuleCall,
        env: SlotEnv,
    ) -> SlotEnv | None:
        """Build the callee's SlotEnv by pushing each parameter's Z3 argument
        in declaration order (#882 helper).

        A call binds each parameter to its argument, so what the callee's
        contract reads there is known where the argument is, in the
        caller's *env* (spec §6.4.2).

        The parameter names are rendered in the CALLEE's namespace (#1208, see
        :meth:`_callee_namespace`) — they key the stack every reference in
        the callee's contract resolves against.

        *zero_size* is :meth:`_zero_size_params`' mask, and the formals it
        marks are dropped here exactly as ``_translate_call_args`` dropped
        their arguments (#1214) — the two must drop the same positions or the
        ``zip`` below pairs argument *i* with formal *i+1*.  Dropping a formal
        cannot disturb any other parameter's De Bruijn index: a slot stack is
        keyed by the parameter's type name, so removing a zero-size formal
        empties only its own stack.

        Returns None if a parameter type expression has no slot name (a shape
        the checker rules out; guarded for safety).
        """
        callee_env = SlotEnv()
        informative = [
            (pte, self.known_form(arg, env)) for i, (pte, arg) in enumerate(
                zip(callee_info.param_type_exprs, call_node.args))
            if not (i < len(zero_size) and zero_size[i])
        ]
        with self._callee_namespace(callee_info):
            for (param_te, known), z3_arg in zip(informative, z3_args):
                slot_name = self._type_expr_to_slot_name(param_te)
                if slot_name is None:  # pragma: no cover
                    return None
                callee_env = callee_env.push(slot_name, z3_arg, known=known)
        return callee_env

    def _about_call(
        self, precondition: ast.Contract, call: ast.Node,
    ) -> ContextManager[None]:
        """The scope of a question about *precondition* at *call* (#2145)."""
        if self._about_call_hook is None:
            return contextlib.nullcontext()
        return self._about_call_hook(precondition, call)

    def _check_call_preconditions(
        self,
        callee_info: Any,
        callee_name: str,
        z3_args: list[z3.ExprRef],
        call_node: ast.FnCall | ast.ModuleCall,
        zero_size: tuple[bool, ...],
        env: SlotEnv,
        shown: Mapping[int, ast.Requires] | None = None,
    ) -> bool:
        """Check each of the callee's preconditions at this call site.

        Returns True when every non-trivial precondition is discharged (or the
        callee has none), False when one is violated (E501 recorded), cannot
        be translated, or holds only from a disclosed fact (E532 demotion
        recorded for both — neither is a violation).  Shared by the modelled-return
        path and the #882 opaque-return path so both check the obligation with
        identical dedup semantics.

        Each precondition is translated under the call's binding (#1706), as
        the postcondition is: a `match` on a parameter assumes its binders'
        declared-type facts about the scrutinee as it translates, and inside
        the call that scrutinee is the argument's term, so outside the binding
        the facts discharged the argument's own obligation and this check.
        Every path that checks a precondition comes through here, so the one
        push covers them all.

        *shown* maps a generic call's clone's preconditions to the
        generic's own (#1468): each is checked as the clone states it and
        recorded as the generic writes it.

        Both callers check it at the call's run point (`at_run_point`,
        #1925): after the arguments, before the body, so a fact the
        precondition's own translation learns (a call written inside it,
        and that call's `ensures`) is read by the call's own row.
        """
        callee_env = self._build_callee_env(
            callee_info, z3_args, zero_size, call_node, env)
        if callee_env is None:  # pragma: no cover
            return False
        call = self._call_key(call_node, z3_args, env)

        binding: z3.ExprRef | None = None
        bound = False
        for contract in callee_info.contracts:
            if not isinstance(contract, ast.Requires):
                continue
            # Skip trivial requires(true)
            if isinstance(contract.expr, ast.BoolLit) and contract.expr.value:
                continue
            recorded = (shown.get(id(contract), contract) if shown is not None
                        else contract)
            if not bound:
                binding = self._call_binding(
                    callee_info, call_node, call_node.args, z3_args, zero_size)
                bound = True
            # #1208: the precondition is the CALLEE's expression, so its
            # `@T.n` references resolve in the callee's namespace — the same
            # one `_build_callee_env` keyed the stack under.
            with self._callee_contract_scope(callee_info, call), \
                    self._call_bound(binding):
                z3_pre = self.translate_expr(contract.expr, callee_env)
            if z3_pre is None:
                # The precondition itself uses a construct outside the
                # decidable fragment.  Demote loudly to Tier-3 rather than
                # silently dropping the obligation (#882): the arguments
                # translated, so this is a real call-pre obligation we simply
                # can't discharge statically.
                self._record_call_demotion_for(
                    callee_name, call_node, recorded,
                )
                return False
            # Check validity: solver state already has caller's assumptions
            with self._about_call(recorded, call_node):
                result = self.check_valid(z3_pre, [])
            if result.status in ("disclosed", "ended"):
                # #1363 (PR review): the precondition HOLDS — just only from a
                # fact withheld from the first attempt: one this run disclosed
                # as neither proved nor guarded, or one that ended before the
                # call (#2074).  There is no violating model, so recording a
                # CallViolation would emit E501, a definite "precondition
                # violated", from a run that found no violation: the opposite
                # misattribution from claiming Tier 1, and equally wrong.  It
                # takes the same Tier-3 E532 demotion an untranslatable
                # precondition takes, so the call keeps its runtime guard.
                self._record_call_demotion_for(
                    callee_name, call_node, recorded,
                    ended=result.status == "ended",
                )
                return False
            if result.status == "opaque":
                # Refuted only over a value the verifier cannot state, and
                # not false for every value it could take
                # (`_check_refutation`, #1696 R4): the callee's own check
                # stands behind the call, so it is the E532 demotion, in a
                # function body as in every other position.  #804's rule,
                # which kept a body's call strict over an opaque value, is
                # retired: a stand-in's model value is not a run.
                self._record_call_demotion_for(
                    callee_name, call_node, recorded,
                )
                return False
            if result.status != "verified":
                # The same call site is translated more than once per
                # function (the @Nat-subtraction walker re-translates
                # let RHSes, branch conditions, and subtraction
                # operands to rebuild its state) — and for some sites,
                # e.g. inside an ExprStmt, the walker is the ONLY
                # translator.  Dedup keeps exactly one violation per
                # (call site, precondition) regardless of how many
                # passes visit it (#727).  The site is keyed by SPAN,
                # not node identity, as `_same_call_site` is.  Spanless
                # nodes fall back to object identity rather than
                # colliding on None.
                already = any(
                    v.precondition is recorded
                    and (
                        v.call_node.span == call_node.span
                        if (
                            v.call_node.span is not None
                            and call_node.span is not None
                        )
                        else v.call_node is call_node
                    )
                    for v in self._call_violations
                )
                if not already:
                    with self._about_call(recorded, call_node):
                        clause = self._violation_clause(
                            callee_info, contract.expr, call_node, z3_pre,
                            env, result.counterexample)
                    self._call_violations.append(CallViolation(
                        callee_name=callee_name,
                        call_node=call_node,
                        precondition=recorded,
                        counterexample=result.counterexample,
                        clause=clause,
                        refuted=result.refuted,
                    ))
                return False
            # #1695: a discharged precondition is a record too, so the
            # call's `call_pre` row has its record (Tier 1).
            if not any(ok.precondition is recorded
                       and _same_call_site(ok.call_node, call_node)
                       for ok in self._call_discharges):
                self._call_discharges.append(CallDischarge(
                    callee_name=callee_name, call_node=call_node,
                    precondition=recorded,
                ))
        return True

    def _translate_call_with_info(
        self,
        callee_info: Any,
        callee_name: str,
        args: tuple[ast.Expr, ...],
        call_node: ast.FnCall | ast.ModuleCall,
        env: SlotEnv,
    ) -> z3.ExprRef | None:
        """Core modular verification: check preconditions, assume postconditions.

          1. Check callee is non-generic with matching arity
          2. Translate actual arguments in the caller's env
          3. Check each callee precondition holds (solver has caller assumptions)
          4. Create a fresh return variable
          5. Assume callee postconditions about the return variable, under
             the facts the arguments owe the callee's parameters
          6. Return the fresh variable

        A call's facts about its result are assumed only where its arguments
        fit the callee's parameters (#1706).  The callee proved its
        `ensures`, and its refined return, from what it assumed of its
        parameters: `>= 0` for a `@Nat`, a refinement's predicate, the
        refinements nested in a parameter's type.  Assumed bare, those facts
        re-derived what the arguments owe: `nat_id(@Nat -> @Nat)
        ensures(@Nat.result == @Nat.0)` called as `nat_id(@Int.0)` put
        `ret == @Int.0` and `ret >= 0` in the solver, which is the
        `@Int.0 >= 0` the binding-obligation walk, run after the body is
        translated, then discharged from them.  Under the parameters' facts
        over the arguments (``_call_binding``), the facts tell a query
        nothing about an argument the arguments' own facts do not, so no
        obligation over an argument (its narrowing at this call, a `let` whose
        slot it is, a constructor field inside it) rests on the call it
        feeds.  That covers every fact the contract's translation assumes,
        in its `requires` (translated under the binding in
        :meth:`_check_call_preconditions`) as in its `ensures`, the arm facts
        a `match` on a parameter assumes about the argument's term included
        (``_guard_fact``).  Ordering the call's own
        obligations before step 5 was not taken: it leaves every obligation
        the walk discharges after the body to those facts, a `let` narrowing
        of the same value among them.

        The result carries its declared type's facts as it did, now with the
        refinements written inside the return type beside its head
        refinement (``_call_result_facts_hook``): an argument fits a
        nested-refined parameter only where its payload is known, and a call
        result was the one producer the solver held no such fact for.  So
        does what the return type states of a value at every position, an
        `Int`'s range and a `Nat` inside it included (#1963): a run past the
        call holds a value the callee returned, so the `int_overflow`,
        `nat_sub` and `nat_bind` rows after the call read it as they read a
        parameter's, and a call that feeds another meets the outer callee's
        range premise (``_range_premise``, #1928).  Those facts are taken
        under the call's binding and path as the `ensures` are, and stamped
        at the call's exit, so the call's own arguments and precondition and
        every earlier row read none of them (#1925).  The fresh result's
        `declare_nat` bound (`ret >= 0` for a `@Nat` return) stays
        unconditional: with the `ensures` guarded nothing ties the fresh
        variable back to the arguments.
        """
        # Does the callee carry a real (non-trivial) precondition?  A callee
        # with only `requires(true)` has no obligation to demote — a failed
        # arg translation there is correctly silent (#882).
        has_nontrivial_pre = any(
            isinstance(c, ast.Requires)
            and not (isinstance(c.expr, ast.BoolLit) and c.expr.value)
            for c in callee_info.contracts
        )

        # A GENERIC callee's contract is written over its type parameters, so
        # neither half of the summary can be built here: the precondition is
        # not translatable to Z3 as written, and the postcondition is not
        # assumable about the result.  The precondition is the half that
        # carries an OBLIGATION, and returning None with nothing recorded made
        # it vanish — `verify` reported all-Tier-1 clean while the run trapped
        # on the callee's own entry guard, a false Tier 1 (#1236).  It demotes
        # LOUDLY instead, exactly as the untranslatable-argument path does
        # (#882): same E532 record, same gate (a callee with only
        # `requires(true)` has no obligation to lose), same dedup.  The
        # demotion is unconditional on whether the precondition would in fact
        # HOLD — this is a "cannot check", not a "does not hold" — so the
        # satisfied call demotes with the violating one; discharging either
        # statically means translating the contract at each monomorphized
        # INSTANCE, which is #732's per-instantiation machinery, not this
        # call-summary path.  The postcondition half needs no record of its
        # own: an unassumed fact is conservative, and it already surfaces
        # wherever it mattered — the caller's own clause fails to translate
        # and demotes (E520/E522), or a later call's argument does and demotes
        # here.  Reifying it as a Tier-3 obligation would claim a runtime
        # check the CALLER never performs (the callee's `ensures` is guarded
        # in the callee, and counted there), which would make the tier
        # bookkeeping less honest, not more.  Both drains see this, so a
        # generic call written in the caller's `ensures` is disclosed as well
        # as one in its body — with one qualifier: a call in BOTH positions is
        # disclosed once, from the body, because a body that did not translate
        # leaves no term to check the postcondition against and the clause
        # never reaches translation (it demotes as E522 instead).
        if callee_info.forall_vars:
            # #1468: the precondition is checked against the call's clone
            # (`_check_callee_precondition`), and the result stays opaque.
            # It is that clone's result for these arguments (#2107), which
            # are translated once for both.
            called = self._check_callee_precondition(
                callee_info, callee_name, args, call_node, env,
                for_result=True)
            return None if called is None else self._unmodelled_result(
                *called, call_node, env)

        # Must have matching arity
        if len(args) != len(callee_info.param_type_exprs):
            return None

        # Which formals carry no information (#1214).  Computed ONCE and
        # threaded to every consumer, because the argument list and the
        # callee's parameter stack have to drop the same positions.
        zero_size = self._zero_size_params(callee_info)

        # Translate actual arguments in the caller's env.  A construction is a
        # term of the sort its checked type has (#1525), so a constructor
        # argument is modelled as any other argument is: the callee's
        # `ensures` is assumed of the result, whatever the caller names.
        z3_args = self._translate_call_args(args, env, zero_size)

        # An argument with no term (a host-handle field like `Map`): a real
        # precondition demotes LOUDLY to Tier-3 (#882); a trivial
        # `requires(true)` has no obligation and stays silent.
        if z3_args is None:
            if has_nontrivial_pre:
                self._record_call_demotion(callee_info, callee_name, call_node)
            return None

        # Check the callee's preconditions against the translated arguments.
        # On any failure (violation or demotion recorded) the call result is
        # opaque — return None so the enclosing postcondition demotes to
        # Tier-3, unchanged from before this refactor.  Checked at the call's
        # run point (#1925), as `_check_call_preconditions` says.
        with self.at_run_point(call_node):
            held = self._check_call_preconditions(
                callee_info, callee_name, z3_args, call_node, zero_size,
                env=env,
            )
        if not held:
            return self._unmodelled_result(
                callee_info, z3_args, call_node, env)

        # Rebuild the callee env for the ensures-assumption step below (the
        # postcondition may reference the callee's own parameters).
        callee_env = self._build_callee_env(
            callee_info, z3_args, zero_size, call_node, env)
        if callee_env is None:  # pragma: no cover
            return None

        # Create fresh return variable
        ret_type = callee_info.return_type
        # The WHOLE chain, not one level: `{ @Small | Q }` over
        # `{ @Nat | P }` has a `RefinedType` for its `.base`, so a one-level
        # strip left `base_ret` refined, missed every branch below, and
        # declared the result with `declare_int` — losing `@Nat`'s `>= 0`
        # intrinsic that the refined-return block below relies on this
        # declaration to carry, and giving a chain over `@Bool` / `@String` /
        # `@Float64` a sort its own predicates cannot translate against.
        refined_chain = naming.refined_type_chain(ret_type)
        base_ret = refined_chain[0] if refined_chain is not None else ret_type
        # Named by the call and its arguments' terms (#1696, R1): every pass
        # over one call reads one result, so a fact a pass learns of it — an
        # `assume` over the `let` it is bound by (#1601) — is a fact every
        # later query reads; a contract's call translated at two sites under
        # two argument lists reads two results.
        call = self._call_key(call_node, z3_args, env)
        fresh = self._named(f"_call_{callee_name}", call_node, call)
        # Mirror the parameter-declaration dispatch in
        # `vera/verifier.py::_verify_decl`: each Vera type gets a
        # typed Z3 variable.  Pre-#667 follow-up this branch only
        # handled NAT / BOOL / AdtType, falling back to
        # `declare_int` for String / Float64 / Array — so callers
        # couldn't reason about helper return values of those
        # types in postconditions.
        if base_ret == NAT:
            ret_var = self.declare_nat(fresh)
        elif base_ret == BOOL:
            ret_var = self.declare_bool(fresh)
        elif base_ret == STRING:
            ret_var = self.declare_string(fresh)
        elif base_ret == FLOAT64:
            ret_var = self.declare_float64(fresh)
        elif isinstance(base_ret, AdtType) and base_ret.name == "Array":
            # Array<T> return type — declare with a proper Array
            # sort so `result[i]` predicates on the call site can
            # reason about the result via `index_<T>`.
            element_sort: z3.SortRef | None = None
            if base_ret.type_args:
                element_sort = self._vera_type_to_z3_sort(base_ret.type_args[0])
            if element_sort is None:
                # Element type not representable in Z3 (e.g.
                # `Array<FnType<...>>`).  Signal Tier 3 cleanly
                # rather than silently type-erasing to Int — that
                # would let the caller's postcondition translate
                # against a wrong-typed result variable.  Pr-
                # review-toolkit follow-up on #670 flagged this
                # as the same silent-failure pattern #667 was
                # written to close.
                return None
            ret_var = self.declare_array_var(fresh, element_sort)
        elif (isinstance(base_ret, AdtType)
                and carriers.projected_carrier_name(base_ret) is not None):
            # #1430: a `Map` or `Set` RESULT, through the carrier seam.
            # `_get_or_create_adt_sort` has no entry for the built-in
            # containers, so this used to fall through `declare_adt` to
            # `declare_int` — an unconstrained integer, which the projection
            # declines, so a callee's element facts were unusable at its call
            # site (CodeRabbit, PR #1447).  Declining the whole call when an
            # element type has no Z3 sort is the same choice the `Array` arm
            # above makes, and for the same reason: a wrong-typed result
            # variable lets the caller's postcondition translate against it.
            element_sorts: list[z3.SortRef] = []
            for arg in base_ret.type_args:
                arg_sort = self._vera_type_to_z3_sort(arg)
                if arg_sort is None:
                    return None
                element_sorts.append(arg_sort)
            ret_var = self.declare_collection_var(
                fresh, base_ret.name, tuple(element_sorts))
        elif isinstance(base_ret, AdtType):
            adt_var = self.declare_adt(fresh, base_ret)
            ret_var = adt_var if adt_var is not None else self.declare_int(fresh)
        else:
            ret_var = self.declare_int(fresh)

        self._one_result(callee_info, z3_args, ret_var)

        # #1406/#1407: this call's RESULT is the disclosed value.  Recorded
        # here — the one place a call's term is minted — so every later
        # reader of that term (a `let` binding, a projection, a branch join,
        # a `match` scrutinee) sees the taint without any of them having to
        # recognise the call.  The hook resolves the callee, so a spelling
        # the verifier can attribute to a disclosed function taints, and one
        # it cannot does not.
        if self._disclosed_call_hook is not None:
            disclosed, sites = self._disclosed_call_hook(call_node)
            if disclosed:
                self._disclosed_terms.append(ret_var)
                if sites:
                    self._disclosed_term_sites.setdefault(
                        ret_var.get_id(), []).extend(sites)
        # #1696, R4: a result built on a stand-in argument is a value the
        # stand-in decides, so a refutation over the result rests on it as
        # one over the argument would.
        if any(self._mentions_stand_in(a) for a in z3_args):
            self._taint(ret_var, z3_args)

        # #1706: every fact below is assumed under what the arguments owe the
        # callee's parameters — the call's own facts, and the arm facts a
        # `match` in the callee's contract assumes about its parameters.
        binding = self._call_binding(
            callee_info, call_node, args, z3_args, zero_size)
        with self._call_bound(binding):
            self._assume_callee_facts(
                callee_info, call_node, call, callee_env, ret_var,
                refined_chain)
        return ret_var

    def _one_result(
        self, callee_info: Any, z3_args: list[z3.ExprRef],
        result: z3.ExprRef,
    ) -> bool:
        """State that *result* is what *callee_info* returns for *z3_args*:
        THE one place that says which two calls have one result (#2107,
        spec §6.4.2), of a function the program declares and of a built-in
        alike (#2137).  Returns whether it is stated: whether *callee_info*
        is pure, by its row.

        A pure function returns one value for one list of arguments, so it
        has one symbol, and each call's result is the symbol applied to the
        terms of the call's arguments.  The call's node is no part of that:
        two calls on equal terms have equal results, wherever they are
        written.  A function whose row is not pure has no symbol, and
        nothing ties its calls together.  An instance of a generic is a
        function of its own (`_instantiated_callee`), so there is one symbol
        for each choice of type arguments.

        A function is its declaration, never its name.  The solver reads two
        symbols of one label and one signature as one, so a symbol's label
        starts with a number of its own.

        It holds because equal terms are equal values.  The solver's
        equality of two `Float64` is identity, which tells `0.0` from
        `-0.0`; a program's `==` on them is `fpEQ`, and states no such
        equality (`_datatype_value_eq`).  A type with no `==` (an `Array`,
        a `Map`, a `Decimal`, a function) is modelled by constants nothing
        equates, so its values are equal only as one term.  A stand-in is
        one value, since its key is all that its node reads (#2097).  A
        closure written as an argument has no term, and its call does not
        come here.

        The result keeps a constant of its own, which is what taint,
        disclosure and a call's lineage are recorded of, and which
        `ContractVerifier._per_element` finds in a fact that cannot be
        stated of every element (#1929).  The equation says what the
        constant is and nothing of its arguments, so it holds at every
        point.  The solver is told of it, and puts it to the questions that
        need it (`CallSolver`).
        """
        if not isinstance(callee_info.effect, PureEffectRow):
            return False
        sorts = (*(a.sort() for a in z3_args), result.sort())
        key = (id(callee_info), sorts)
        calls = self._pure_calls.get(key)
        if calls is None:
            # The number is no other symbol's and ends at the first "_" after
            # it, so no name, whatever it holds, spells another's label.
            name = f"_result_{len(self._pure_calls)}_of_{callee_info.name}"
            calls = self._pure_calls[key] = PureCalls(
                callee_info, z3.Function(name, *sorts))
        stated = self.solver.note_call(
            result, self.over_projections(calls.symbol(*z3_args)))
        self._note_known_in_base([applied for _, applied in stated])
        return True

    def _unmodelled_result(
        self, callee_info: Any, z3_args: list[z3.ExprRef],
        call_node: ast.FnCall | ast.ModuleCall, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """The stand-in of a call whose callee's facts are not assumed: a
        built-in's, a generic's, or one whose precondition is not
        established.  It is still the callee's result for those arguments
        (`_one_result`).

        A goal that reads it is refuted only where no value of it makes the
        goal true, given what holds there.  Where it is the callee's one result,
        its arguments decide it, and it is recorded so (`Weak.TIED`): a
        `requires` that reads it is read whole, while a call's binding still
        leaves what it owes to the callee's run-time check
        (`_statable_part`)."""
        term = self._stand_in(call_node, env)
        if term is not None and self._one_result(callee_info, z3_args, term):
            self._taint(term, z3_args, kind=Weak.TIED)
        return term

    @contextlib.contextmanager
    def _call_bound(self, binding: z3.ExprRef | None) -> Iterator[None]:
        """Hold *binding* on ``_call_bindings`` while a callee's contract is
        translated (#1706); a call whose arguments owe nothing holds none."""
        if binding is None:
            yield
            return
        self._call_bindings.append(binding)
        try:
            yield
        finally:
            self._call_bindings.pop()

    def _call_binding(
        self,
        callee_info: Any,
        call_node: ast.FnCall | ast.ModuleCall,
        args: tuple[ast.Expr, ...],
        z3_args: list[z3.ExprRef],
        zero_size: tuple[bool, ...],
    ) -> z3.ExprRef | None:
        """The conjunction of the facts *call_node*'s arguments owe the
        callee's parameters, or None when they owe none (#1706).

        The facts come from the verifier (``_call_binding_hook``), which
        resolves each formal the way its binding-obligation walk does; this
        layer hands it one term per argument, ``None`` at a zero-size
        position, whose argument :meth:`_translate_call_args` translated and
        dropped (#1214).  The hook's second list, what the arguments' types
        state of a value by representation or by construction (a range, a
        `Nat`'s `>= 0` inside the type; a refinement inside it is in the
        first list), is held under ``_range_premise`` (#1928):
        required by a query that asks what a type states of a value, and by
        no other, since an argument that reaches its call is a value its
        own evaluation and constructions checked.

        Only the first list goes through :meth:`_statable_part`.  The second
        is held whole: a range part mentions a stand-in only where the
        argument's own term holds one, and it is no conjunct the callee's
        prologue checks; stripped, it would leave the callee's facts
        unguarded, so a postcondition proved from the parameter's range
        would prove the argument's own range rows.
        """
        if self._call_binding_hook is None:
            return None
        translated = iter(z3_args)
        terms = [
            None if (i < len(zero_size) and zero_size[i]) else next(translated)
            for i in range(len(args))
        ]
        owed, ranges = self._call_binding_hook(
            call_node, callee_info, terms, self)
        facts = [part for fact in owed
                 if (part := self._statable_part(fact)) is not None]
        if ranges:
            facts.append(z3.Implies(self._range_premise, z3.And(*ranges)))
        if not facts:
            return None
        return facts[0] if len(facts) == 1 else z3.And(*facts)

    def alpha_key(self, term: z3.ExprRef) -> int:
        """A number two terms share exactly when they are the same formula
        up to the names of their bound variables (#1928, #1731).

        Z3 holds one term for each formula, so a term with no quantifier in
        it is numbered by its own id.  A quantifier's bound variables are de
        Bruijn indices in its body, and the names beside them are what keeps
        two of the same meaning apart, so a term that holds a quantifier is
        numbered by its form: the quantifier's kind and its variables'
        sorts, or the application's symbol, over the numbers of the parts.
        Those numbers are negative, so none is an id.

        Each subterm is read once until :py:meth:`reset`, so asking whether a
        fact is one of many costs the fact and not the many."""
        keys = self._alpha_keys
        stack = [term]
        while stack:
            cur = stack[-1]
            cur_id = cur.get_id()
            if cur_id in keys:
                stack.pop()
                continue
            quantified = z3.is_quantifier(cur)
            parts = [cur.body()] if quantified else cur.children()
            ids = [part.get_id() for part in parts]
            missing = [part for part, i in zip(parts, ids) if i not in keys]
            if missing:
                stack.extend(missing)
                continue
            stack.pop()
            below = tuple(keys[i][1] for i in ids)
            form: tuple[object, ...]
            if quantified:
                form = (cur.is_forall(), cur.is_lambda(),
                        tuple(cur.var_sort(i).get_id()
                              for i in range(cur.num_vars())), below)
            elif below == tuple(ids):
                keys[cur_id] = (cur, cur_id)
                continue
            else:
                form = (cur.decl().get_id(), below)
            keys[cur_id] = (cur, self._alpha_forms.setdefault(
                form, -1 - len(self._alpha_forms)))
        return keys[term.get_id()][1]

    def holds_as_premise(self, fact: z3.ExprRef) -> bool:
        """Whether *fact* is one of :attr:`standing_premises`, up to the
        names of its bound variables.  The premises are numbered once, not
        once a question."""
        premises, keys = self._standing_keys
        if premises is not self.standing_premises:
            premises = self.standing_premises
            keys = frozenset(self.alpha_key(f) for f in premises)
            self._standing_keys = (premises, keys)
        return self.alpha_key(fact) in keys

    def _statable_part(self, fact: z3.ExprRef) -> z3.ExprRef | None:
        """*fact* without the conjuncts that mention a stand-in, or None when
        nothing of it is left (#1696).

        A binding is what the callee's own proof assumed of its parameter,
        and a conjunct of a parameter's refinement the translation has no
        term for is one the callee's prologue checks at run time rather than
        one the solver can ask of the argument: kept in the binding, the
        stand-in it holds would withhold the callee's facts from every proof
        after the call, as nothing could ever discharge it.  Dropped, the
        facts are assumed under the part the argument can be shown to owe,
        on a continuation that exists only where the prologue's check held.
        An implication keeps its antecedent (a constructor's recognizer) and
        is stripped in its consequent.

        A value that a stand-in reaches only through a callee's `ensures`
        (`Weak.PROMISED`) keeps its conjuncts.  The facts about it can prove
        what it owes, and without the conjunct the callee's facts would be
        stated under less than they were proved from (#2097).

        Applied to the binding hook's first list alone (what the arguments
        owe the parameters' refinements); the second list, the ranges, is
        never stripped (#1928, :meth:`_call_binding`).
        """
        if z3.is_and(fact):
            kept = [c for c in fact.children()
                    if not self._mentions_stand_in(c, Weak.TIED)]
            if not kept:
                return None
            return kept[0] if len(kept) == 1 else z3.And(*kept)
        if z3.is_implies(fact):
            antecedent, consequent = fact.children()
            body = self._statable_part(consequent)
            return None if body is None else z3.Implies(antecedent, body)
        return None if self._mentions_stand_in(fact, Weak.TIED) else fact

    def _assume_callee_facts(
        self,
        callee_info: Any,
        call_node: ast.FnCall | ast.ModuleCall,
        call: CallKey,
        callee_env: SlotEnv,
        ret_var: z3.ExprRef,
        refined_chain: tuple[Type, list[ast.Expr]] | None,
    ) -> None:
        """Assume the callee's postconditions, its refined return's
        predicate, the refinements written inside its return type and what
        that type states of a value at every position (an `Int`'s range, a
        `Nat` inside it; #1963), about the fresh result *ret_var* — each
        through :meth:`_guard_fact`, which scopes it to the branch and to
        the call's binding (#1706), and each stamped at the call's exit
        (:meth:`assume`), so no obligation at or before the call reads it
        (#1925).

        They follow the result's note (#1897): the callee drew them from
        what its parameters' types state, so where the verifier notes the
        result unestablished (``_call_result_note_hook``, asked before any
        of them is read) each is held apart, in the form it would be
        assumed in, owned by the narrowings the result is made from, and a
        proof that needs one is disclosed rather than proved.

        Whether they are stated is asked once, of all of them together, when
        each is known (`_would_contradict`): a call no run gets past states
        none, in whatever order its callee writes them.  Until then a later
        one is translated with the earlier ones as premises, and what its
        translation learns, such as the `ensures` of a call written in it,
        holds under them (`_supposing`)."""
        if self._call_result_note_hook is not None:
            self._call_result_note_hook(call_node, ret_var, self)
        owners = self.narrowed_ids_in(ret_var)
        held = owners if owners & self._unestablished_ids else None

        promised: list[z3.ExprRef] = []

        def take(fact: z3.ExprRef) -> None:
            # What the callee promises of the result is not stated whole
            # where a part of it is a stand-in, so no refutation rests on
            # the result (R4, #2097).
            if self._mentions_stand_in(fact):
                self._taint(ret_var, kind=Weak.PROMISED)
            if held is not None:
                self.withhold_narrowed([self._guard_fact(fact)], held)
                if self._narrowed_withheld_hook is not None:
                    self._narrowed_withheld_hook()
            else:
                promised.append(self._guard_fact(fact))

        # Read the callee postconditions about the return variable
        saved_result = self._result_var, self._result_known
        self.set_result_var(ret_var)
        for contract in callee_info.contracts:
            if not isinstance(contract, ast.Ensures):
                continue
            if isinstance(contract.expr, ast.BoolLit) and contract.expr.value:
                continue
            # #1208: the postcondition is the CALLEE's expression too — same
            # namespace as the precondition above and the stack it reads.
            with (self._callee_contract_scope(callee_info, call),
                  self._supposing(promised)):
                z3_post = self.translate_expr(contract.expr, callee_env)
            if z3_post is not None:
                take(z3_post)
        self.set_result_var(saved_result[0], known=saved_result[1])

        # #746: a refined return type is an implicit postcondition — promise
        # its predicate of the fresh call result so a caller can rely on a
        # verified refined return (the producing function discharges the
        # predicate at its return position).  Only the 5 statically-modelled
        # primitive bases (Int/Nat/Bool/Float64/String) have a substitutable
        # binder *and* a runtime-guarded producer; an unmodelled base such as
        # `@Byte` or `@Unit` must NOT let the caller assume the predicate (for
        # `@Unit` it isn't even runtime-guarded, so assuming e.g.
        # `always_false(@Unit.0)` would add `false` → UNSAT → vacuously
        # discharge the caller's own obligations).  The base-`@Nat` `>= 0` is
        # already carried by the result's `declare_nat`, so the predicate
        # alone suffices here.
        # For a CHAIN this is the conjunction over every level (R-1431 review
        # of PR #1453).  Gating on one level took the base to another
        # `RefinedType`, which is not in this tuple, so the fact was dropped
        # WHOLE: the caller saw an unconstrained result and refuted programs
        # that hold — measured as an E505 on `needpos(mk(x))` and an E500 on a
        # postcondition, both of which verify when spelled flat.
        if refined_chain is not None:
            # Every level of the chain, over any base (#1696, R2), in the
            # CALLEE's namespace like the `requires` / `ensures` translations
            # above (#1208; PR #1224 review): the predicate is written in the
            # DEFINING module's namespace, so an alias it names has to
            # resolve there, and a name minted one way and looked up another
            # misses SILENTLY.  `_type_facts` binds each level as
            # `_translate_refined_predicate` binds it, under the resolved
            # primitive and the syntactic binder, so the fact the caller
            # ASSUMES is the one the callee's return position was OBLIGATED
            # to prove.  A level with a sub-expression the translation has
            # no term for states its translatable part, the rest standing in;
            # the result is then a value whose type is not fully stated, and
            # no refutation rests on it (R4; #1470 at a refined return).
            with (self._callee_contract_scope(callee_info, call),
                  self._supposing(promised)):
                guarded = self._guarded_type_hook
                facts = self._type_facts(
                    ret_var, callee_info.return_type,
                    # Of the type the callee declares, never of its body: no
                    # verdict reads a body across the call, and a callee that
                    # returns no value returns none outside its type (#2158).
                    checked=guarded is not None
                    and guarded(callee_info.return_type))
            for fact in facts:
                take(fact)
            if any(self._mentions_stand_in(fact) for fact in facts):
                self._taint(ret_var, facts)

        # #1706: and the refinements written INSIDE the return type, which
        # the callee's return position was obligated for as it was for the
        # head.  A call's argument is now required to fit a nested-refined
        # formal before the callee's facts hold, and a result was the one
        # producer of such a value whose declared type the solver did not
        # hold, so `consume(mk(x))` lost `consume`'s postcondition where `mk`
        # proved its payload.  The verifier's gate withholds them where `mk`
        # disclosed that obligation instead, so a proof that needs them is
        # Tier 3.  The hook also returns what the return type states of the
        # result at every position, its range and a `Nat` inside it (#1963),
        # through the same gate; assumed here, each is stamped at the call's
        # exit, so no row at or before the call reads it (#1925).
        kept_from = len(self._narrowed_facts)
        if self._call_result_facts_hook is not None:
            withheld_from = len(self._tainted_facts)
            with self._supposing(promised):
                of_type = self._call_result_facts_hook(
                    callee_info, call_node, ret_var, self)
            promised.extend(self._guard_fact(fact) for fact in of_type)
            # The hook's gate keeps them where the result's own narrowing is
            # checked and withholds them where the result is noted
            # unestablished, as it read them either way; held as the
            # returned ones are assumed, under the branch and the call's
            # binding.
            self._hold_published(kept_from, withheld_from, self._guard_fact)

        # The kept ones are premises already, and promises like the rest.
        kept = [fact for fact, _, _ in self._narrowed_facts[kept_from:]]
        if (promised or kept) and self._would_contradict(
                callee_info, call_node, [*promised, *kept]):
            del self._narrowed_facts[kept_from:]
            return
        for fact in promised:
            self.assume(fact)

    @contextlib.contextmanager
    def _supposing(self, facts: Sequence[z3.ExprRef]) -> Iterator[None]:
        """Translate under *facts*, not yet assumed: each is a premise of
        every query made here, and what is learned here holds under them
        (`_guard_fact`), so it says nothing where they are not assumed after
        all."""
        depth = len(self._path_conditions)
        self._path_conditions.extend(facts)
        try:
            yield
        finally:
            del self._path_conditions[depth:]

    # -----------------------------------------------------------------
    # Stand-ins: what the translation has no term for (#1696)
    # -----------------------------------------------------------------

    def _stand_in(
        self, node: ast.Node, env: SlotEnv, tag: str | None = None,
        ty: Type | None = None, *, base_only: bool = False,
    ) -> z3.ExprRef | None:
        """One constant standing for the value of *node*, a node the
        translation has no term for (#1696, R1).

        Of the sort of the node's checked type: *ty* when the caller holds
        it (a binding's declared type, a destructure component's source
        type), else the checker's recorded type through the verifier's
        ``_recorded_type_hook``, with the containers at their carrier sorts
        (`_value_sort`).  None when no type or no sort is known, which keeps
        every caller's conservative bail: a closure, a `Unit`, a pure-SMT
        test with no verifier driving.

        ONE TERM PER NODE: keyed by the node's identity, by what its value
        depends on beside its text (`_reads_digest`) and by its sort, so
        every pass over the node — the body's translation, the obligation
        walks, an `assume` the block threads — reads one constant, while a
        contract node translated at two call sites under two argument lists
        reads two.  Named ``_opaque_<tag>_<line>_<col>``
        after the span, since a cold ``verify()`` and the warm session must
        mint identical names for one program (the warm==cold differential
        compares diagnostic text); a second key at one span takes a suffix
        (`_named`).  Two different nodes get two constants: two
        ``random_int`` calls are never provably equal.

        The constant carries what its type states and nothing more (R2,
        `_type_facts`), is registered as a term no refutation may rest on
        (R4, `_taint`), and inherits the disclosure of any disclosed call
        under the node (`_inherit_disclosure`).  A binder the walk cannot
        read is not a node of this kind: see `bound_stand_in`.
        """
        if ty is None:
            hook = self._recorded_type_hook
            if hook is None:
                return None
            ty = hook(node)
            if ty is None:
                return None
            # #1716: the checker records a join at the facts its arms share,
            # so the recorded type is the stand-in's.  The literal
            # strengthening: a literal leaf's value is known, so where every
            # other leaf states a refinement and each literal satisfies it
            # (`_literal_satisfies`, decided by the solver), the join is at
            # that refinement (`narrowing.established_type` with *holds*):
            # `throw(@Int) -> { 1 }` beside a `@PosInt` body is a `PosInt`,
            # which the checker, holding no solver, records as an `Int`.
            if isinstance(node, ast.Expr):
                strengthened = narrowing.established_type(
                    node, hook, self._literal_satisfies)
                if strengthened is not None:
                    ty = strengthened
        sort = self._value_sort(ty)
        if sort is None:
            return None
        if tag is None:
            tag = _STAND_IN_TAGS.get(type(node), "value")
        key = (tag, _identity(node), self._reads_digest(node, env), str(sort),
               base_only)
        stamp = self._current_stamp()
        found = self._stand_ins.get(key)
        if found is not None and any(
                stated.at <= stamp.at <= stated.until for stated in found[1]):
            return found[0]
        # Met first, or met again at a point none of its facts holds at: past
        # the last point of each (#2074: a contract's node read under the same
        # arguments in a handled body and after the `handle`), or before the
        # first (a call's own reading of its callee's contract comes before
        # the row of its argument, which is asked at an earlier point).  The
        # value exists there too, so what its type states of it is stated
        # again, at this point; one key is one name (`_named`), so it is the
        # same constant.  Every point is kept, so none is stated at twice.
        const = z3.Const(self._named(f"_opaque_{tag}", node, key), sort)
        self._stand_ins.setdefault(key, (const, []))[1].append(stamp)
        self._taint(const)
        facts = (self._base_facts(
                     const,
                     ty,  # pragma: no mutate — equivalent: a base_only stand-in is a handle, never arithmetic, so `_invariant_facts` below restates a `Nat`'s `>= 0` as the same term; measured (full digest SAME)
                 ) if base_only
                 else self._type_facts(const, ty))
        if not _is_arithmetic(node):
            # An arithmetic node's stand-in is the value the operation
            # leaves, and its own `int_overflow` row asks whether the
            # operation's exact result is in range: the range stated of the
            # stand-in would answer that row with its own goal (#1814).
            facts = facts + self._invariant_facts(const, ty)
        if self._inherit_disclosure(node, const):
            # #1928: a value is established only when every row that
            # produces it has a check.  What holds by representation (the
            # base's `>= 0`, the ranges) is stated; the rest is withheld as
            # `ContractVerifier._established_facts` withholds it, offered on
            # the second attempt only.  The ranges hold the base's fact: a
            # `Nat`'s are its `>= 0` and its ceiling (`_invariant_at`).
            stated_ids = {f.get_id() for f in self._ranges(const, ty)}
            # Each is held from this point (#1925), and not through `withhold`,
            # which reads a fact held twice from its later point alone: the
            # stand-in's type is true of it at every point it is stated at,
            # so a row is offered the same facts whichever point came first.
            self._tainted_facts.extend(
                (f, stamp) for f in facts if f.get_id() not in stated_ids)
            facts = [f for f in facts if f.get_id() in stated_ids]
        self.note_type_facts(const, self._base_facts(const, ty))
        for stated in facts:
            self.assume(stated)
        return const

    def _ranges(self, term: z3.ExprRef, ty: Type) -> list[z3.ExprRef]:
        """The ranges *ty* states of *term* (#1928), through the verifier's
        hook; nothing with no verifier driving."""
        hook = self._type_ranges_hook
        if hook is None:
            return []
        return list(hook(self, ty, term))

    def _invariant_facts(
        self, term: z3.ExprRef, ty: Type,
    ) -> list[z3.ExprRef]:
        """What *ty* states of *term* at every position (#1814), through the
        verifier's hook; nothing with no verifier driving.  A stand-in's
        value comes from a producer the program checks where it builds the
        value (a store's, a `put`'s, a bind's row), and the constant is
        fresh, so its facts constrain no term minted before it."""
        hook = self._type_invariant_hook
        if hook is None:
            return []
        return list(hook(self, ty, term))

    def _literal_satisfies(self, leaf: ast.Expr, ty: Type) -> bool:
        """Whether every fact *ty* states (`_type_facts`) is true of the
        literal *leaf*'s value (#1716): its term is a constant, so a fresh
        solver decides it exactly.  False where a predicate of *ty* does not
        translate whole, or rests on a stand-in."""
        term = self.translate_expr(leaf, SlotEnv())  # pragma: no mutate — equivalent: a literal's translation reads no environment
        sort = self._value_sort(ty)
        if term is None or sort is None or term.sort() != sort:  # pragma: no mutate — equivalent: a literal's term is never None: one that does not translate gets its stand-in
            return False
        facts = self._type_facts(term, ty)
        chain = naming.refined_type_chain(ty)
        stated = len(self._base_facts(term, ty)) + (
            len(chain[1]) if chain is not None else 0)
        if len(facts) != stated or any(
                self._mentions_stand_in(f) for f in facts):
            return False
        if not facts:
            return True
        solver = WatchedSolver()
        # The query runs under the budget every query of this context does
        # (`--timeout-ms`); an `unknown` is no proof, so it answers False.
        solver.set("timeout", self._timeout_ms)
        solver.add(z3.Not(z3.And(*facts)))
        return bool(solver.check() == z3.unsat)

    def fresh_stand_in(
        self, ty: Type, tag: str, *, binder: bool = False,
    ) -> z3.ExprRef | None:
        """A stand-in of *ty*'s sort for a value no node names once — the
        argument a recursive call's measure is evaluated over
        (`ContractVerifier._opaque_value`), a binder a walk cannot read
        (`bound_stand_in`): counter-named, since two sites' arguments are
        two values; otherwise as `_stand_in` mints one.  A *binder*'s
        carries its base's intrinsic fact alone (`_base_facts`)."""
        sort = self._value_sort(ty)
        if sort is None:
            return None
        self._fresh_counter += 1
        const = z3.Const(f"_opaque_{tag}_{self._fresh_counter}", sort)
        self._taint(const)
        for stated in (self._base_facts(const, ty) if binder
                       else self._type_facts(const, ty)):
            # A binder's base fact holds of the value wherever a walk can
            # name it, and a walk mints one outside any row's point.
            self.assume(stated, everywhere=binder)
        return const

    def bound_stand_in(self, ty: Type) -> z3.ExprRef | None:
        """The stand-in a walk binds a binding whose value it cannot know
        to — a `let`, a destructured component or a `match` binder, at its
        resolved type *ty* (`ContractVerifier._fresh_slot_var`).

        The walk's own, minted afresh for each walk, and carrying its
        base's fact alone: the binder's refinement is the bind's own
        obligation, which one reader grants where a guard at the bind
        establishes it (`ContractVerifier._guarded_binder_value`) and
        another withholds where the binding's source is a value a producer
        disclosed (`ContractVerifier._established_facts`).  One constant
        shared by every walk carried the first reader's grant into the
        second's query: a destructured component of a disclosed payload was
        re-narrowed at Tier 1 (#1413's cell), where each walk's own constant
        keeps a grant with the walk that made it.
        """
        return self.fresh_stand_in(ty, "bind", binder=True)

    def guarded_binding(
        self, value: ast.Expr, term: z3.ExprRef, te: ast.TypeExpr,
    ) -> z3.ExprRef:
        """The term a binder declared *te* reads for *value*, whose term
        holds a stand-in (#1696): the binder's guarded fresh value where
        code generation guards the bind, so `need_pos(@Pos.0)` after
        `let @Pos = get(())` is discharged from the predicate the guard
        establishes (#1480 review), and *term* itself otherwise.

        Through the verifier's own rule for a `match` arm's binders
        (`_guarded_binder_hook`, `ContractVerifier._guarded_binder_values`),
        the binding read as the binding pattern it is: the fresh value is
        `taken ⟹ (fresh == term ∧ P(fresh))` to a query that reads it, and
        the bind's own obligation is over *term*, which never reads the
        fresh value, so the predicate never proves the guard it stands
        behind.
        """
        hook = self._guarded_binder_hook
        if hook is None:
            return term
        # The bind's fact holds where the bind runs: under the path to it
        # and the bindings of the calls being modelled (`_guard_fact`'s
        # rule), never on a path the bind is not on.
        reach = [*self._path_conditions, *self._call_bindings]
        pattern = ast.BindingPattern(type_expr=te, span=te.span)
        guarded = hook(value, term, pattern, self, reach)
        return cast("z3.ExprRef", guarded.get(term.get_id(), term))

    def guarded_components(
        self, stmt: ast.LetDestruct, term: z3.ExprRef,
        components: list[z3.ExprRef],
    ) -> list[z3.ExprRef]:
        """The terms a destructure's binders read for a source *term* that
        holds a stand-in (#1696): each refined component's guarded fresh
        value where code generation guards its bind, as `guarded_binding`
        gives a `let` its own, the destructure read as the constructor
        pattern it is."""
        hook = self._guarded_binder_hook
        if hook is None:  # pragma: no mutate — equivalent: the verifier sets the hook on every context whose destructures it translates
            return components
        # A destructure binds its value's one constructor (E311 refuses one
        # over a type with several), the one the caller projected, by the
        # sort's own name for it, as
        # `ContractVerifier._destructure_ctor_name` resolves it: under a
        # shape named by its type or an alias (`let Box<…>`) the hook would
        # find no constructor and record no guard.
        name = term.sort().constructor(0).name()
        pattern = ast.ConstructorPattern(
            name=name,
            sub_patterns=tuple(
                ast.BindingPattern(type_expr=te, span=te.span)  # pragma: no mutate — equivalent: the hook reads a pattern's shape and types, never its spans
                for te in stmt.type_bindings),
            span=stmt.span,  # pragma: no mutate — equivalent: as above, no reader of the pattern reads its span
        )
        guarded: dict[int, z3.ExprRef] = hook(
            stmt.value, term, pattern, self, [*self._path_conditions])
        return [guarded.get(c.get_id(), c) for c in components]

    def _named(self, base: str, node: ast.Node, key: Any) -> str:
        """The name *key* takes at *base*: ``<base>_<line>_<col>`` after the
        node's span, with a suffix when another key already holds that
        spelling in this function, so two keys are two constants and one
        key is one name on every pass."""
        span = node.span
        spelling = (f"{base}_{span.line}_{span.column}" if span is not None
                    else base)
        taken = self._names.setdefault(spelling, {})
        name = taken.get(key)
        if name is None:
            name = spelling if not taken else f"{spelling}_{len(taken)}"
            taken[key] = name
        return name

    def _reads_digest(self, node: ast.Node, env: SlotEnv) -> tuple[Any, ...]:
        """What *node*'s value depends on beside its own text, in traversal
        order: the part of a stand-in's key that tells one node read twice
        apart (#2097).  The one place that says so.

        * A slot reference no binder inside *node* holds is the term *env*
          binds it to, and whether that binding is known (`SlotEnv.known`):
          one contract read of a known value and of a value that is not
          known is two readings, or the second would take the first's value
          (#509).  The scope walk (`vera.fold.scoped`) says which those
          are and what each names outside *node*; a reference a binder
          inside *node* holds is part of its text.
        * A slot reference *env* does not resolve could be any of its
          bindings, so it is all of them: a value the key cannot name splits
          two readings and never joins them.
        * A result reference is the result in force, known or not.
        * An `old` or a `new` is the call whose contract is being read
          (:meth:`_callee_contract_scope`), or None for the function's own.
        * An argument of the built-in's call whose clause is being read is
          the term it was translated to (`_translate_clause`).
        * A call that reads state in a contract (:meth:`_reads_state`) is
          all there is to read where it stands (:meth:`_all_read`).

        Nothing else can differ between two readings.  A contract and a
        refinement predicate are pure (E187), so the one state read in them
        beside these is a `handle`'s own; the body is read for one run; and
        an instance of a generic has nodes of its own (`_identity`).
        """
        reads: list[Any] = []
        for sub, inner in fold.scoped(node, self._type_expr_to_slot_name):
            if id(sub) in self._clause_arguments:
                argument = self._clause_arguments[id(sub)]
                reads.append(None if argument is None
                             else self._key_id(argument))
            if isinstance(sub, ast.SlotRef):
                name = naming.slot_ref_key(sub, self._alias_env)
                index = inner.outer_index(name, sub.index)
                if index is None:
                    continue
                term = env.resolve(name, index)
                reads.append(self._bindings_read(env) if term is None
                             else (self._key_id(term), env.known(name, index)))
            elif isinstance(sub, ast.ResultRef):
                reads.append(self._result_read())
            elif isinstance(sub, (ast.OldExpr, ast.NewExpr)):
                reads.append(self._contract_call)
            elif (isinstance(sub, (ast.FnCall, ast.ModuleCall,
                                   ast.QualifiedCall))
                    and self._reads_state(sub)):
                reads.append(self._all_read(env))
        return tuple(reads)

    def _call_key(
        self, call_node: ast.FnCall | ast.ModuleCall,
        z3_args: list[z3.ExprRef], env: SlotEnv,
    ) -> CallKey:
        """Which call *call_node* is, read with the arguments *z3_args* in
        *env* (#2097): what tells its result, and the state its callee's
        contract names, from another call's.

        The node and its arguments.  A node of the body is one call, and a
        node of a contract is one for each reading of the contract, which
        the arguments tell apart where the callee is pure; a callee that
        reads state is told apart by all there is to read."""
        return CallKey(
            _identity(call_node),
            tuple(self._key_id(a) for a in z3_args),
            tuple(self.known_form(arg, env) for arg in call_node.args),
            self._all_read(env) if self._reads_state(call_node) else None)

    def _reads_state(self, call: ast.Node) -> bool:
        """Whether *call* reads state that no node beside it names (#2097):
        an operation, or a function whose row is not pure, in a contract, a
        measure or a refinement's predicate.  Such a call is under a
        `handle` there, whose cell depends on what the contract is read of,
        and the contract is read more than once.  In the body, read for one
        run, the call's node says which it is."""
        if self._point_of(call) is not None:
            return False
        info = (self._fn_lookup(call.name)
                if isinstance(call, ast.FnCall) and self._fn_lookup is not None
                else None)
        return info is None or not isinstance(info.effect, PureEffectRow)

    def _all_read(self, env: SlotEnv) -> tuple[Any, ...]:
        """All that anything read in *env* can depend on: every binding, the
        result in force and the call whose contract is being read."""
        return (self._bindings_read(env), self._result_read(),
                self._contract_call)

    def _result_read(self) -> tuple[int, bool] | None:
        """The result in force, as a key names it."""
        return (None if self._result_var is None
                else (self._key_id(self._result_var), self._result_known))

    def _bindings_read(
        self, env: SlotEnv,
    ) -> tuple[tuple[str, int, bool], ...]:
        """Every binding of *env*, as a key names it."""
        return tuple((name, self._key_id(term), known)
                     for name, term, known in env.bindings())

    def _key_id(self, term: z3.ExprRef) -> int:
        """*term*'s id, for a key that outlives this reading: the term is
        held, so no later one is given its id (#2097)."""
        ident: int = term.get_id()
        self._key_terms[ident] = term
        return ident

    def _value_sort(self, ty: Type) -> z3.SortRef | None:
        """The sort a value of *ty* is modelled at: its base's for a
        refinement, the `Array_<elt>` carrier for an `Array<T>` of any
        element with a sort (nested arrays included), the `Map<k,v>` /
        `Set<v>` carrier for the projected containers (#1430), and
        `_vera_type_to_z3_sort`'s for everything else.  None where no sort
        exists."""
        ty = strip_refinements(ty)
        if isinstance(ty, AdtType):
            if ty.name == "Array" and len(ty.type_args) == 1:
                element = self._value_sort(ty.type_args[0])
                return None if element is None else self._get_array_sort(element)
            kind = carriers.projected_carrier_name(ty)
            if kind is not None:
                element_sorts: list[z3.SortRef] = []
                for arg in ty.type_args:
                    arg_sort = self._value_sort(arg)
                    if arg_sort is None:
                        return None
                    element_sorts.append(arg_sort)
                return self._get_collection_sort(kind, tuple(element_sorts))
        return self._vera_type_to_z3_sort(ty)

    def _type_facts(
        self, term: z3.ExprRef, ty: Type, *, checked: bool = False,
    ) -> list[z3.ExprRef]:
        """What *ty* states about a value *term* of it (#1696, R2): `Nat`'s
        `>= 0`, and each predicate of a refinement chain translated over
        *term*, whatever the base.

        Each level binds its own name over the same value, as
        `ContractVerifier._translate_refined_predicate` binds it: under the
        resolved primitive's name, and under the key the predicate's own
        binder reference resolves through (`naming.predicate_binder_key`,
        #1226), in the alias environment in force.  A sub-expression of a
        predicate the translation has no term for is a stand-in of its own,
        so the translatable part of the predicate is what is stated: an
        assumption, never an obligation, so a part the solver cannot read is
        a weaker fact and not a wrong one.

        A predicate over a base outside `MODELLED_BASES` is stated only
        where *term* is *checked*: a parameter or a call's result, declared
        at a type whose values the program checks
        (`ObligationTable.refinement_guard`).  It is stated under a Boolean
        nothing states (`stated`), as is all that is learned in translating
        it, so a proof is told nothing by it.  A refutation holds the Boolean
        true, because no run reads such a value with the predicate false
        (#2158, spec §6.4.2).  A type whose values nothing checks lets one
        through, and it refutes what it refutes.
        """
        facts = self._base_facts(term, ty)
        chain = naming.refined_type_chain(ty)
        if chain is None:
            return facts
        chain_base, predicates = chain
        held: list[z3.ExprRef] = []
        if not (isinstance(chain_base, AdtType)
                or chain_base in MODELLED_BASES):
            if not checked:
                return facts
            held = [self.stated(None)]
        for predicate in predicates:
            inner_env = SlotEnv()
            if isinstance(chain_base, PrimitiveType):
                inner_env = inner_env.push(chain_base.name, term)
            binder = naming.predicate_binder_key(predicate, self._alias_env)
            if binder is not None:
                inner_env = inner_env.push(binder, term)
            with self._supposing(held):
                fact = self.translate_expr(predicate, inner_env)
            if fact is not None and fact.sort() == z3.BoolSort():
                facts.append(z3.Implies(held[0], fact) if held else fact)
        return facts

    def _base_facts(self, term: z3.ExprRef, ty: Type) -> list[z3.ExprRef]:
        """What *ty*'s base states of a value *term* of it: `Nat`'s `>= 0`,
        and nothing of any other base."""
        if strip_refinements(ty) == NAT and term.sort() == z3.IntSort():
            return [term >= 0]
        return []

    def head_facts(
        self, term: z3.ExprRef, ty: Type, *, checked: bool = False,
    ) -> list[z3.ExprRef]:
        """A value *term* DECLARED at *ty*: its head refinement's predicates
        over *term*, whatever the base (#1696, R2), as the verifier states
        its base's `>= 0`.  An unrefined value carries nothing here.
        *checked* is `_type_facts`'s."""
        return (self._type_facts(term, ty, checked=checked)
                if isinstance(ty, RefinedType) else [])

    def declared_facts(
        self, term: z3.ExprRef, head: Sequence[z3.ExprRef],
        nested: Sequence[z3.ExprRef] = (),
    ) -> list[z3.ExprRef]:
        """The facts a value *term* DECLARED at *ty* carries — a parameter's,
        a predicate's binder's (`ContractVerifier._declared_type_facts`):
        its *head* facts (:py:meth:`head_facts`), returned as given.

        A declared value whose refinement is not fully stated — a predicate
        of its head, or one of the *nested* facts the verifier derived for
        the positions inside its type, holding a stand-in — is registered
        as a value no refutation may rest on (#1470, R4): the solver may
        choose a value the type forbids, and a `sat` over such a value is
        undecided, never a counterexample.
        """
        facts = list(head)
        if any(self._mentions_stand_in(f) for f in (*facts, *nested)):
            self._taint(term, (*facts, *nested))
        return facts

    def _taint(
        self, term: z3.ExprRef, by: Sequence[z3.ExprRef] | None = None,
        *, kind: Weak | None = None,
    ) -> None:
        """Register *term* as one no refutation may rest on (#1696, R4), of a
        kind (`Weak`): THE one writer of what `_mentions_stand_in` reads.

        *by* is what it was built on, where that is what taints it, and the
        term is then of the highest kind any of it holds.  *kind* is the
        lowest it can be: with *by*, a result some callee promises things of
        unless it is given, and without, a stand-in.  A term keeps the
        highest kind it is given, bar one: a stand-in that turns out to be
        its callee's one result (`Weak.TIED`) is what its arguments make it.
        """
        ident = term.get_id()
        found = kind or (Weak.UNREAD if by is None else Weak.PROMISED)
        found = max([found, *(
            at for at in Weak if at > found
            and any(self._mentions_stand_in(t, at) for t in by or ()))])
        if kind is not Weak.TIED:
            found = max(found, self._tainted_ids.get(ident, found))
        self._tainted_ids[ident] = found
        self._id_holders.append(term)
        self._opaque_tainted = True

    def _note_byte(self, node: ast.Expr, term: z3.ExprRef) -> None:
        """Hold every refutation to a `Byte`'s range where *node*, whose
        value is *term*, is a `Byte` or the number of one (#2158).

        A `Byte` is a term of the integer sort, and no proof is told its
        range (`byte_range`), so a model may give it 256, and a refutation
        over that names a value no `Byte` has.  The range goes with the
        premises of a refutation instead (`_unstated`).  Every expression of
        the type is translated by `translate_expr`, wherever its value comes
        from, so this is the one place.  A `Byte` with no term (an array's
        element, a generic's result) is read through `byte_to_int` alone,
        whose call is then the stand-in, so that call is held too."""
        if (term.sort() != z3.IntSort() or z3.is_int_value(term)
                or term.get_id() in self._byte_ids):
            return
        if not (isinstance(node, ast.FnCall) and node.name == "byte_to_int"):
            hook = self._recorded_type_hook
            ty = hook(node) if hook is not None else None
            if ty is None or strip_refinements(ty) != BYTE:
                return
        self._byte_ids.add(term.get_id())
        self._id_holders.append(term)
        self._unstated.extend(byte_range(term))

    def _inherit_disclosure(self, node: object, stand_in: z3.ExprRef) -> bool:
        """A stand-in term inherits the disclosure of the value it replaces.

        #1363's asymmetry, one layer down (#1418 review F1).  Where the SMT
        layer LOSES a value — a ``let`` whose RHS it cannot translate, an
        array literal whose elements it can only relate by axiom — it mints a
        fresh constant, and the recorded provenance of any disclosed call
        inside that expression is severed.  Every reader still takes the
        payload refinement off the binding's DECLARED type, so the fact
        survives while the taint does not, and a `Tuple(mk(x), 1)`
        destructured back out proved at Tier 1 over a value the program
        refutes.  Carrier-dependent, which is what made it easy to miss: the
        same spelling whose binding happens to translate demotes correctly.

        Called at every mint rather than at the two known callers, so a
        future stand-in is covered by existing code.  The walk is over ONE
        expression's subtree and runs only when a verifier is driving.

        #1928: the one place a stand-in's disclosure is decided.  A value
        is established only when every row that produces it has a check, so
        a node holding a narrowing row with none, or an operation call a
        handler clause with one answers, discloses the stand-in as a
        disclosed call does (the verifier asks the obligation table).
        Returns whether *stand_in* is disclosed.
        """
        found, sites = (self._disclosed_calls_in(node)
                        if self._disclosed_call_hook is not None
                        else (False, []))
        if not found and not (self._unchecked_producer_hook is not None
                              and self._unchecked_producer_hook(node)):
            return False
        self._disclosed_terms.append(stand_in)
        if sites:
            self._disclosed_term_sites.setdefault(
                stand_in.get_id(), []).extend(sites)
        return True

    def _disclosed_calls_in(self, node: object) -> tuple[bool, list[Any]]:
        """Whether *node*'s subtree contains a disclosed call, and its sites.

        Answers over the AST rather than the Z3 term precisely because this
        is the path where there is no usable term: the question is what the
        expression MEANS, not what survived translation of it.
        """
        found = False
        sites: list[Any] = []
        stack: list[object] = [node]
        seen: set[int] = set()
        while stack:
            cur = stack.pop()
            if id(cur) in seen:
                continue
            seen.add(id(cur))
            if isinstance(cur, (ast.FnCall, ast.ModuleCall)):
                hit, hit_sites = self._disclosed_call_hook(cur)
                if hit:
                    found = True
                    sites.extend(hit_sites)
            if isinstance(cur, ast.Node):
                stack.extend(
                    getattr(cur, f.name) for f in dataclasses.fields(cur))
            elif isinstance(cur, (list, tuple)):
                stack.extend(cur)
        return found, sites

    def _mentions_float_stand_in(self, term: z3.ExprRef) -> bool:
        """Whether *term* holds a `Float64` stand-in itself, an
        ``_opaque_``-named constant of the floating-point sort.

        The stand-in, not a value built on one: a call's result over a
        stand-in argument carries its callee's `ensures`, which can decide
        the goal whatever the argument (`examples/ephemeris.vera`'s
        `right_ascension`, whose range comes back through `wrap_deg`), so a
        goal over such a result is still asked."""
        if not self._opaque_tainted:
            return False
        seen: set[int] = set()
        stack: list[z3.ExprRef] = [term]
        while stack:
            t = stack.pop()
            tid = t.get_id()
            if tid in seen:
                continue
            seen.add(tid)
            if (z3.is_app(t) and t.num_args() == 0
                    and isinstance(t.sort(), z3.FPSortRef)
                    and t.decl().name().startswith("_opaque_")):
                return True
            stack.extend(t.children())
        return False

    def _mentions_stand_in(
        self, term: z3.ExprRef, at_least: Weak = Weak.PROMISED,
    ) -> bool:
        """Whether *term* holds a term no refutation may rest on (#1696,
        R4), of the kind *at_least* or a higher one: a stand-in or a value
        built on one, by `_taint`'s record, or any ``_opaque_``-named
        constant, which is `Weak.UNREAD` where nothing is recorded of it.
        Iterative with an id-keyed seen-set (shared subterms are common in
        translated goals)."""
        seen: set[int] = set()
        stack: list[z3.ExprRef] = [term]
        while stack:
            t = stack.pop()
            tid = t.get_id()
            if tid in seen:
                continue
            seen.add(tid)
            kind = self._tainted_ids.get(tid)
            if kind is not None:
                if kind >= at_least:
                    return True
            elif (z3.is_app(t) and t.num_args() == 0
                    and t.decl().name().startswith("_opaque_")):
                return True
            stack.extend(t.children())
        return False

    def _translate_block(
        self, block: ast.Block, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate a block expression: process statements then final expr."""
        current_env = env
        # #804: a bare assert/assume makes its predicate hold for LATER
        # statements, so a subsequent call's precondition — checked here during
        # translation (#730), one phase before the obligation walks — sees it.
        # Facts are pushed onto `_path_conditions` AFTER the statement
        # (forward-only) and dropped at block exit by the finally (branch-local);
        # `check_valid` folds `_path_conditions` into each call-precondition
        # check.  The finally also covers the early `return None` paths, so an
        # untranslatable statement after an assert never leaks the fact into the
        # post-translation walks.
        pc_depth = len(self._path_conditions)
        try:
            for stmt in block.statements:
                if isinstance(stmt, ast.LetStmt):
                    val = self.translate_expr(stmt.value, current_env)
                    if val is None:
                        # A value the translation has no term for is a
                        # stand-in of its recorded type (#1696, R1; #1199
                        # before it, for an effect-op result), so the block
                        # continues past it and a later call's precondition
                        # is still checked.  None here is a value with no
                        # sort at all — a closure, a `Unit` — which keeps
                        # the pre-#1199 bail.
                        return None
                    # Extract slot type name from the let binding
                    type_name = self._type_expr_to_slot_name(stmt.type_expr)
                    if type_name is None:  # pragma: no cover
                        return None
                    current_env = self.bind_let(
                        stmt, type_name, val, current_env)
                elif isinstance(stmt, ast.ExprStmt):
                    # #730: translate a statement-position expression for its side
                    # effect of checking call preconditions (E501) — a call whose
                    # result is discarded must still be checked against its
                    # requires(...).  The value is dropped: a statement
                    # contributes nothing to the block result and `current_env`
                    # is unchanged (an ExprStmt binds no slot).  An untranslatable
                    # statement (effect op, quantifier, anon fn) returns None,
                    # which we IGNORE — it must NOT abort the block's Tier-1
                    # verification of the surrounding decidable obligations.  The
                    # #727 dedup (keyed on the precondition's identity + the
                    # call's SPAN — not node identity) makes re-translation
                    # duplicate-free.
                    self.translate_expr(stmt.expr, current_env)
                    # #804: thread the assert/assume fact forward (see above).
                    if isinstance(stmt.expr, (ast.AssertExpr, ast.AssumeExpr)):
                        fact = self.translate_expr(stmt.expr.expr, current_env)
                        if fact is not None:
                            if isinstance(stmt.expr, ast.AssumeExpr):
                                self.note_assumed()
                            self._path_conditions.append(fact)
                elif isinstance(stmt, ast.LetDestruct):
                    # #764: model the destructure instead of truncating the
                    # block.  Each component is bound to the RHS datatype's
                    # accessor term, leftmost-first — the checker's binding
                    # order (`_check_let_destruct`), so De Bruijn indices
                    # agree: for `let Tuple<@Int, @Int> = ...` the FIRST
                    # component is `@Int.1` and the second `@Int.0`.  Raw
                    # projections only, mirroring the LetStmt arm above: no
                    # extra @Nat/refinement facts are assumed here — the
                    # narrowing walks (`_obligate_destructure_narrowings`)
                    # obligate those separately, exactly as they do for a
                    # plain `let @Nat = ...`.  An RHS the SMT layer cannot
                    # project (untranslatable, or not modelled as a Z3
                    # datatype) falls to the #1199 opaque path: one fresh
                    # unconstrained constant per component, sorted from the
                    # checker's recorded source tuple type — later E501
                    # checks still run, against opaque values.  Only when
                    # even that type is unavailable does the pre-#764
                    # conservative bail remain.
                    val = self.translate_expr(stmt.value, current_env)
                    idx: int | None = None
                    if val is not None:
                        idx = self._find_ctor_index(
                            val.sort(), stmt.constructor)
                        if (idx is None
                                and isinstance(val.sort(), z3.DatatypeSortRef)
                                and val.sort().num_constructors() == 1):
                            # The shape named by its TYPE (`let Box<…>`, an
                            # alias of it, an imported type by its link
                            # name `mod$lib$Box`), which the checker
                            # accepted for the value's one constructor: a
                            # linked name that is no constructor of the sort
                            # is a type's or an alias's.  A shape named by
                            # its constructor is found above under the link
                            # name the linker gave it (#1924).
                            idx = 0
                        if (idx is not None
                                and val.sort().constructor(idx).arity()
                                != len(stmt.type_bindings)):
                            idx = None  # malformed arity — unprojectable
                    comps: list[z3.ExprRef] = []
                    if val is not None and idx is not None:
                        comps = [
                            val.sort().accessor(idx, i)(val)
                            for i in range(len(stmt.type_bindings))
                        ]
                        # A refined or `@Nat` component reads the value its
                        # bind's guard establishes, whatever its value, as a
                        # `let`'s binder does (#1696, #1563): the post-fact
                        # rule, so a refused or guarded bind's predicate
                        # holds for the rest of its scope.
                        comps = self.guarded_components(stmt, val, comps)
                        self._assume_destructure_readings(stmt, val, idx)
                    else:
                        # The opaque fallback derives component sorts from
                        # the source type's arguments, which equal the
                        # field types positionally ONLY for the variadic
                        # Tuple pseudo-constructor (definitionally: one
                        # field per type argument, in order).  A general
                        # ADT constructor may reorder or repeat its type
                        # parameters (`data Rev<A, B> { R(B, A) }`), where
                        # `type_args[i]` is the wrong sort for field `i` —
                        # so a non-tuple opaque destructure keeps the
                        # conservative bail (CodeRabbit, PR #1200 round 4).
                        if stmt.constructor != "Tuple":
                            return None
                        hook = getattr(self, "_recorded_type_hook", None)
                        rhs_ty = hook(stmt.value) if hook else None
                        # Through the shared helper, so a refinement OVER
                        # a refinement reaches the ADT underneath too — a
                        # hand-rolled one-level unwrap left a `RefinedType`
                        # here and the `AdtType` test below then bailed
                        # (CodeRabbit, outside-diff at 7e161677).
                        if rhs_ty is not None:
                            rhs_ty = strip_refinements(rhs_ty)
                        if not (isinstance(rhs_ty, AdtType)
                                and rhs_ty.type_args is not None
                                and len(rhs_ty.type_args)
                                == len(stmt.type_bindings)):
                            return None
                        for i, src_ty in enumerate(rhs_ty.type_args):
                            opaque = self._stand_in(
                                stmt.value, current_env, f"destr{i}",
                                ty=src_ty)
                            if opaque is None:
                                return None
                            comps.append(opaque)
                    for te, comp in zip(stmt.type_bindings, comps):
                        comp_name = self._type_expr_to_slot_name(te)
                        if comp_name is None:  # pragma: no cover
                            return None
                        current_env = current_env.push(comp_name, comp)
                else:
                    # Unknown statement type
                    return None  # pragma: no cover
            self._known_lasts[id(block)] = self.known_form(
                block.expr, current_env)
            return self.translate_expr(block.expr, current_env)
        finally:
            del self._path_conditions[pc_depth:]

    # -----------------------------------------------------------------
    # Match and constructor translation
    # -----------------------------------------------------------------

    def _arm_source_facts(
        self, scrutinee_ast: ast.Expr, scrutinee_z3: z3.ExprRef,
        pattern: ast.Pattern,
    ) -> list[z3.ExprRef]:
        """Source-type facts to assume while translating *pattern*'s arm body —
        via the verifier-injected ``_subpattern_fact_hook`` — so a call
        precondition inside the arm sees a refined sub-pattern binding's
        invariant (CR PR-review).  Empty when no hook is set (pure-SMT tests)
        or the pattern is not a constructor pattern.  Called inside the
        arm (:meth:`branch`)."""
        if (self._subpattern_fact_hook is None
                or not isinstance(pattern, ast.ConstructorPattern)):
            return []
        # #1925: the caller holds this under `stamped_at` the arm body's
        # entry, so what the hook publishes is stamped where the arm starts.
        withheld_from = len(self._tainted_facts)
        kept_from = len(self._narrowed_facts)
        facts = self._subpattern_fact_hook(
            scrutinee_ast, scrutinee_z3, pattern, self)
        # #1897: a fact the hook keeps (`assume_narrowed`) or withholds
        # because a narrowing gave the scrutinee its type is the fact the
        # arm would assume, so it is held in the form the arm assumes it
        # (below): under the path to the `match`, the arm's condition and
        # the bindings of the calls being modelled (`_guard_fact`).  Held
        # bare, a callee's `requires` `match` read it of the argument
        # outright: a kept one on the first attempt of every later query
        # (PR #1933 review), a withheld one on the second, as #1706 closed
        # for the facts the arm returns.  Held without the path, it was
        # read in the other branch of an `if` and after it (#1925).
        self._hold_published(kept_from, withheld_from, self._guard_fact)
        return list(facts) if facts else []

    def _assume_destructure_readings(
        self, stmt: ast.LetDestruct, value: z3.ExprRef, idx: int,
    ) -> None:
        """What a destructure's binder of a recursive data type reads of
        the level its type states (#1930), through the verifier-injected
        ``_destructure_reading_hook`` (``ContractVerifier.
        _destructure_readings``), as a `match` arm's binder reads it
        (:py:meth:`_arm_source_facts`): stamped where the binders are bound,
        the value's exit, and held under the path to the destructure and
        the bindings of the calls being modelled (`_guard_fact`), the facts
        the gate publishes as well."""
        hook = self._destructure_reading_hook
        if hook is None:
            return
        with self.stamped_at(stmt.value, entry=False):
            withheld_from = len(self._tainted_facts)
            kept_from = len(self._narrowed_facts)
            facts = hook(stmt.value, value, idx, self)
            self._hold_published(kept_from, withheld_from, self._guard_fact)
            for fact in facts:
                self.assume(self._guard_fact(fact))

    def _translate_match(
        self, expr: ast.MatchExpr, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate a match expression to a Z3 If-chain.

        Tracks pattern conditions in ``_path_conditions`` while
        translating each arm's body so that call-site precondition
        checks can see which arm is active.

        An arm selects the value only by an exact condition (#1562): one
        that held of values its pattern does not match took them from the
        arms after it, whose results the proof then never saw.  A match
        with an earlier arm whose condition is inexact is not translated,
        as one with an arm no condition can be stated for never was.
        """
        scrutinee = self.translate_expr(expr.scrutinee, env)
        if scrutinee is None:
            return None

        # Build reverse If-chain: last arm is the default
        arms = list(expr.arms)
        if not arms:  # pragma: no cover
            return None

        readings = [self._pattern_condition(scrutinee, arm.pattern)
                    for arm in arms]

        # #1925: the arms are translated last first, so an arm's facts are
        # stamped at its body's entry, which is after every row of the arms
        # before it in evaluation order: those rows do not read them.
        #
        # The last arm is the default, and an arm that never returns is no
        # arm of the value (#2072): it is read for what it checks and learns,
        # and its condition is false past the join, whether or not the other
        # arms' value has a term (a `()` has none).
        ends = [False] * len(arms)
        result: z3.ExprRef | None = None
        stated = True
        for index in reversed(range(len(arms))):
            cond, exact = readings[index].condition, readings[index].exact
            if index < len(arms) - 1 and (cond is None or not exact):
                return None
            entered, body = self._translate_arm(
                expr, scrutinee, readings, index, env)
            if not entered:
                return None
            ends[index] = self._never_returns(arms[index].body)
            if ends[index]:
                continue
            if body is None:
                if not any(self._has_type_never(node) for arm in arms
                           for node in fold.walk(arm.body)
                           if isinstance(node, ast.Expr)):
                    return None  # no arm can be one that never returns
                stated = False
            elif stated:
                result = body if result is None else z3.If(cond, body, result)
        if any(ends) and not (
                (all(ends) or all(
                    readings[i].exact for i, end in enumerate(ends) if end))
                and self._completed(expr, [
                    self.arm_condition(readings, i)
                    for i, end in enumerate(ends) if end],
                    returning=not all(ends))):
            return None
        return result if stated else None

    def _translate_arm(
        self, expr: ast.MatchExpr, scrutinee: z3.ExprRef,
        readings: Sequence[PatternCondition], index: int, env: SlotEnv,
    ) -> tuple[bool, z3.ExprRef | None]:
        """Arm *index*'s body, translated where the arm runs
        (`arm_condition`) with the pattern's binders and the facts it
        establishes, and whether the pattern could be bound at all."""
        arm = expr.arms[index]
        condition = self.arm_condition(readings, index)
        arm_env = self._bind_pattern(
            scrutinee, arm.pattern, env,
            self._arm_guarded_binders(
                expr, scrutinee, index, readings[index], condition))
        if arm_env is None:
            return False, None
        with self.branch(condition):
            with self.stamped_at(arm.body, entry=True):  # #1925
                facts = self._arm_source_facts(
                    expr.scrutinee, scrutinee, arm.pattern)
                for f in facts:
                    # Global implication: the fact holds wherever THIS arm
                    # is taken, the arm's condition and the path to the
                    # `match` both in the path conditions `_guard_fact`
                    # reads, so the refined-RETURN goal (checked after this
                    # match translates, once path conditions have popped)
                    # can use `arm-taken => fact`, not only the in-arm
                    # precondition checks that read `_path_conditions` live
                    # (CR PR-review), and a row on a path that does not take
                    # the arm cannot (#1925).
                    self.assume(self._guard_fact(f))
            # Pushed after every one is assumed, so no fact is guarded by
            # itself (`_guard_fact` reads the path conditions).
            self._path_conditions.extend(facts)
            return True, self.translate_expr(arm.body, arm_env)

    def _arm_guarded_binders(
        self, expr: ast.MatchExpr, scrutinee: z3.ExprRef, index: int,
        own: PatternCondition, condition: z3.ExprRef,
    ) -> dict[int, z3.ExprRef] | None:
        """The fresh values arm *index* binds its guarded refined binders to
        (#1480 review; `ContractVerifier._guarded_binder_values`).

        Its bind runs on the path to the `match` where the arm does,
        *condition* (`arm_condition`).  Called before the arm is entered.

        Only for a pattern whose own condition is exact (*own*): the binder
        of any other is left the projection, with no fact.
        """
        if self._guarded_binder_hook is None or not own.exact:
            return None
        return cast("dict[int, z3.ExprRef]", self._guarded_binder_hook(
            expr.scrutinee, scrutinee, expr.arms[index].pattern, self,
            [*self._path_conditions, condition]))

    def record_guarded_value(
        self, fresh: z3.ExprRef, projection: z3.ExprRef,
    ) -> None:
        """Pair a guarded binder's fresh value with its projection, so an
        assumption that reads the value is stated over the projection."""
        self._guarded_values.append((fresh, projection))

    def over_projections(self, term: z3.ExprRef) -> z3.ExprRef:
        """*term* with every guarded binder's fresh value replaced by the
        projection it stands for (#1480 review).

        What the term then says is what it says where no binder is fresh.
        The fresh value's fact (`taken ⟹ fresh == projection ∧ P(fresh)`)
        reaches only a query that reads it, and an ASSUMPTION is read by
        every query without being read by any, so one over a fresh value
        said nothing about the projection: `mk`'s `ensures(match
        @Option<Int>.result { Some(@Pos) -> @Pos.0 > 5, … })` told its caller
        nothing about the payload.  Nothing is added beyond what the
        assumption states: the binder's predicate is not asserted, so no fact
        outlives the query it was read by."""
        if not self._guarded_values:
            return term
        pairs = {f.get_id(): (f, p) for f, p in self._guarded_values}
        for _ in range(len(pairs) + 1):
            found = self._ids_in([term], set(pairs))
            if not found:
                return term
            term = z3.substitute(term, *(pairs[i] for i in found))
        return term  # pragma: no cover — a projection never embeds itself

    def assume(
        self, fact: z3.ExprRef, *, everywhere: bool = False,
        of_type: z3.ExprRef | None = None,
    ) -> None:
        """Assert *fact* into the solver's base context, stated over the
        projections of any guarded binder it reads (`over_projections`).
        Every assertion outside a query's own push/pop goes through here.

        A fact learned at a point of the body (`_current_stamp`) is asserted
        behind that point's tracker, so a query made at an earlier point,
        which does not enable the tracker, does not read it (#1925).  A fact
        that holds at every point (*everywhere*: `assume_everywhere`) is
        stamped at the entry wherever it is learned, and every query reads
        from the entry, so a fact stamped there needs no tracker.

        *of_type* is the value whose type states the fact, where one does:
        the fact is recorded of it as given, so it is stated here alone and
        `_no_value_meets` reads it too (`note_type_facts`)."""
        if of_type is not None:
            self.note_type_facts(of_type, [fact])
        fact = self.over_projections(fact)
        self._note_known_in_base([fact])
        stamp = ENTRY if everywhere else self._current_stamp()
        if stamp == ENTRY:
            self.solver.add(fact)
            return
        tracker = self._trackers.get(stamp)
        if tracker is None:
            tracker = z3.Bool(f"_at_{stamp.at}")
            self._trackers[stamp] = tracker
        self.solver.add(z3.Implies(tracker, fact))

    def _note_known_in_base(self, facts: list[z3.ExprRef]) -> None:
        """Record the known calls that *facts*, premises of every query,
        read, so `known_facts` gives each query their values: THE one writer
        of the record.  A fact is one the solver holds (`assume`) or was
        told of (`_one_result`)."""
        if facts and self._known_values:
            self._known_in_base |= self._ids_in(
                facts, set(self._known_values))

    def assume_everywhere(
        self, fact: z3.ExprRef, *, of_type: z3.ExprRef | None = None,
    ) -> None:
        """Assert *fact*, which holds at every point (an axiom of a
        function, a size's `>= 0`, a parameter's type), wherever it is
        learned.  THE one way to say so: a fact assumed any other way is
        read only between the points it was learned at and holds to.
        *of_type* is `assume`'s."""
        self.assume(fact, everywhere=True, of_type=of_type)

    def _find_ctor_index(
        self, sort: z3.SortRef, ctor_name: str,
    ) -> int | None:
        """Find the index of a constructor by name in a Z3 ADT sort; None
        where the sort has no constructor of that name (a destructure that
        names its shape by the type, `let Box<…>`)."""
        if not isinstance(sort, z3.DatatypeSortRef):
            return None
        for i in range(sort.num_constructors()):
            if sort.constructor(i).name() == ctor_name:
                return i
        return None

    def _pattern_condition(
        self, scrutinee: z3.ExprRef, pattern: ast.Pattern
    ) -> PatternCondition:
        """When *pattern* matches *scrutinee*: the conjunction of the tests
        the pattern makes, to its full depth (`vera.patterns.tests`, #1697),
        each on the value its path reaches through the constructors'
        accessors — `is(Some)(x) ∧ is(None)(Some_0(x))` for `Some(None)`, a
        literal an equality on its accessor, a wildcard or a binding pattern
        no test at all."""
        found = patterns.tests(pattern)
        if not found:
            return PatternCondition(z3.BoolVal(True), True)
        parts: list[z3.ExprRef] = []
        for test in found:
            value = self._pattern_path_value(scrutinee, test.path)
            part = (None if value is None
                    else self._pattern_test_condition(value, test.head))
            if part is not None:
                parts.append(part)
        if not parts:
            return PatternCondition(None, False)
        return PatternCondition(
            parts[0] if len(parts) == 1 else z3.And(*parts),
            len(parts) == len(found))

    def _pattern_path_value(
        self, value: z3.ExprRef, path: tuple[patterns.Step, ...],
    ) -> z3.ExprRef | None:
        """The value *path* reaches from *value*, through each step's
        constructor accessor, the field read by the pattern's own position
        as `_bind_pattern` binds it; ``None`` where the value's sort has no
        such constructor."""
        for step in path:
            sort = value.sort()
            idx = self._find_ctor_index(sort, step.constructor)
            if idx is None:
                return None
            value = sort.accessor(idx, step.index)(value)
        return value

    def _pattern_test_condition(
        self, value: z3.ExprRef, at: patterns.CtorHead | patterns.LitHead,
    ) -> z3.ExprRef | None:
        """One test of a pattern on *value*; ``None`` where the SMT layer
        cannot state it: a `String` literal, which no pattern condition has
        modelled, or a test on a value of another sort."""
        if isinstance(at, patterns.CtorHead):
            sort = value.sort()
            idx = self._find_ctor_index(sort, at.name)
            if idx is None:  # pragma: no cover — the checker types the pattern
                return None
            return sort.recognizer(idx)(value)
        if at.kind == "Int" and value.sort().eq(z3.IntSort()):
            return value == z3.IntVal(at.value)
        if at.kind == "Bool" and value.sort().eq(z3.BoolSort()):
            return value == z3.BoolVal(at.value)
        return None

    def _bind_pattern(
        self,
        scrutinee: z3.ExprRef,
        pattern: ast.Pattern,
        env: SlotEnv,
        guarded: Mapping[int, z3.ExprRef] | None = None,
    ) -> SlotEnv | None:
        """Extend *env* with bindings introduced by *pattern*.

        *guarded* maps the id of a value a binder would receive to the fresh
        value that binder is bound to instead: a refined binder whose bind
        codegen guards, which the verifier gives its predicate after the bind
        (`ContractVerifier._guarded_binder_values`, #1480 review).
        """
        if isinstance(pattern, (
            ast.NullaryPattern, ast.WildcardPattern,
            ast.IntPattern, ast.BoolPattern, ast.StringPattern,
        )):
            return env

        if isinstance(pattern, ast.BindingPattern):
            slot_name = self._type_expr_to_slot_name(pattern.type_expr)
            if slot_name is None:  # pragma: no cover
                return None
            value = (guarded.get(scrutinee.get_id(), scrutinee)
                     if guarded else scrutinee)
            return env.push(slot_name, value)

        if isinstance(pattern, ast.ConstructorPattern):
            sort = scrutinee.sort()
            idx = self._find_ctor_index(sort, pattern.name)
            if idx is None:  # pragma: no cover
                return None
            cur = env
            for i, sub_pat in enumerate(pattern.sub_patterns):
                accessor = sort.accessor(idx, i)
                field_val = accessor(scrutinee)
                bound = self._bind_pattern(field_val, sub_pat, cur, guarded)
                if bound is None:  # pragma: no cover
                    return None
                cur = bound
            return cur

        return None  # pragma: no cover

    def _constructed_sort(self, expr: ast.Expr) -> z3.SortRef | None:
        """The sort a construction is modelled at: the sort of the type the
        checker gave it (#1525), through the verifier's
        ``_constructed_type_hook``, whatever file declares the type.  ``None``
        where no verifier is driving, or the type has no sort."""
        hook = self._constructed_type_hook
        ty = hook(expr) if hook is not None else None
        if ty is None:
            return None
        return self._vera_type_to_z3_sort(ty)

    def _translate_nullary_ctor(
        self, expr: ast.NullaryConstructor
    ) -> z3.ExprRef | None:
        """Translate a nullary constructor (e.g. ``Nil``) to Z3, at the sort of
        the type the checker gave it (:meth:`_constructed_sort`): ``None`` in
        ``Some(None)`` is the inner ``Option``'s, whatever else is cached
        (#994).

        An OWNER-stamped reference is the compiler's own, built after the
        check and typed by no table, and says which data type it means: the
        ``Less`` that ``_translate_compare``'s chain holds is ``Ordering``'s, so a user
        ``data ZzBox { Pad(Bool), Less }`` cannot capture it (#1414)."""
        if expr.owner is not None:
            sort = self._get_or_create_adt_sort(expr.owner, ())
        else:
            sort = self._constructed_sort(expr)
        if sort is None:
            return None
        idx = self._find_ctor_index(sort, expr.name)
        if idx is None:
            return None
        return sort.constructor(idx)()

    def _translate_ctor_call(
        self, expr: ast.ConstructorCall, env: SlotEnv
    ) -> z3.ExprRef | None:
        """Translate a constructor call (e.g. ``Cons(1, Nil)``) to Z3, at the
        sort of the type the checker gave the construction
        (:meth:`_constructed_sort`, #1525): ``Some(Some(x))``'s outer ``Some``
        is an ``Option<Option<Int>>`` (#918), a construction of a type the
        function names nowhere has the sort its type has (the 21 October line
        of #1525), and one of a type a module declares has its module's.  An
        argument whose sort the constructor does not take is no term of it,
        a Tier-3 demotion the callers handle (#1360)."""
        sort = self._constructed_sort(expr)
        if sort is None:
            return None
        idx = self._find_ctor_index(sort, expr.name)
        if idx is None:
            return None
        z3_args: list[z3.ExprRef] = []
        for arg in expr.args:
            z3_arg = self.translate_expr(arg, env)
            if z3_arg is None:
                return None
            z3_args.append(z3_arg)
        ctor = sort.constructor(idx)
        if not _ctor_accepts(ctor, z3_args):
            return None
        built = ctor(*z3_args)
        if (self._construction_hook is not None
                and self._constructed_type_hook is not None):
            # A constructor of no fields has no level to read.
            self._construction_hook(
                self, self._constructed_type_hook(expr), built)
        return built

    def _type_expr_to_slot_name(self, te: ast.TypeExpr) -> str | None:
        """The slot-binding name of *te*, as the checker binds it (#1208).

        Delegates to :func:`vera.naming.slot_name` against this context's
        ``_alias_env`` (threaded from both cold drivers, rebound per program
        on the warm session).  Syntactic head, RESOLVED type arguments, so
        the SMT slot environment is keyed exactly as the checker's was — and
        as `_translate_slot_ref` looks it up.
        """
        return naming.slot_name_or_none(te, self._alias_env)

    # -----------------------------------------------------------------
    # Validity checking
    # -----------------------------------------------------------------

    def _guard_fact(self, fact: z3.ExprRef) -> z3.ExprRef:
        """Scope an assumed fact to the branch it was learned in.

        A callee's `ensures` (and a refined return's predicate) is only
        guaranteed on the paths where the call actually executes.  Asserting it
        bare puts it on the solver's BASE stack, where it outlives the enclosing
        ``if`` — `check_valid` folds ``_path_conditions`` around the *goal* only,
        so a fact learned under ``cond`` silently becomes unconditional.

        That is unsound, and circularly so: `dec5 requires(@Nat.0 >= 5)
        ensures(@Nat.result == @Nat.0 - 5)` injects `ret == @Nat.0 - 5`, which
        with `@Nat`'s implicit `ret >= 0` entails `@Nat.0 >= 5` — the very
        precondition the branch guard was there to establish.  A caller's false
        `ensures(@Nat.0 >= 5)` then proves at Tier 1.  Two calls in
        mutually-exclusive arms inject contradictory facts, the base solver goes
        UNSAT, and *every* obligation discharges vacuously — including the E501s
        this translator exists to raise.

        A `match` arm's facts are guarded the same way (#1925): held under
        the arm's condition alone, they reached the other branch of an
        enclosing `if` and the code after the `match`.  Guarding keeps each
        fact exactly as strong as the path that earned it (PR #953 review).

        A fact is equally only as strong as the ARGUMENTS that earned it
        (#1706): the callee guarantees it of arguments that fit its
        parameters, so it is assumed under ``_call_bindings`` as well, the
        facts the arguments of each call being modelled owe.  The path alone
        left `nat_id(@Int.0)`'s `ret == @Int.0` free to discharge the very
        `@Int.0 >= 0` its argument owed.
        """
        conditions = [*self._path_conditions, *self._call_bindings]
        if conditions:
            return z3.Implies(z3.And(*conditions), fact)
        return fact

    def check_valid(
        self,
        goal: z3.ExprRef,
        assumptions: list[z3.ExprRef],
        *,
        own: object = None,
        in_range: bool = False,
        builtin_call: bool = False,
    ) -> SmtResult:
        """Check if assumptions ⟹ goal is valid.

        *own* is the value a NARROWING's obligation is over (#1897): the
        facts withheld because a narrowing of that value published them are
        its own goal, so they are left out of its second attempt as well, and
        a narrowing nothing else establishes is refuted, not demoted.

        Uses refutation: assert assumptions and ¬goal.
        Also includes any accumulated ``_path_conditions`` from
        if/match branches so branch-guarded preconditions verify.
        - unsat → goal always holds (verified)
        - sat → counterexample found (violated), unless the query rests on a
          stand-in and the goal holds for some value of it (opaque, #1696)
        - unknown → solver timeout or incomplete (unknown)
        - provable only with a fact that has ended → ended (#2074)
        - provable only with a disclosed fact → disclosed (#1363)

        WITHHELD FACTS ARE KEPT FROM THE FIRST ATTEMPT.  A declared-type
        fact whose own obligation resolved not-proved-not-guarded is not a
        fact this run established, and one learned in a handled body is
        established only to the body's end; a goal that needs either is not
        proved.  The goal is asked without them; only if that fails are they
        added (`Offered`: the ended ones, then the disclosed ones too), and a
        goal that then holds is reported ``ended`` or ``disclosed`` — Tier 3,
        never Tier 1.  Withheld facts may contradict one another or the
        path, which can only turn a goal into Tier 3.  A refutation that
        does not stand beside them is ``opaque`` in the same way: a withheld
        fact learned in a branch nothing says is entered proves nothing
        after it, and the program is not refused for that (#2072).
        What a known call's value may change is `_known_verdict`'s to say.
        Asking in that order is what distinguishes "proved" from "proved from
        something we admitted we could not establish", which asserting them
        into the base context makes indistinguishable.

        *in_range*: the goal asks what a type states of a value (an
        `int_overflow`, `nat_sub` or `nat_bind` row, #1928), so a call's
        facts are assumed only where its arguments meet their parameters'
        whole premise, ranges and a `Nat` inside the type included
        (``_range_premise``): a callee's postcondition proved from its
        parameter's range is not evidence of the argument's.

        *builtin_call*: the goal is the precondition of a built-in's call,
        which `_known_verdict` holds to more than any other.
        """
        saved = self._own_excluded
        if own is not None:
            # #1897: a narrowing's own query is never offered a fact read
            # off the type that narrowing gave its value, on either attempt:
            # established (a checked row's) or withheld (an unchecked one's).
            # Its OWN value only: a narrowing of a component read off
            # another narrowed value reads that value's facts as any query
            # does.
            own_id = self._term_id(own)
            self._own_excluded = (
                self._made_from(own_id) if own_id in self._narrowed_ids
                else frozenset())
        try:
            return self._known_verdict(
                goal, assumptions, in_range=in_range,
                builtin_call=builtin_call)
        finally:
            self._own_excluded = saved

    def _offered_verdict(
        self, goal: z3.ExprRef, assumptions: list[z3.ExprRef], *,
        in_range: bool,
    ) -> SmtResult:
        """*goal* asked from the established facts, then with those withheld
        from them, in the order `check_valid` gives."""
        result = self._check_refutation(
            goal, assumptions, in_range=in_range,
            offered=Offered.ESTABLISHED)
        if result.status == "verified":
            return result
        for offered, present in (
                (Offered.ENDED, self._any_ended()),
                (Offered.DISCLOSED, bool(self._tainted_facts))):
            if not present:
                continue
            again = self._check_refutation(
                goal, assumptions, in_range=in_range, offered=offered)
            if again.status == "verified":
                return SmtResult(status=offered.name.lower())
            if (again.status, result.status) == ("opaque", "violated"):
                result = again
        return result

    def _made_from(self, own_id: int) -> frozenset[int]:
        """*own_id* and every noted id whose lineage reaches it
        (`_narrowed_parents`): the values made from that narrowed one."""
        found = {own_id}
        grew = True
        while grew:
            grew = False
            for tid, parents in self._narrowed_parents.items():
                if tid not in found and parents & found:
                    found.add(tid)
                    grew = True
        return frozenset(found)

    def narrowed_ids_in(self, term: object) -> set[int]:
        """The ids of the narrowed values (`_narrowed_terms`, #1897) that
        occur in *term*."""
        if term is None or not self._narrowed_terms:
            return set()
        try:
            top = term.get_id()  # type: ignore[attr-defined]
        except (AttributeError, z3.Z3Exception):
            return set()
        # Each subterm's answer is kept (`_narrowed_below`, with the term
        # itself, so its id is not reused while the answer stands), so a
        # chain of terms each holding the last is walked once, not once per
        # link: the hook asks this of every node it meets.
        cache = self._narrowed_below
        wanted = self._narrowed_ids
        stack: list[tuple[Any, bool]] = [(term, False)]
        while stack:
            cur, children_done = stack.pop()
            try:
                cur_id = cur.get_id()
                kids = cur.children()
            except (AttributeError, z3.Z3Exception):  # pragma: no cover
                continue
            if cur_id in cache:
                continue
            if not children_done:
                stack.append((cur, True))
                stack.extend((k, False) for k in kids)
                continue
            found = {cur_id} & wanted
            for k in kids:
                try:
                    found |= cache.get(k.get_id(), (None, frozenset()))[1]
                except (AttributeError, z3.Z3Exception):  # pragma: no cover
                    continue
            cache[cur_id] = (cur, frozenset(found))
        return set(cache.get(top, (None, frozenset()))[1])

    @staticmethod
    def _term_id(term: object) -> int | None:
        try:
            return int(term.get_id())  # type: ignore[attr-defined]
        except (AttributeError, z3.Z3Exception):
            return None

    def unestablished_narrowed_ids(self) -> set[int]:
        """The narrowed values (#1897) an unchecked narrowing row gave their
        type, whose reader facts only that row's proof establishes."""
        return self._unestablished_ids

    def assume_narrowed(
        self, facts: Sequence[z3.ExprRef], owners: set[int],
    ) -> None:
        """Take *facts*, read off a type checked narrowings gave the values
        *owners* (#1897), as premises of every query but the narrowings'
        own (`check_valid`'s *own*)."""
        key = frozenset(owners)
        for fact in facts:
            self._narrowed_facts.append((fact, key, self._held_stamp(fact)))

    def _hold_published(
        self, kept_from: int, withheld_from: int,
        scope: Callable[[z3.ExprRef], z3.ExprRef],
    ) -> None:
        """Put the facts the reader gate published past the two marks into
        the form *scope* gives a fact (#1897): the kept ones
        (`assume_narrowed`) and the withheld ones a narrowing owns alike.

        The gate stores both as it reads them, and only the site that asked
        knows the scope they hold in: the branch, the arm, the bindings of
        the calls being modelled.  A site that scopes the facts it is handed
        back and not these leaves a kept one a premise of every later query
        on any path, and a withheld one a premise of every retry.  Both
        lists move here, so no site scopes one and not the other (PR #1933
        review)."""
        for i in range(kept_from, len(self._narrowed_facts)):
            fact, kept_by, stamp = self._narrowed_facts[i]
            # #1925: scoped, not moved.
            self._narrowed_facts[i] = (scope(fact), kept_by, stamp)
        for i in range(withheld_from, len(self._tainted_facts)):
            fact, stamp = self._tainted_facts[i]
            owners = self._withheld_owners.get(fact.get_id())
            if owners is None:
                continue  # a disclosed producer's, held as #1363 holds it
            held = scope(fact)
            self._tainted_facts[i] = (held, stamp)
            self._withheld_owners[held.get_id()] = owners

    def note_narrowed(
        self, term: z3.ExprRef, established: bool = True,
        parents: Iterable[int] = (),
    ) -> None:
        """Record *term* as a value a narrowing in this function gave a type
        its own does not state (#1897); *established* is False where the
        row is not checked, and a value any such row gave stays so.
        *parents* are the narrowed ids *term* was made from: THE one record
        of a term's lineage, which `check_valid`'s *own* follows."""
        tid = term.get_id()
        lineage = set(parents) - {tid}
        if lineage:
            self._narrowed_parents.setdefault(tid, set()).update(lineage)
        if not established:
            self._unestablished_ids.add(tid)
        if tid in self._narrowed_ids:
            return
        self._narrowed_terms.append(term)
        self._narrowed_ids.add(tid)
        if tid in self._narrowed_below:
            # A term walked before holds this one only if this one was
            # walked with it, so the answers kept stand unless it was.
            self._narrowed_below.clear()

    def withhold_narrowed(
        self, facts: Sequence[z3.ExprRef], owners: set[int],
    ) -> None:
        """Hold *facts* apart as `_tainted_facts`, each keyed to the narrowed
        values *owners* it was read off (#1897)."""
        key = frozenset(owners)
        for fact in facts:
            self.withhold(fact)
            self._withheld_owners[fact.get_id()] = key

    def term_is_disclosed(self, term: object) -> bool:
        """Whether *term* is, or is built from, a disclosed call's result.

        The VALUE half of the #1363 rule (#1406, #1407).  A disclosed call's
        fresh result term is recorded in
        :py:meth:`_translate_call_with_info`; this asks whether the term in
        hand carries one.  ``@T.0`` after ``let @T = mk(x)`` resolves — via
        :class:`SlotEnv`, which stores the RHS's term rather than a fresh
        variable of its own — to that very term, and a destructure or
        sub-pattern projection is an accessor applied to it, so both answer
        yes without either being spelled as a call.

        OCCURRENCE, not identity, for the same reason
        :py:func:`~vera.verifier._is_locally_constructed` recurses through
        ``ite``: a value joined from two branches is disclosed on whichever
        branch discloses, and a value projected out of a disclosed one is the
        disclosed value's own component.  Over-approximating is the safe
        direction — it demotes out of Tier 1, to a runtime check where one
        exists (a postcondition's E534) and otherwise to an honest disclosure
        (an unguarded narrowing's E506), where under-approximating claims a
        proof the run does not have.

        Costs nothing on a clean run: ``_disclosed_terms`` is empty unless
        this function actually called something disclosed, and the walk is
        skipped outright when it is.
        """
        if term is None or not self._disclosed_terms:
            return False
        return self._term_contains(
            term, {d.get_id() for d in self._disclosed_terms})

    def _term_contains(self, term: object, wanted: set[int]) -> bool:
        """Whether any ast id in *wanted* occurs in *term*.

        ONE walk, shared by the withholding test and the citation lookup
        (#1406, #1399): "the value carrying this fact" and "the value this
        citation belongs to" have to mean the same thing, and two traversals
        written separately are two chances for them to drift.
        """
        return bool(self._ids_in([term], wanted, first=True))

    def disclosed_term_sites(self, term: object) -> list[Any]:
        """The citation sites of the disclosed values occurring in *term*.

        The companion to :py:meth:`term_is_disclosed`: that answers whether to
        withhold, this answers what to name when the withholding causes a
        demotion (#1399's imported-disclosure citation, reached through
        #1406's value taint).  Empty for a purely local disclosure, which
        needs no citation — its own E504/E506 is in the same output.
        """
        if term is None or not self._disclosed_term_sites:
            return []
        out: list[Any] = []
        for recorded in self._disclosed_terms:
            sites = self._disclosed_term_sites.get(recorded.get_id())
            if sites and self._term_contains(term, {recorded.get_id()}):
                out.extend(sites)
        return out

    def assume_of_value(
        self, value: z3.ExprRef, fact: z3.ExprRef, *,
        everywhere: bool = False,
    ) -> None:
        """Record *fact* as true of *value*, for the queries that read
        *value* (#1480 review).

        An array element's fact, that its index is in range, is stamped
        where the element is read (#2074).  The element is one term wherever
        the program reads it, so a query can read the term at a point the
        access has not reached: after a handled body a `throw` left before
        it, or at the access's own bounds.

        *everywhere* is a refined binder's: the verifier binds it to a fresh
        value, and codegen guards the bind (§2.6.5), so the binder's
        predicate holds of that value everywhere a query can name it, which
        is the binder's scope and nowhere else.
        """
        self._value_facts.append((
            value, fact, ENTRY if everywhere else self._current_stamp()))

    def _facts_of_values_read(
        self, goal: z3.ExprRef, assumptions: list[z3.ExprRef],
        offered: Offered,
    ) -> list[z3.ExprRef]:
        """The recorded facts of every placeholder a refutation reads.

        By occurrence in the goal, an assumption or a path condition: a
        placeholder is fresh, and is bound only in its binder's scope, after
        the guard, so a query that reads it is one its fact is true in.  A
        query that does not read it is never given the fact, so an empty
        refinement (an arm the guard makes unreachable) proves nothing
        outside that scope.  A value that can outlive its scope, a `match`
        arm's binder inside the `match`'s own value, carries a fact guarded
        by the condition its bind runs under (`assume_of_value`'s caller
        states it).
        """
        limit = self._query_limit()
        held = [(value, fact) for value, fact, stamp in self._value_facts
                if self._enabled(stamp, limit, offered)]
        if not held:
            return []
        wanted = {value.get_id() for value, _ in held}
        read = self._ids_in(
            [goal, *assumptions, *self._path_conditions], wanted)
        # Closed over the facts themselves: a placeholder's fact that reads
        # another placeholder (`let @Nat = if c then { @Nat.0 - 7 } else
        # { @Nat.0 }` over an earlier guarded `@Nat.0`) is read by the query
        # through it, so that one's fact holds there too (#1563).
        while True:
            more = self._ids_in(
                [fact for value, fact in held
                 if value.get_id() in read], wanted) - read
            if not more:
                break
            read |= more
        return [fact for value, fact in held if value.get_id() in read]

    def _ids_in(
        self, terms: list[Any], wanted: set[int], *, first: bool = False,
    ) -> set[int]:
        """The ids in *wanted* that occur in any of *terms* — the one walk
        :py:meth:`_term_contains` and :py:meth:`_facts_of_values_read` both
        read, stopping at the first hit when *first* is set."""
        found: set[int] = set()
        stack: list[Any] = list(terms)
        seen: set[int] = set()
        while stack:
            cur = stack.pop()
            try:
                cur_id = cur.get_id()
            except (AttributeError, z3.Z3Exception):
                continue
            if cur_id in wanted:
                found.add(cur_id)
                if first:
                    return found
            if cur_id in seen:
                continue
            seen.add(cur_id)
            try:
                stack.extend(cur.children())
            except (AttributeError, z3.Z3Exception):  # pragma: no cover
                continue
        return found

    def _check_refutation(
        self,
        goal: z3.ExprRef,
        assumptions: list[z3.ExprRef],
        *,
        in_range: bool,
        offered: Offered,
    ) -> SmtResult:
        """One refutation attempt, over the facts *offered* (#1363, #2074).

        A `sat` is a counterexample unless the refutation rests on a
        stand-in (#1696, R4): the goal, an assumption or a path condition
        mentions a term no refutation may rest on (`_mentions_stand_in`),
        the goal holds a placeholder one of the verifier's walks bound
        (`_placeholder_hook`), or the model's choice for such a term is
        what the refutation needs — no refuting model exists with the term
        at another value the premises allow (`_chosen_for_a_stand_in`),
        which is how a refutation reaches a stand-in the query never
        names: a fact assumed under a condition's stand-in, `c ⟹ P`, is
        escaped by choosing `c` false.  Such a term
        may take any value in a model, so the model names no value the
        program produces — `random_int(1, 9)` never returns 0, yet its
        stand-in "witnesses" a zero divisor — and a fact linking a goal
        variable to it lets the model assign both freely (CodeRabbit, PR
        #1200 round 5).  The goal is then asked once more, asserted: unsat
        means it is false for EVERY value the stand-in could take, which is
        a violation whatever the value (the re-ask #1460 made for a
        refinement and #1480 for a precondition, now for every kind);
        otherwise the obligation is ``opaque``, and every caller routes
        that to its undecided leg — Tier 3 behind the operation's own
        guard, or the E532 demotion at a call.  Per goal, not per function:
        a genuine violation elsewhere in a function that also holds a
        stand-in stays loud.
        """
        if self._mentions_float_stand_in(goal):
            # A goal over a `Float64` stand-in is undecided without the
            # query (#1696): the stand-in carries no fact a refutation may
            # rest on, so the only verdicts a query could give are a proof
            # true for every float value (none in the corpus) or `opaque`,
            # and Z3's floating-point search took 1 to 4 s to give the
            # second.  The `float_to_int_domain` precedent: a symbolic
            # floating-point argument is Tier 3 without asking.
            return SmtResult(status="opaque")
        store = self.refutations
        if store is None:
            return self._attempt_refutation(
                goal, assumptions, in_range=in_range, offered=offered)[0]
        # #2013: a question an earlier pass of the disclosure fixpoint
        # answered with a model is answered the same way, without asking,
        # where that model is still one (`RefutationStore`).
        scope, key = self._refutation_scope(), self._term_key(goal)
        if store.asked_before(scope, key):
            with self._premises(
                    goal, assumptions, offered, in_range=in_range):
                asked = self.solver.assertions()
            if not self._rests_on_a_stand_in(goal):
                found = store.find(
                    scope, key, self._premise_set(asked),
                    lambda c: (self._opaque_tainted
                               and self._is_stand_in_const(c)))
                if found is not None:
                    return found
        result, basis = self._attempt_refutation(
            goal, assumptions, in_range=in_range, offered=offered,
            keep_premises=True)
        if basis is not None:
            premises, model, shown_free = basis
            store.add(Refutation(
                scope=scope, goal=key, premises=self._premise_set(premises),
                reads=tuple(decl() for decl in model.decls()
                            if decl.arity() == 0),
                shown_free=shown_free,
                result=result, pass_no=store.pass_no))
        return result

    def _attempt_refutation(
        self,
        goal: z3.ExprRef,
        assumptions: list[z3.ExprRef],
        *,
        in_range: bool,
        offered: Offered,
        keep_premises: bool = False,
    ) -> tuple[SmtResult,
               tuple[z3.AstVector, AnyModel, frozenset[str]] | None]:
        """The refutation asked of the solver (`_check_refutation` gives the
        rest), and where *keep_premises* asks for it and the answer is a
        refutation its model alone decides, its basis (#2013): the
        assertions beside the negated goal, the model, and the names of the
        stand-ins `_chosen_for_a_stand_in` showed free.  None for every
        other answer: one an unsat answer took part in rests on its
        premises, and is asked again."""
        with self._premises(
                goal, assumptions, offered, in_range=in_range):
            premises = self.solver.assertions() if keep_premises else None
            self.solver.add(z3.Not(goal))
            result = self.solver.check()
            # Whether the query below holds what no proof is told: every
            # unstated branch entered, and every `Byte` in its range.
            entered = result == z3.sat and bool(self._unstated)
            if entered:
                # #2072: the model may say that a branch whose condition
                # nothing states was not entered, and so escape what the
                # branch teaches, where the run enters it: one arm of every
                # `match` runs, and which one is what nothing says.  So the
                # refutation is asked again with every such branch entered,
                # as one question: held one at a time, a second branch left
                # out stands for the first.  #2158: likewise the model may
                # give a `Byte` a number no `Byte` holds, so it is asked with
                # every one in its range.  What does not survive is
                # undecided, and the model read below is the one that did.
                # These are premises of no proof, here or where the
                # remainder search below leaves no model.
                self.solver.add(*self._unstated)
                result = self.solver.check()
                if result == z3.unsat:
                    return SmtResult(status="opaque"), None
            # Extract the model BEFORE popping: a Z3 model is only valid
            # while the assertions that produced it remain on the solver
            # stack.  Popping first leaves model() describing the base
            # context, so model_completion fills the now-unconstrained
            # slots with arbitrary defaults — yielding counterexamples that
            # don't witness the violation (e.g. `@Int.0 = 0` for the goal
            # `@Int.0 >= 0`).  Affects E502 / E503 / call-site precondition
            # diagnostics alike.
            ce: Counterexample | None = None
            model: AnyModel | None = None
            # #1978: a refutation whose model `vera_f64_rem` never agreed
            # with is undecided, Tier 3 behind the operation's guard.
            unrefined = False
            if result == z3.sat and self._float_rem_used:
                # #2013: the search runs in a context of its own, so how
                # many rounds it takes, and its verdict, are a function of
                # the query and not of what the process asked before it.
                result, model, ce = self._refined_in_fresh_context()
                unrefined = result == z3.unknown
            elif result == z3.sat:
                model = self.solver.model()
                ce = self._reproduced_counterexample()

        if result == z3.unsat:
            if entered:
                # The remainder search left no model with every unstated
                # branch entered and every `Byte` in its range, so the goal
                # is proved only if it leaves
                # none without that either.
                with self._premises(
                        goal, assumptions, offered, in_range=in_range):
                    self.solver.add(z3.Not(goal))
                    result = self._refined_in_fresh_context()[0]
                if result != z3.unsat:
                    return SmtResult(status="opaque"), None
            return SmtResult(status="verified"), None
        if result != z3.sat or model is None:
            # A goal whose refutation rests on a stand-in is undecided short
            # of a proof (R4), so a query that ran out of its budget reports
            # the stand-in's reason, not the clock's: a floating-point goal
            # over a stand-in can take seconds, and one of two identical
            # runs on a loaded machine timed out where the other did not.
            if unrefined or self._rests_on_a_stand_in(goal):
                return SmtResult(status="opaque"), None
            return SmtResult(status="unknown"), None
        if not self._rests_on_a_stand_in(goal):
            chosen, shown_free = self._chosen_for_a_stand_in(
                goal, assumptions, offered, model, in_range=in_range)
            if chosen != "chosen":
                violated = SmtResult(status="violated", counterexample=ce)
                if chosen == "free" and premises is not None:
                    # Every stand-in the model reads shown free by another
                    # model: models alone, true of fewer premises too.  The
                    # entry names only those shown free, so the lookup
                    # refuses any other the model reads, whatever this guard
                    # lets through.
                    return violated, (premises, model, shown_free)
                # A stand-in the solver showed pinned (an unsat answer,
                # which fewer premises may not repeat).
                return violated, None
        with self._premises(
                goal, assumptions, offered, in_range=in_range):
            self.solver.add(goal)
            never = self.solver.check() == z3.unsat
        if never:
            # The goal proved false for every value of the stand-in, under
            # these premises: a proof, not a model (#2013).
            return SmtResult(status="violated", counterexample=ce,
                             refuted="always"), None
        return SmtResult(status="opaque"), None

    def _refutation_scope(self) -> bytes:
        """Who asks a refutation (#2013): the inputs this context reads a
        counterexample at and the term its result is, so an answer stored
        by one context is given back only to a context that would show its
        model the same way (`_extract_counterexample`)."""
        parts = [f"{name}\x1e{self._term_key(var).hex()}\x1e{ty!r}"
                 for name, var, ty in self._inputs]
        declared = self._vars.get("@result")
        if declared is not None:
            term = (self._result_var if self._result_var is not None
                    else declared)
            parts.append(self._term_key(term).hex())
        return _digest("\x1f".join(parts))

    def _premise_set(self, assertions: z3.AstVector) -> frozenset[bytes]:
        """*assertions*, each by its key (`_term_key`, #2013)."""
        return frozenset(self._term_key(a) for a in assertions)

    def _term_key(self, term: z3.ExprRef) -> bytes:
        """*term*'s identity in a stored question (#2013): its s-expression
        and the signature of every declaration it applies, since Z3 prints an
        application without its declaration, so `(= @result X)` reads alike
        for two datatypes that both have a constructor `X`.  Read once per
        term of the context (`_premise_keys`, which holds the term so its id
        is not reused while the key stands)."""
        found = self._premise_keys.get(term.get_id())
        if found is None:
            found = (term, _digest(
                term.sexpr() + "\x1d" + self._signature_of(term)))
            self._premise_keys[term.get_id()] = found
        return found[1]

    def _signature_of(self, term: z3.ExprRef) -> str:
        """The declarations *term* applies, each with its domain and range
        sorts, and the sort of every bound variable and of the term itself,
        in one canonical text (`_term_key`)."""
        parts = {self._sort_text(term.sort())}
        seen: set[int] = set()
        stack: list[z3.ExprRef] = [term]
        while stack:
            cur = stack.pop()
            cur_id = cur.get_id()
            if cur_id in seen:
                continue
            seen.add(cur_id)
            if z3.is_quantifier(cur):
                q = cast(z3.QuantifierRef, cur)
                parts.update(self._sort_text(q.var_sort(i))
                             for i in range(q.num_vars()))
                stack.append(q.body())
                stack.extend(q.pattern(i) for i in range(q.num_patterns()))
            elif z3.is_app(cur):
                parts.add(self._decl_text(cur.decl()))
                stack.extend(cur.children())
            else:
                parts.add(self._sort_text(cur.sort()))
        return "\x1e".join(sorted(parts))

    def _decl_text(self, decl: z3.FuncDeclRef) -> str:
        """*decl*'s name, domain and range, each sort in full
        (`_sort_text`); read once per declaration of the context."""
        found = self._decl_texts.get(decl.get_id())
        if found is None:
            text = "{}({})->{}".format(
                decl.name(),
                ",".join(self._sort_text(decl.domain(i))
                         for i in range(decl.arity())),
                self._sort_text(decl.range()))
            found = (decl, text)
            self._decl_texts[decl.get_id()] = found
        return found[1]

    def _sort_text(self, sort: z3.SortRef) -> str:
        """*sort* by its printed name, and for a sort holding a datatype,
        every datatype it reaches with each constructor and its field
        sorts: two datatypes can share a name (two modules, two
        instantiations), and Z3 prints only the name."""
        found = self._sort_texts.get(sort.get_id())
        if found is not None:
            return found[1]
        defs: list[str] = []
        seen: set[int] = set()
        todo = [sort]
        while todo:
            cur = todo.pop()
            if cur.get_id() in seen:
                continue
            seen.add(cur.get_id())
            kind = cur.kind()
            if kind == z3.Z3_DATATYPE_SORT:
                dt = cast(z3.DatatypeSortRef, cur)
                ctors = []
                for i in range(dt.num_constructors()):
                    ctor = dt.constructor(i)
                    fields = [ctor.domain(j) for j in range(ctor.arity())]
                    todo.extend(fields)
                    ctors.append("{}({})".format(
                        ctor.name(), ",".join(f.sexpr() for f in fields)))
                defs.append(f"{cur.sexpr()}={'|'.join(ctors)}")
            elif kind == z3.Z3_ARRAY_SORT:
                arr = cast(z3.ArraySortRef, cur)
                todo.extend((arr.domain(), arr.range()))
            elif kind == z3.Z3_SEQ_SORT:
                todo.append(cast(z3.SeqSortRef, cur).basis())
        text = str(sort.sexpr()) + ("{" + ";".join(sorted(defs)) + "}"
                               if defs else "")
        self._sort_texts[sort.get_id()] = (sort, text)
        return text

    def _is_stand_in_const(self, const: z3.ExprRef) -> bool:
        """Whether the constant *const* is a stand-in no refutation may rest
        on (#1696, R4): a registered one, or an ``_opaque_``-named one.  A
        branch's unstated condition (`stated`) is not one: every refutation
        is asked with all of them true (`_attempt_refutation`)."""
        return (const.get_id() in self._tainted_ids
                or const.decl().name().startswith("_opaque_"))

    def _model_stand_ins(
        self, model: AnyModel,
    ) -> list[tuple[z3.ExprRef, z3.ExprRef]]:
        """The stand-ins *model* gives a value, with the value."""
        if not self._opaque_tainted:
            return []
        out: list[tuple[z3.ExprRef, z3.ExprRef]] = []
        for decl in model.decls():
            if decl.arity() != 0:
                continue
            const = decl()
            if self._is_stand_in_const(const):
                out.append((const, model.evaluate(
                    const, model_completion=True)))
        return out

    @contextlib.contextmanager
    def _premises(
        self, goal: z3.ExprRef, assumptions: list[z3.ExprRef],
        offered: Offered,
        *, in_range: bool,
    ) -> Iterator[list[z3.ExprRef]]:
        """A solver scope holding one refutation's premises: *assumptions*,
        the path conditions, the withheld facts *offered*, and the
        recorded facts of every placeholder the query reads, and the call
        bindings' range premise fixed by the query's kind, *in_range*
        (`check_valid`'s, #1928).  With them, what is known of each
        built-in's call that they or the *goal* read (`known_facts`), which
        is what the scope yields.

        Of the facts learned in the body, only those learned before the
        query's point (`_query_limit`) are read: their trackers enabled, and
        the held facts filtered by their stamps (#1925)."""
        self.solver.push()
        limit = self._query_limit()
        try:
            self.solver.add(self._range_premise if in_range
                            else z3.Not(self._range_premise))
            for t in self._enabled_trackers(offered):
                self.solver.add(t)
            read = [goal, *assumptions, *self._path_conditions]
            for a in assumptions:
                self.solver.add(a)
            for pc in self._path_conditions:
                self.solver.add(pc)
            for nf, nf_owners, stamp in self._narrowed_facts:
                if nf_owners & self._own_excluded:
                    continue  # #1897: the narrowing's own goal
                if not self._held_enabled(nf, stamp, limit, offered):
                    continue  # not held at the query's point
                self.solver.add(nf)
                read.append(nf)
            if offered >= Offered.DISCLOSED:
                for tf, stamp in self._tainted_facts:
                    owners = self._withheld_owners.get(tf.get_id())
                    if owners and owners & self._own_excluded:
                        continue  # #1897: the narrowing's own goal
                    if not self._held_enabled(tf, stamp, limit, offered):
                        continue  # not held at the query's point
                    self.solver.add(tf)
                    read.append(tf)
            for vf in self._facts_of_values_read(
                    goal, assumptions, offered):
                self.solver.add(vf)
                read.append(vf)
            known = self.known_facts(read)
            self.solver.add(*known)
            yield known
        finally:
            self.solver.pop()

    def _rests_on_a_stand_in(self, goal: z3.ExprRef) -> bool:
        """Whether a refutation of *goal* rests on a stand-in by where it
        stands (#1696, R4): the goal reads a term no refutation may rest on,
        the obligation sits under a branch premise that does (the branch
        runs only where the stand-in says; `branch`), or the goal
        holds a placeholder one of the verifier's walks bound
        (`_placeholder_hook`).  A fact that reads a stand-in — an
        assumption, a top-level `assert`'s predicate the verifier pushes
        beside the premises — is not such a place: the run checks it, and
        whether the refutation needs the stand-in's value is what
        `_chosen_for_a_stand_in` asks of the model."""
        return self._reads_a_stand_in(goal) or (
            self._opaque_tainted
            and any(self._mentions_stand_in(pc) for pc in self._path_conditions
                    if pc.get_id() in self._branch_premise_ids))

    def _reads_a_stand_in(self, term: z3.ExprRef) -> bool:
        """Whether *term* itself reads a term no refutation may rest on
        (`_mentions_stand_in`), or a placeholder a walk bound
        (`_placeholder_hook`)."""
        if self._opaque_tainted and self._mentions_stand_in(term):
            return True
        hook = self._placeholder_hook
        return hook is not None and bool(hook(term))

    def _chosen_for_a_stand_in(
        self, goal: z3.ExprRef, assumptions: list[z3.ExprRef],
        offered: Offered, model: AnyModel, *, in_range: bool,
    ) -> tuple[Literal["free", "pinned", "chosen"], frozenset[str]]:
        """Whether the refutation *model* witnesses rests on a value the
        solver CHOSE for a term no refutation may rest on (#1696, R4): a
        fact assumed under a condition's stand-in, `c ⟹ P`, is escaped by
        choosing `c` false, and the goal never names `c`.

        For each such term the model interprets: a term the solver's base
        context pins to the model's value (a stand-in whose type fixes
        it), or that a premise pins (an `assume` over it, which the run
        warrants, or an `assert`, which the run checks), was no choice and
        takes no part; of the others, one that every refuting model needs
        at the chosen value — the refutation asked again with the term
        held to any other value the premises allow is unsat — is what the
        refutation rests on.

        ``"chosen"`` where it rests on one.  Otherwise how that was shown
        (#2013): ``"free"`` where only models took part, each stand-in left
        free by a refuting model with it at another value, so the
        refutation holds under fewer premises too and is stored
        (`RefutationStore`); ``"pinned"`` where some stand-in was set aside
        by an unsat or `unknown` answer, the base's or the premises', which
        a later pass holding fewer premises may not give again.  With it,
        the names of the stand-ins a refuting model showed free at another
        value: every one the model reads where the answer is ``"free"``,
        and fewer otherwise (`Refutation.shown_free`).
        """
        chosen = self._model_stand_ins(model)
        if not chosen:
            return "free", frozenset()
        shown: Literal["free", "pinned"] = "free"
        free: list[tuple[z3.ExprRef, z3.ExprRef]] = []
        # The stand-ins a refuting model showed free at another value.
        refuted_free: set[str] = set()
        # #1925: the base context at the query's point, its trackers enabled.
        enabled = self._enabled_trackers(offered)
        for const, value in chosen:
            self.solver.push()
            try:
                for t in enabled:
                    self.solver.add(t)
                self.solver.add(const != value)
                if self.solver.check() != z3.unsat:
                    free.append((const, value))
                else:
                    shown = "pinned"
            finally:
                self.solver.pop()
        if not free:
            return shown, frozenset()
        with self._premises(
                goal, assumptions, offered, in_range=in_range):
            # Another refutation is one of a run too (#2072).
            self.solver.add(*self._unstated)
            for const, value in free:
                self.solver.push()
                try:
                    self.solver.add(const != value)
                    if self.solver.check() == z3.unsat:
                        shown = "pinned"
                        continue
                    self.solver.add(z3.Not(goal))
                    answer = self.solver.check()
                    if answer == z3.unsat:
                        return "chosen", frozenset()
                    if answer == z3.sat:
                        refuted_free.add(const.decl().name())
                    else:
                        shown = "pinned"
                finally:
                    self.solver.pop()
        return shown, frozenset(refuted_free)

    def _refined_in_fresh_context(
        self,
    ) -> tuple[z3.CheckSatResult, CarriedModel | None, Counterexample | None]:
        """The `Float64` remainder search (`refined_check`) over the
        refutation on the solver now, run in a fresh context (#2013).

        The shared context's model depends on every term the process made
        and freed before (`solver_in_fresh_context`), and the search's
        rounds, each longer than the last, depend on the model: the same
        query took four rounds in one process and ran out of its budget in
        another.  In a fresh context they are a function of the query.  The
        verdict, the model the stand-in test reads (through the crossing,
        `CarriedModel`) and the counterexample shown all come from this one
        search.  A query that cannot be carried there is `unknown`, so its
        obligation is Tier 3: a search in the shared context would answer
        for the process's history (#2098)."""
        try:
            fresh = solver_in_fresh_context(self.solver, self._timeout_ms)
            found, fresh_model = refined_check(fresh, fresh.check())
            if found != z3.sat or fresh_model is None:
                return found, None, None
            model = fresh.model_here(fresh_model)
            # Every value read of the model later is read here first: one
            # that cannot come back makes the answer `unknown` too.
            self._model_stand_ins(model)
            return found, model, self._extract_counterexample(model)
        except z3.Z3Exception:
            return z3.unknown, None, None

    def _reproduced_counterexample(self) -> Counterexample:
        """The counterexample of the refutation on the solver now, read
        from a model found in a fresh context (#1785), so a function of the
        query and not of the process's history.  The shared context's
        model decided the verdict and is never shown: where the fresh check
        is not `sat` or the query cannot be carried, the values are
        withheld (:data:`WITHHELD_COUNTEREXAMPLE`)."""
        try:
            fresh = solver_in_fresh_context(self.solver, self._timeout_ms)
            # #1978: the fresh model is checked against `vera_f64_rem`'s
            # definition as the shared one was.
            found, fresh_model = refined_check(fresh, fresh.check())
            if found == z3.sat and fresh_model is not None:
                return self._extract_counterexample(
                    fresh.model_here(fresh_model))
        except z3.Z3Exception:
            pass
        return Counterexample(values={}, shown=(), withheld=True)

    def _extract_counterexample(
        self, model: AnyModel
    ) -> Counterexample:
        """The refutation *model* read at this context's inputs (#1871).

        The inputs are the ones :meth:`declare_input` recorded, never every
        constant in ``_vars``: a call's stand-in, an array literal's constant
        and a shadow are the context's own, and no slot holds them.

        ``@result`` is the model's value of the term `@T.result` stands for
        when one is set (#1707): an `ensures` is asked with the body's term
        in its place (`set_result_var`), so the declared ``@result``
        constant is in no query, and its model value, 0 whatever the body
        returned, named no value the body produces at the printed input.
        """
        values: dict[str, z3.ExprRef] = {}
        shown: list[tuple[str, str]] = []
        for name, var, ty in self._inputs:
            value = model.evaluate(var, model_completion=True)
            values[name] = value
            if erases_to_unit(ty):
                continue
            shown.append((name, self._input_text(model, value, ty)))
        result: str | None = None
        declared = self._vars.get("@result")
        if declared is not None:
            term = self._result_var if self._result_var is not None else declared
            value = model.evaluate(term, model_completion=True)
            result = (literals.z3_text(value, self._array_reader(model))
                      or NO_LITERAL)
        return Counterexample(
            values=values, shown=tuple(sorted(shown)), result=result)

    def _input_text(
        self, model: AnyModel, value: z3.ExprRef, ty: Type,
    ) -> str:
        """*value*, an input of type *ty*, as its literal, or the no-literal
        note: a type whose values the solver models by a sort of their own
        (a primitive, a data type, an `Array`) is written from the model;
        any other (a `Map`, a `Set`, a function, a type variable) was
        declared as a placeholder integer or an opaque carrier, and the
        model's value of that says nothing about the input's.

        A data type or an `Array` whose sort the context could not build
        (`Option<Array<Int>>`, `Array<Array<Int>>`) was declared as a
        placeholder integer too, so the sort decides, not the type's name:
        only a data type's sort and an `Array` sort this context minted are
        read."""
        base = base_type(ty)
        sort = value.sort()
        if isinstance(base, PrimitiveType) and base.name in (
                "Int", "Nat", "Byte", "Bool", "String", "Float64"):
            text = literals.z3_text(value)
        elif isinstance(base, AdtType) and (
                isinstance(sort, z3.DatatypeSortRef)
                or self.sort_kind(sort) is SortKind.ARRAY):
            text = literals.z3_text(value, self._array_reader(model))
        else:
            text = None
        return text if text is not None else NO_LITERAL

    def _array_reader(self, model: AnyModel) -> literals.ArrayReader:
        """How :func:`vera.literals.z3_text` reads an `Array` value in
        *model*: its length and first elements, through the observer
        functions this context minted for its sort.  A function the context
        never minted constrains nothing, so the model is free there: a
        length no query read is 0, an element no query read is the element
        sort's default.  Where the elements were read but the length never
        was, no length is fixed, and the value is not written."""

        def read(value: z3.ExprRef) -> tuple[int, list[z3.ExprRef]] | None:
            sort = value.sort()
            element_sort = self._get_element_sort_for_array(sort)
            if element_sort is None:
                return None
            length_fn = self._length_fns.get(sort)
            index_fn = self._index_fns.get(sort)
            if length_fn is None:
                if index_fn is not None:
                    return None
                return (0, [])
            length = model.evaluate(length_fn(value), model_completion=True)
            if not z3.is_int_value(length):
                return None
            count = length.as_long()
            if index_fn is None:
                index_fn = z3.Function(
                    f"index_{sort}",  # pragma: no mutate — equivalent as any other name: minted where no query read an element, so the model is free on it and reads each element as the sort's default, whatever the function is called
                    sort, z3.IntSort(), element_sort)
            shown = [model.evaluate(index_fn(value, z3.IntVal(i)),
                                    model_completion=True)
                     for i in range(min(count, literals.ARRAY_CAP))]
            return (count, shown)

        return read

    def reset(self) -> None:
        """Reset per-function state for warm-session reuse (#222 Phase A).

        Called by the warm verification path between functions so one
        ``z3.Solver`` serves a whole program.  Everything tied to the
        previous function's solver assertions must go; only the ADT
        registry (pure Python metadata, identical across functions of
        one program) persists.

        ``_tainted_facts`` goes with them (#1363, PR review): they are facts
        about ONE function's callees, and a warm session reuses this context
        across a whole program.  Left standing, a prior function's withheld
        fact is still in the second attempt for an unrelated goal, which is
        reported ``disclosed`` — a demotion inherited from a function it has
        nothing to do with.

        ``_disclosed_terms`` goes with them, and the reason is stated
        honestly (#1406).  No whole program is known to distinguish keeping
        it: ``_fresh_name`` carries the CALLEE's name (``_call_mk_3``), and
        ``_fresh_counter`` resets here, so a surviving entry can only collide
        with a call to the same-named callee — which has the same disclosure
        status, so the answer would be right by accident.  It is cleared
        because the list is per-function state on a context reused across a
        whole program: left standing it grows without bound over a session,
        and it makes the correctness of every future answer depend on a
        naming detail two files away rather than on this line.
        ``test_1406_reset_forgets_the_previous_functions_disclosed_terms``
        pins the invariant directly, since no program exhibits it.

        ``_length_fns`` / ``_index_fns`` MUST be cleared even though
        their ``FuncDeclRef`` objects stay valid across
        ``solver.reset()``: their side-effect axioms do not.
        ``get_rank_fn`` asserts its ``ForAll rank(x) >= 0`` axiom only
        at dict-miss, so a surviving cache entry would silently skip
        re-asserting the axiom into the reset solver and ADT-measure
        ``decreases`` checks would diverge from a fresh context (caught
        by the cold-vs-warm differential tests in test_obligations.py).
        """
        self.solver.reset()
        # solver.reset() drops assertions but keeps parameters; re-apply
        # the timeout anyway so reuse never depends on that detail
        # (test_repro_a_reset_context_reapplies_its_timeout_and_forgets_the_result).
        self.solver.set("timeout", self._timeout_ms)
        self._vars.clear()
        self._inputs.clear()
        self.set_result_var(None)
        self._known_lasts.clear()
        self._call_violations.clear()
        self._call_demotions.clear()
        self._call_discharges.clear()
        self._fresh_counter = 0
        self._opaque_tainted = False
        self._float_rem_used = False
        self._stand_ins.clear()  # #1696: per function, as the solver is
        self._names.clear()
        self._known_texts.clear()  # #509: with the facts just reset
        self._known_values.clear()
        self._known_in_base.clear()
        self._known_only.clear()
        self._pure_calls.clear()  # #2107: with the links just reset
        self._entered.clear()
        self._facts_of_type.clear()
        self._unmeetable.clear()
        self._required.clear()
        self._holds_an_assume = False
        self._key_terms.clear()  # with the terms their keys name
        self._tainted_ids.clear()
        self._branch_premise_ids.clear()
        self._no_run_past.clear()
        self._not_stated.clear()
        self._unstated.clear()
        self._byte_ids.clear()
        self._id_holders.clear()
        self._path_conditions.clear()
        self._call_bindings.clear()  # #1706: empty between calls already
        self._tainted_facts.clear()   # #1363: per-function, must not survive
        self._narrowed_terms.clear()  # #1897: per function, as the taint is
        self._narrowed_ids.clear()
        self._narrowed_below.clear()
        self._unestablished_ids.clear()
        self._narrowed_parents.clear()
        self._narrowed_facts.clear()
        self._withheld_owners.clear()
        self._own_excluded = frozenset()
        self._value_facts.clear()  # #1480 review: per-function placeholders
        # #1925: the points, the trackers and the held stamps are one body's.
        self._point_order = None
        self._node_stack.clear()
        self._trackers.clear()
        self._latest_held.clear()
        self._row_limit = None
        self._stamp_override = None
        self._expanding = 0
        self._at_run = False
        self._guarded_values.clear()  # and the guarded binders' projections
        self._disclosed_terms.clear()  # #1406: ditto — see the docstring
        self._disclosed_term_sites.clear()  # and the citations riding on them
        self._premise_keys.clear()  # #2013: one body's terms
        self._decl_texts.clear()  # and the texts they read: a datatype
        self._sort_texts.clear()  # declared again keeps its id
        self.entry_scope = None  # #1858: the previous function's entry
        self.standing_premises = ()  # #1928: and its parameters' premises
        self._standing_keys = ((), frozenset())  # with their numbers, which
        self._alpha_keys.clear()  # hold the terms they number
        self._alpha_forms.clear()
        self.range_types.clear()  # #1731: and what their facts relate
        self.range_values.clear()
        self.range_earned.clear()
        self.literal_elements.clear()
        self.standing_parameters = ()  # and the parameters themselves
        self._length_fns = {
            z3.IntSort(): z3.Function("length", z3.IntSort(), z3.IntSort()),
        }
        self._index_fns.clear()
        self._rank_fns.clear()
        # #1430: cleared, so the first `_get_length_fn` after a reset
        # re-asserts the non-negativity axiom the base context just lost.
        self._length_axioms_asserted.clear()
        # ... and the tags go with the assertions they describe.
        self._quantified_axioms.clear()
        # #1430: the carrier projections range over the Array sorts cleared
        # below, so they go with them, and so does the record of what each
        # sort was minted as — `_z3_sorts` is cleared too.
        self._projection_fns.clear()
        self._minted.clear()
        # Keep _adt_registry and _ctor_to_adt (they persist across functions)
        # but clear cached Z3 sorts (tied to solver state)
        self._z3_sorts.clear()


# =====================================================================
# The translation table
# =====================================================================

_SmtArm = Callable[[SmtContext, Any, SlotEnv], "z3.ExprRef | None"]


def _translate_string_lit(
    ctx: SmtContext, expr: ast.StringLit, env: SlotEnv,
) -> z3.ExprRef | None:
    # The literal's term, every character read as itself, built by the one
    # builder of a solver string (`vera.literals.string_term`, #1871): a
    # backslash in the program's text is no escape to the solver, so
    # `"\\u{41}"` is six characters, not "A".  #802: a literal holding
    # a code point the sort cannot hold (above U+2FFFF, or a lone
    # surrogate, which also has no UTF-8 encoding; see string_length in
    # `_translate_call`) has no term, and defers to Tier 3 (None) rather
    # than be reasoned over as the escape text the binding would store.
    # (string_length of a literal is a number the evaluator gives, so the
    # alphabet limit does not reach it, but it guards the surrogate.)
    term = literals.string_term(expr.value)
    if term is not None:
        ctx.note_text(term, expr.value)
    return term


def _translate_effect_op(
    ctx: SmtContext, expr: ast.QualifiedCall, env: SlotEnv,
) -> None:
    # #776: an effect op (e.g. IO.print(...)) is itself untranslatable
    # (effects in contracts violate purity — Z3-translating it would be
    # unsound), but its ARGUMENTS may contain a call whose precondition
    # must still be statically checked (E501).  Mirror the #730 ExprStmt
    # handling: walk each arg for the precondition side effect, dropping
    # the value, then return None so the effect op itself never becomes a
    # Z3 term.  The #727 span-keyed dedup keeps re-translation
    # duplicate-free.
    #
    # Translating a `FnCall` argument does more than record its E501: it
    # also ASSUMES the callee's `ensures` (`_translate_call_with_info`).
    # That assumption is scoped to the branch it was learned in by
    # `_guard_fact`; without that guard it escapes the enclosing `if` and
    # becomes an unconditional — and circular — fact about the CALLER's
    # slots, letting a caller's false `ensures` prove at Tier 1.  See
    # `_guard_fact` for the mechanism and the repro.
    for arg in expr.args:
        ctx.translate_expr(arg, env)
    return None


def _untranslated(ctx: SmtContext, expr: ast.Expr, env: SlotEnv) -> None:
    """No term: the table says why for each class that answers this."""
    return None


def _resumes_in_tail_position(clause: ast.HandlerClause) -> bool:
    """Whether *clause*'s body is `{ resume(x) }` and nothing else: the
    continuation resumed once, as the whole clause (#1696)."""
    body = clause.body
    return (isinstance(body, ast.Block) and not body.statements
            and isinstance(body.expr, ast.FnCall)
            and body.expr.name == "resume" and len(body.expr.args) == 1)


def _always_evaluated(node: ast.Node) -> tuple[ast.Node, ...]:
    """The parts of *node* that every run past it has evaluated to their end:
    all but a branch of an `if`, an arm of a `match`, the right operand of
    `&&`, `||` or `==>`, a closure's body, a handler's clause, and a handled
    body that a `throw` leaves for its clause (`_may_stop_early`)."""
    if isinstance(node, ast.IfExpr):
        return (node.condition,)
    if isinstance(node, ast.MatchExpr):
        return (node.scrutinee,)
    if isinstance(node, ast.BinaryExpr) and node.op in BOOL_OPS:
        return (node.left,)
    early = {id(child) for child in _may_stop_early(node)}
    return tuple(child for child in fold.children(node)
                 if id(child) not in early)


def _identity(node: ast.Node) -> Any:
    """What tells *node* from every other node of its program: its number
    (#1679), else its class and span, else the object itself."""
    if node.node_id is not None:
        return node.node_id
    if node.span is not None:
        return (type(node).__name__, node.span.line, node.span.column)
    return id(node)


#: The Z3 term an expression translates to, by class.
_SMT_ARMS: Mapping[type[ast.Expr], _SmtArm] = fold.dispatch(
    "translate_expr", {
        ast.IntLit: lambda ctx, e, env: z3.IntVal(e.value),
        ast.BoolLit: lambda ctx, e, env: z3.BoolVal(e.value),
        ast.StringLit: _translate_string_lit,
        # #797: Float64 maps to Z3's IEEE-754 binary64 FloatingPoint sort, so
        # a literal is an FPVal at that sort (the source decimal is rounded to
        # the nearest double on construction, exactly as the runtime does).
        ast.FloatLit: lambda ctx, e, env: z3.FPVal(e.value, _FLOAT64_SORT),
        # #667: `arr[i]` translates to `index_<sort>(arr, i)`
        # where `index_<sort>` is an uninterpreted function
        # specific to the array's sort.  Sound — the verifier
        # can reason that two references to `arr[i]` with the
        # same `i` produce the same value (function congruence)
        # — but doesn't know element structure beyond what
        # explicit predicates assert.
        ast.IndexExpr: lambda ctx, e, env: ctx._translate_index_expr(e, env),
        # #667: `[a, b, c]` translates to a fresh constant of
        # the appropriate Array sort, with `length(lit) == N`
        # and `index(lit, i) == translate(elem_i)` asserted to
        # the solver for each known position.  Element types
        # that can't be sorted (e.g. function-typed elements)
        # fail the translation cleanly via None.
        ast.ArrayLit: lambda ctx, e, env: ctx._translate_array_lit(e, env),
        ast.SlotRef: lambda ctx, e, env: ctx._translate_slot_ref(e, env),
        ast.ResultRef: lambda ctx, e, env: ctx._result_var,
        ast.BinaryExpr: lambda ctx, e, env: ctx._translate_binary(e, env),
        ast.UnaryExpr: lambda ctx, e, env: ctx._translate_unary(e, env),
        ast.IfExpr: lambda ctx, e, env: ctx._translate_if(e, env),
        # A user function's uninterpreted application, or a built-in's
        # axiomatised translation.
        ast.FnCall: lambda ctx, e, env: ctx._translate_call(e, env),
        # A cross-module function, looked up by its module path.
        # The block's trailing expression.
        ast.Block: lambda ctx, e, env: ctx._translate_block(e, env),
        ast.MatchExpr: lambda ctx, e, env: ctx._translate_match(e, env),
        ast.NullaryConstructor: lambda ctx, e, env: ctx._translate_nullary_ctor(e),
        ast.ConstructorCall: lambda ctx, e, env: ctx._translate_ctor_call(e, env),
        ast.QualifiedCall: _translate_effect_op,
        # A `handle` whose clauses each resume once has its body's value
        # (#1696); any other is a stand-in of its type.
        ast.HandleExpr: lambda ctx, e, env: ctx._translate_handle(e, env),
        # Outside the contract grammar, so no term of their own: a stand-in
        # of the checked type where one has a sort (#1696), else a Tier 3
        # fallback.  Lambdas are not contract expressions; quantifier
        # translation is deferred (#427); `old` and `new` are contract
        # operators; `assert` and `assume` are statement-like, not
        # predicates; a predicate is a `Bool`, never a `Unit`.
        **fold.each((ast.AnonFn, ast.ForallExpr, ast.ExistsExpr,
                     ast.OldExpr, ast.NewExpr, ast.AssertExpr, ast.AssumeExpr,
                     ast.UnitLit), _untranslated),
        # Cannot occur: an interpolation is not in a contract predicate, and
        # the check rejects a hole.  Nor a qualified call: the program the
        # verifier reads is linked (#1694), where one is a plain call of its
        # target's link name.
        **fold.each((ast.InterpolatedString, ast.HoleExpr, ast.ModuleCall),
                    _untranslated),
    })
