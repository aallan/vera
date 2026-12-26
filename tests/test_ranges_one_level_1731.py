"""The ranges a data type states are stated one level at a time (#1731).

THE CLASS.  What a type states of a value is a fact at every position inside
it.  The verifier listed those positions three levels deep, for every
parameter and for every argument of every call, so the number of facts was
the product of the constructors, the fields and the mutual types at each
level, and a call compared each with each: `vera verify` did not finish on
three mutually recursive types of two fields.  Below the third level nothing
was stated, so a true `ensures` was refuted there.

THE RULE (spec §6.4.2).  A component that is itself a data value is stated to
meet its own type as one opaque fact, `ranges:K(t)`, which holds exactly where
one level of `K` at `t` does.  The definition is never an axiom: each half is
stated where it can be used (`ContractVerifier._read_ranges`, `_earn_ranges`,
`_note_ranges`).

THE INSTRUMENTS.

* Growth (`test_the_work_is_linear`): the invariant walk's positions, the
  guard questions, the terms numbered to answer them and the solver's
  assertions, against the constructors, the fields, the mutual types, the
  nesting and the calls.  Counts, never seconds.
* Arguments (`test_an_argument_meets_the_guard`): a component x the value it
  stands in x how the program makes it.  A valid argument meets the guard, so
  the callee's `ensures` is read; its twin, with an unchecked `Int` at the
  `Nat` leaf, is never proved from the callee's `ensures`, and its run stops.
* Depth (`test_a_component_reads_its_level_at_every_depth`): a leaf one to
  five levels down x how the program reaches it.

Beside every row they prove, an unrelated false `ensures` of the same
function is not proved, so no context is contradictory.
"""

from __future__ import annotations

import gc
import itertools
import random
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass

import pytest
import z3

from tests import pipeline
from vera.smt import SmtContext
from vera.types import INT, NAT, AdtType
from vera.verifier import ContractVerifier, ParameterPremise

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/verifier.py"])

FILE = "cell.vera"
INT_MAX = 2**63 - 1
INT_MIN = -(2**63)


def _fn(head: str, sig: str, body: str, *, ens: Sequence[str] = ("true",),
        req: str = "true", effects: str = "pure") -> str:
    clauses = "".join(f"  ensures({e})\n" for e in ens)
    return (f"{head} fn {sig}\n  requires({req})\n{clauses}"
            f"  effects({effects})\n{{\n  {body}\n}}\n\n")


def _statuses(source: str, fn: str, kind: str) -> list[tuple[str, str]]:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, ([d.format() for d in verified.checked.errors],
                          source)
    return [(o.expr_text, o.status) for o in verified.obligations
            if o.fn_name == fn and o.kind == kind]


# =====================================================================
# Growth: the work a program costs, by count
# =====================================================================


class _TooMuch(AssertionError):
    """The walk passed its budget: raised where it does, so a tree whose
    work multiplies fails by a count and never hangs."""


@dataclass
class Work:
    #: Positions the invariant walk visited.
    walked: int = 0
    #: Guard facts asked of the caller's premises.
    asked: int = 0
    #: Terms numbered to answer them.
    numbered: int = 0
    #: Facts assumed.
    assumed: int = 0

    def each(self) -> dict[str, int]:
        return dict(vars(self))


def _work(source: str, monkeypatch: pytest.MonkeyPatch, *,
          budget: int = 1_000) -> Work:
    """What verifying *source* does.  A walk past *budget* positions raises
    :class:`_TooMuch`."""
    work = Work()
    walk = ContractVerifier._invariant_at
    held = ContractVerifier._premise_held
    assume = SmtContext.assume
    # Absent at the base, whose comparisons the walk's budget stands for.
    number = getattr(SmtContext, "alpha_key", None)

    def walking(self: ContractVerifier, *a: object, **k: object) -> object:
        work.walked += 1
        if work.walked > budget:
            raise _TooMuch(f"the walk passed {budget} positions")
        return walk(self, *a, **k)  # type: ignore[arg-type]

    def asking(*a: object, **k: object) -> bool:
        work.asked += 1
        return held(*a, **k)  # type: ignore[arg-type]

    def assuming(self: SmtContext, *a: object, **k: object) -> object:
        work.assumed += 1
        return assume(self, *a, **k)  # type: ignore[arg-type, func-returns-value]

    def numbering(self: SmtContext, term: z3.ExprRef) -> int:
        before = len(self._alpha_keys)
        key = number(self, term)
        work.numbered += len(self._alpha_keys) - before
        return key

    with monkeypatch.context() as patch:
        patch.setattr(ContractVerifier, "_invariant_at", walking)
        patch.setattr(ContractVerifier, "_premise_held", staticmethod(asking))
        patch.setattr(SmtContext, "assume", assuming)
        if number is not None:
            patch.setattr(SmtContext, "alpha_key", numbering)
        verified = pipeline.verify(source, file=FILE)
    assert verified.ran and not verified.errors, verified.diagnostics
    return work


def _calls(ty: str, times: int = 1) -> str:
    """`f` hands its parameter to `g`, *times* over in sequence (an `&&` of
    calls is translated again under each operand's path, whatever they
    state)."""
    body = "let @Bool = g(@T.0);\n  " * times + "@Bool.0"
    return (_fn("private", "g(@T -> @Bool)", "true")
            + _fn("public", "f(@T -> @Bool)", body)).replace("@T", f"@{ty}")


def _constructors(n: int) -> str:
    alts = ",\n  ".join(["Leaf(Nat)", *(f"C{i}(T)" for i in range(n))])
    return f"private data T {{\n  {alts}\n}}\n\n" + _calls("T")


def _fields(n: int) -> str:
    return (f"private data T {{\n  Leaf(Nat),\n  Node({', '.join(['T'] * n)})"
            "\n}\n\n" + _calls("T"))


def _mutual(n: int) -> str:
    """*n* types in a ring, each with two fields of the next."""
    return "".join(
        f"private data M{i} {{\n  E{i}(Nat),\n"
        f"  N{i}(M{(i + 1) % n}, M{(i + 1) % n})\n}}\n\n"
        for i in range(n)) + _calls("M0")


def _nesting(n: int) -> str:
    """*n* types, each holding two of the next."""
    decls = "".join(
        f"private data D{i} {{\n  E{i}(Nat),\n  N{i}(D{i + 1}, D{i + 1})"
        "\n}\n\n" for i in range(n))
    return (decls + f"private data D{n} {{\n  D{n}(Nat)\n}}\n\n"
            + _calls("D0"))


def _repeated_calls(n: int) -> str:
    return ("private data T {\n  Leaf(Nat),\n  Node(T, T)\n}\n\n"
            + _calls("T", n))


GROWTH: dict[str, Callable[[int], str]] = {
    "constructors": _constructors, "fields": _fields, "mutual": _mutual,
    "nesting": _nesting, "calls": _repeated_calls,
}


@pytest.mark.parametrize("axis", sorted(GROWTH))
def test_the_work_is_linear(
        axis: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """Going from 4 to 8 adds at most twice what going from 2 to 4 does,
    with a tenth and four over for a count that starts late.  A square adds
    four times as much and a product more."""
    at = {n: _work(GROWTH[axis](n), monkeypatch).each() for n in (2, 4, 8)}
    for name in at[2]:
        first = at[4][name] - at[2][name]
        second = at[8][name] - at[4][name]
        assert second <= 2 * first * 1.1 + 4, (axis, name, at)


def test_the_growth_bound_refuses_a_square() -> None:
    """The bound above tells a square from a line."""
    def linear(f: Callable[[int], int]) -> bool:
        return f(8) - f(4) <= 2 * (f(4) - f(2)) * 1.1 + 4
    assert linear(lambda n: 7 * n + 3)
    assert not linear(lambda n: n * n)


def test_repro_three_mutual_types_of_two_fields(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The reported shape at its smallest: `vera verify` did not finish on
    it.  At the base the walk passes the budget; one level is a few facts."""
    work = _work(_mutual(3), monkeypatch, budget=500)
    assert work.walked <= 500, work


def test_repro_eight_recursive_constructors(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Eight constructors of one recursive field: 658 facts for the one
    parameter at the base, each compared with each at the call."""
    work = _work(_constructors(8), monkeypatch, budget=500)
    assert work.walked <= 500, work


#: Four types that name each other in fields of up to three, and a call whose
#: arguments are built where they are passed.
_WIDE_MUTUAL = """\
private data A { ANil, A1(Nat, B, C), A2(Int, C, D), A3(B, D) }

private data B { BNil, B1(Nat, C, D), B2(Int, D, A), B3(C, A) }

private data C { CNil, C1(Nat, D, A), C2(Int, A, B), C3(D, B) }

private data D { DNil, D1(Nat, A, B), D2(Int, B, C), D3(A, C) }

""" + _fn("private", "pick(@A, @B -> @Int)",
          "match @A.0 { ANil -> 0, A1(@Nat, @B, @C) -> @Nat.0, "
          "A2(@Int, @C, @D) -> 1, A3(@B, @D) -> 2 }",
          ens=("@Int.result >= 0",)) + _fn(
    "public", "twice(@A, @B -> @Int)",
    "pick(A3(B3(CNil, @A.0), D3(@A.0, CNil)), B3(C3(DNil, @B.0), @A.0))",
    ens=("@Int.result >= 0",))


def test_repro_four_mutual_types_built_inside_a_call(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Each argument is a construction of constructions, so the call earns
    the ranges of every component it writes, and still states one level of
    each."""
    work = _work(_WIDE_MUTUAL, monkeypatch, budget=500)
    assert work.walked <= 500, work
    assert _statuses(_WIDE_MUTUAL, "twice", "ensures") == [
        ("@Int.result >= 0", "verified")]


def test_repro_a_refuted_goal_two_elements_down_a_list_is_answered() -> None:
    """The satisfiable case: the verifier has to find the list that breaks
    the `ensures`.  A Z3 recursive function stating every level took 93 s
    over it, past the query's own budget, which would leave the row
    `timeout`."""
    source = ("private data List<T> { Cons(T, List<T>), Nil }\n\n" + _fn(
        "public", "f(@List<Nat> -> @Int)",
        "match @List<Nat>.0 { Nil -> 1, Cons(@Nat, @List<Nat>) -> "
        "match @List<Nat>.0 { Nil -> 1, Cons(@Nat, @List<Nat>) -> "
        "nat_to_int(@Nat.0) } }", ens=("@Int.result > 0",)))
    assert _statuses(source, "f", "ensures") == [
        ("@Int.result > 0", "violated")]


# =====================================================================
# Arguments: a component, the value it stands in, how it is made
# =====================================================================

_DECLS = """\
private data Box<T> { MkBox(T) }

private data List<T> { Cons(T, List<T>), Nil }

private data Chain { Link(Nat, Chain), End }

private data Od { Od1(Ev), OdN(Nat) }

private data Ev { Ev1(Od), EvN(Nat) }

"""

Leaf = Callable[[str], str]


@dataclass(frozen=True)
class Part:
    """A component's type, a value of it with an expression at its `Nat`
    leaf, and what reads that leaf (as an `Int`) out of an expression."""
    ty: str
    build: Leaf
    read: Leaf
    #: The type with `Int` where it has `Nat`, or None where it has none.
    wide: str | None = None


PARTS = {
    "option": Part(
        "Option<Nat>", lambda v: f"Some({v})",
        lambda e: f"match {e} {{ Some(@Nat) -> nat_to_int(@Nat.0), "
                  "None -> 0 }", "Option<Int>"),
    "box2": Part(
        "Box<Box<Nat>>", lambda v: f"MkBox(MkBox({v}))",
        lambda e: f"match {e} {{ MkBox(@Box<Nat>) -> match @Box<Nat>.0 "
                  "{ MkBox(@Nat) -> nat_to_int(@Nat.0) } }",
        "Box<Box<Int>>"),
    "chain": Part(
        "Chain", lambda v: f"Link(5, Link({v}, End))",
        lambda e: f"match {e} {{ Link(@Nat, @Chain) -> match @Chain.0 "
                  "{ Link(@Nat, @Chain) -> nat_to_int(@Nat.0), End -> 0 }, "
                  "End -> 0 }"),
    "mutual": Part(
        "Ev", lambda v: f"Ev1(Od1(EvN({v})))",
        lambda e: f"match {e} {{ Ev1(@Od) -> match @Od.0 {{ Od1(@Ev) -> "
                  "match @Ev.0 { EvN(@Nat) -> nat_to_int(@Nat.0), "
                  "Ev1(@Od) -> 0 }, OdN(@Nat) -> 0 }, EvN(@Nat) -> 0 }"),
    "array": Part(
        "Array<Option<Nat>>", lambda v: f"[Some({v})]",
        lambda e: f"if array_length({e}) > 0 then {{ match {e}[0] "
                  "{ Some(@Nat) -> nat_to_int(@Nat.0), None -> 0 } } "
                  "else { 0 }", "Array<Option<Int>>"),
}


@dataclass(frozen=True)
class Whole:
    """A value a component stands in, and what takes the component out."""
    ty: str
    build: Leaf
    read: Callable[[str, str, str], str]


WHOLES = {
    "box": Whole(
        "Box<{I}>", lambda c: f"MkBox({c})",
        lambda e, i, r: f"match {e} {{ MkBox(@{i}) -> {r} }}"),
    "tuple": Whole(
        "Tuple<Int, {I}>", lambda c: f"Tuple(1, {c})",
        lambda e, i, r: f"match {e} {{ Tuple(@Int, @{i}) -> {r} }}"),
    "list": Whole(
        "List<{I}>", lambda c: f"Cons({c}, Nil)",
        lambda e, i, r: f"match {e} {{ Cons(@{i}, @List<{i}>) -> {r}, "
                        "Nil -> 0 }"),
    "elements": Whole(
        "Array<{I}>", lambda c: f"[{c}]",
        lambda e, i, r: f"if array_length({e}) > 0 then {{ let @{i} = "
                        f"{e}[0]; {r} }} else {{ 0 }}"),
}

#: How `f` makes the component: `{P}` its parameter, `{B}` a construction,
#: `{I}` the component's type.
WAYS = {
    "given": "{P}",
    "called": "same({P})",
    "built": "{B}",
    "then": "if @Bool.0 then {{ {B} }} else {{ {P} }}",
    "else": "if @Bool.0 then {{ {P} }} else {{ {B} }}",
    "twice": "if @Bool.0 then {{ {P} }} else {{ if @Int.0 > 3 then "
             "{{ {B} }} else {{ {P} }} }}",
    "match": "match @Bool.0 {{ true -> {P}, false -> {B} }}",
    "bound": "{{ let @{I} = if @Bool.0 then {{ {P} }} else {{ {B} }}; "
             "@{I}.0 }}",
    "taken": "{{ let MkBox<@{I}> = if @Bool.0 then {{ MkBox({P}) }} else "
             "{{ MkBox({B}) }}; @{I}.0 }}",
}

#: Whether the whole value is written out, or joined with one `f` was given.
JOINS = {
    "alone": "{W}",
    "joined": "if @Int.0 > 7 then {{ {W} }} else {{ {Q} }}",
}


@dataclass(frozen=True)
class ArgCell:
    part: str
    whole: str
    way: str
    join: str
    #: `f`'s values have a `Nat` where `g`'s parameter has an `Int`.
    widened: bool = False

    @property
    def id(self) -> str:
        return "-".join([self.part, self.whole, self.way, self.join,
                         *(["widened"] if self.widened else [])])


#: Shapes that are no cell, and why: nothing in them reads a range.
NOT_A_CELL = {
    "array in a data value": "a data type with an `Array` field has no sort "
    "in the solver, so a call given one is a stand-in and its `ensures` is "
    "dropped whatever the guard",
    "twin over a join of nested arrays": "the solver does not read an element "
    "of a join's element back, so the row is not proved without the guard "
    "either, and the cell would not see it",
    "comparison of a generic list": "`==` over a `List<T>` is a stand-in, so "
    "no `ensures` over it is decided",
}

ARG_CELLS = [
    ArgCell(p, w, y, j, wide)
    for p in PARTS for w in WHOLES for y in WAYS for j in JOINS
    for wide in (False, True)
    if (not wide or PARTS[p].wide is not None)
    and (p != "array" or w == "elements")  # NOT_A_CELL
]

ZERO = "@Int.result == 0"


def _arg_program(cell: ArgCell, leaf: str, g_ens: str, use: str, *,
                 f_ens: str = "true") -> str:
    """`f` makes the cell's argument with *leaf* at the construction's `Nat`
    and uses `g` of it as *use* (`{G}` the call); `go` gives `f` its values,
    the argument the `Int`."""
    part, whole = PARTS[cell.part], WHOLES[cell.whole]
    inner, outer = part.ty, whole.ty.format(I=part.ty)
    wanted = (whole.ty.format(I=part.wide) if cell.widened else outer)
    made = WAYS[cell.way].format(
        P=f"@{inner}.0", B=part.build(leaf), I=inner)
    value = JOINS[cell.join].format(W=whole.build(made), Q=f"@{outer}.0")
    # A binding at the given type first: a construction written at the
    # parameter would be built at the wide type and widen nothing.
    call = (f"{{ let @{outer} = {value}; g(@{outer}.0) }}" if cell.widened
            else f"g({value})")
    good = part.build("1")
    return (_DECLS
            + _fn("private", f"same(@{inner} -> @{inner})", f"@{inner}.0")
            + _fn("private", f"g(@{wanted} -> @Int)", "0",
                  ens=(ZERO, g_ens))
            + _fn("public", f"f(@{inner}, @{outer}, @Bool, @Int -> @Int)",
                  use.format(G=call), ens=(f_ens,))
            + _fn("public", "go(@Bool, @Int -> @Int)",
                  f"f({good}, {whole.build(good)}, @Bool.0, @Int.0)"))


def _leaf_read(cell: ArgCell) -> str:
    part, whole = PARTS[cell.part], WHOLES[cell.whole]
    outer = whole.ty.format(I=part.ty)
    inner = part.read(f"@{part.ty}.0")
    return f"({whole.read(f'@{outer}.0', part.ty, inner)}) >= 0"


@pytest.mark.parametrize("cell", ARG_CELLS, ids=lambda c: c.id)
def test_an_argument_meets_the_guard(cell: ArgCell) -> None:
    """`g(...) + MAX` is in range only from `g`'s `ensures`, which the
    solver reads only where the argument meets what `g` assumed of it.
    Every value here is one the program checks, so the row is proved; an
    `ensures` of `f` that is false of the same value is not."""
    source = _arg_program(cell, "5", "true", f"{{G}} + {INT_MAX}")
    rows = [s for e, s in _statuses(source, "f", "int_overflow")
            if e.endswith(f"+ {INT_MAX}")]
    assert rows == ["verified"], (rows, source)
    false = _arg_program(cell, "5", "true", f"{{G}} + {INT_MAX}",
                         f_ens="@Int.result == 77")
    assert [s for _, s in _statuses(false, "f", "ensures")] == [
        "violated"], false
    for flag in (0, 1):
        for n in (0, 5, 9):
            ran = pipeline.run(source, "go", [flag, n], file=FILE)
            assert (ran.trap, ran.value) == (None, INT_MAX), (ran, source)


#: When each way's argument holds the construction and not the parameter.
HOLDS_THE_BUILT = {
    "built": "true", "then": "@Bool.0", "else": "!@Bool.0",
    "twice": "!@Bool.0 && @Int.1 > 3", "match": "!@Bool.0",
    "bound": "!@Bool.0", "taken": "!@Bool.0",
}


def _drop_the_ranges(monkeypatch: pytest.MonkeyPatch) -> None:
    """The guard's side mutated: a call requires no range of its
    arguments."""
    facts = ContractVerifier._call_binding_facts
    monkeypatch.setattr(ContractVerifier, "_call_binding_facts",
                        lambda self, *a: (facts(self, *a)[0], []))


@pytest.mark.parametrize(
    "cell", [c for c in ARG_CELLS
             if c.way in HOLDS_THE_BUILT and not c.widened
             and (c.part != "array"  # NOT_A_CELL
                  or (c.join == "alone" and c.way != "taken"))],
    ids=lambda c: c.id)
def test_an_unchecked_leaf_does_not_meet_the_guard(
        cell: ArgCell, monkeypatch: pytest.MonkeyPatch) -> None:
    """The twin: `0 - @Int.0` at the leaf, and a `g` whose `ensures` restates
    that the leaf is `>= 0`.  A sum after the call, in range exactly where
    the leaf is `>= 0`, is not proved from that `ensures`, and the run stops
    where the leaf is put in the value.  With the guard's range parts
    dropped the same row is proved, so the cell sees the guard."""
    when = HOLDS_THE_BUILT[cell.way]
    if cell.join == "joined":
        when += " && @Int.1 > 7"
    row = f"0 - @Int.1 + (0 - {INT_MAX} - 1)"
    source = _arg_program(
        cell, "0 - @Int.0", _leaf_read(cell),
        f"let @Int = {{G}};\n  if {when} then {{{{ {row} }}}} else "
        "{{ 0 }}")

    def after() -> list[str]:
        return [s for e, s in _statuses(source, "f", "int_overflow")
                if e.startswith("0 - @Int.1 + ")]

    rows = after()
    assert rows and "verified" not in rows, (rows, source)
    stopped = [
        "Negative value" in str(
            pipeline.run(source, "go", [flag, n], file=FILE).trap)
        for flag in (0, 1) for n in (5, 9)]
    assert any(stopped), source
    _drop_the_ranges(monkeypatch)
    assert after() == ["verified"], source


def test_repro_a_joined_component_meets_the_guard() -> None:
    """Opaque facts alone lose this: the join is no value the solver holds a
    fact of, so its own level has to earn it."""
    test_an_argument_meets_the_guard(
        ArgCell("box2", "box", "then", "alone"))


def test_repro_a_component_out_of_a_join_meets_the_guard() -> None:
    """The component is bound out of a join whose one side is a value the
    solver was given: that side is read although the other was built here."""
    test_an_argument_meets_the_guard(
        ArgCell("box2", "box", "taken", "alone"))


def test_repro_a_widened_component_meets_the_guard() -> None:
    """A `Box<Box<Nat>>` in a value handed on as one of a `Box<Box<Int>>`:
    two facts, and the first gives the second."""
    test_an_argument_meets_the_guard(
        ArgCell("box2", "box", "given", "alone", widened=True))


def _assert_every_call_in_range(params: str, body: str, calls: int,
                                helpers: str) -> None:
    """Each `g…(…) + MAX` of *body* is in range, which only the callee's
    `ensures` gives, and a false `ensures` of `f` is not proved."""
    sig = f"f({params} -> @Int)"
    source = _DECLS + helpers + _fn("public", sig, body)
    rows = [s for e, s in _statuses(source, "f", "int_overflow")
            if e.endswith(f"+ {INT_MAX}")]
    assert rows == ["verified"] * calls, (rows, source)
    false = _DECLS + helpers + _fn("public", sig, body,
                                   ens=("@Int.result == 77",))
    assert [s for _, s in _statuses(false, "f", "ensures")] == [
        "violated"], false


def _g(name: str, ty: str) -> str:
    return _fn("private", f"{name}(@{ty} -> @Int)", "0", ens=(ZERO,))


def test_repro_a_value_passed_whole_and_then_in_another() -> None:
    """The first call needs no fact of the join itself, the second does: a
    value visited once is not done with."""
    _assert_every_call_in_range(
        "@Option<Nat>, @Bool",
        "let @Option<Nat> = if @Bool.0 then { Some(3) } else "
        "{ @Option<Nat>.0 };\n"
        f"  let @Int = g(@Option<Nat>.0) + {INT_MAX};\n"
        f"  h(MkBox(@Option<Nat>.0)) + {INT_MAX}", 2,
        _g("g", "Option<Nat>") + _g("h", "Box<Option<Nat>>"))


def test_repro_a_value_passed_as_the_wide_type_and_then_as_its_own() -> None:
    """One term at two types: the narrow fact does not follow from the wide
    one, so it is earned on its own."""
    _assert_every_call_in_range(
        "@Box<Option<Nat>>, @Bool",
        "let @Box<Option<Nat>> = MkBox(if @Bool.0 then { Some(3) } else "
        "{ match @Box<Option<Nat>>.0 { MkBox(@Option<Nat>) -> "
        "@Option<Nat>.0 } });\n"
        f"  let @Int = w(@Box<Option<Nat>>.0) + {INT_MAX};\n"
        f"  h(@Box<Option<Nat>>.0) + {INT_MAX}", 2,
        _g("w", "Box<Option<Int>>") + _g("h", "Box<Option<Nat>>"))


def test_repro_a_component_two_levels_out_of_a_join() -> None:
    """Two accessors over the join, of two sorts: each side is read through
    them in the order the value was."""
    _assert_every_call_in_range(
        "@Tuple<Int, Box<Option<Nat>>>, @Bool",
        "match if @Bool.0 then { Tuple(1, MkBox(Some(3))) } else "
        "{ @Tuple<Int, Box<Option<Nat>>>.0 } {\n"
        "    Tuple(@Int, @Box<Option<Nat>>) -> match @Box<Option<Nat>>.0 {\n"
        "      MkBox(@Option<Nat>) -> h(MkBox(@Option<Nat>.0)) + "
        f"{INT_MAX}\n    }}\n  }}", 1, _g("h", "Box<Option<Nat>>"))


def test_repro_a_component_that_states_no_range() -> None:
    """A type with no number in it states nothing, so the guard asks nothing
    of a component of one, and no definition is stated for it."""
    helpers = _g("h", "Tuple<Nat, Option<Bool>>")
    _assert_every_call_in_range(
        "@Bool", f"h(Tuple(1, Some(@Bool.0))) + {INT_MAX}", 1, helpers)


def test_repro_a_destructured_component_reads_its_level() -> None:
    """The tail of the component a destructure names equals no `Link` of a
    negative `Int`: that the tail is in its ranges is what the component's
    level says of it, and no pattern or construction reads that level."""
    body = ("let MkBox<@Chain> = @Box<Chain>.0;\n"
            "  match @Chain.0 { Link(@Nat, @Chain) -> "
            "@Chain.0 == Link(@Int.0, End), End -> false }")
    for ens, status in (("@Bool.result == false", "verified"),
                        ("@Bool.result == true", "violated")):
        source = _DECLS + _fn("public", "f(@Box<Chain>, @Int -> @Bool)",
                              body, ens=(ens,), req="@Int.0 < 0")
        assert [s for _, s in _statuses(source, "f", "ensures")] == [
            status], (ens, source)


def test_repro_an_array_literals_element_meets_the_guard() -> None:
    test_an_argument_meets_the_guard(
        ArgCell("box2", "elements", "built", "alone"))


def test_repro_an_unchecked_leaf_in_a_join_does_not_meet_the_guard(
        monkeypatch: pytest.MonkeyPatch) -> None:
    test_an_unchecked_leaf_does_not_meet_the_guard(
        ArgCell("option", "box", "then", "alone"), monkeypatch)


def test_repro_a_component_passed_on_as_a_narrower_type_meets_no_guard(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The caller holds the ranges of its own parameter's component, an
    `Option<Int>`, and `g` asks those of an `Option<Nat>`: what is held is
    left out of the guard fact by fact, and the payload's `>= 0` is not held.
    So `g`'s `ensures`, which restates it, proves no sum after the call; with
    the guard's range parts dropped it does."""
    source = (_DECLS + _fn(
        "private", "g(@Option<Nat> -> @Int)", "0",
        ens=("match @Option<Nat>.0 { Some(@Nat) -> nat_to_int(@Nat.0) >= 0, "
             "None -> true }",))
        + _fn("public", "f(@Box<Option<Int>> -> @Int)",
              "match @Box<Option<Int>>.0 { MkBox(@Option<Int>) -> {\n"
              "    let @Int = g(@Option<Int>.0);\n"
              "    match @Option<Int>.0 { Some(@Int) -> "
              f"@Int.0 + (0 - {INT_MAX} - 1), None -> 0 }}\n  }} }}"))

    def rows() -> list[str]:
        return [s for e, s in _statuses(source, "f", "int_overflow")
                if e.startswith("@Int.0 + ")]

    assert len(rows()) == 1 and "verified" not in rows(), rows()
    with monkeypatch.context() as patch:
        _drop_the_ranges(patch)
        assert rows() == ["verified"]


# =====================================================================
# Depth: a leaf, and how the program reaches it
# =====================================================================


@dataclass(frozen=True)
class Spine:
    """A type with a `Nat` at every level: its next level down, the pattern
    that binds a level's two components, and a level written out."""
    ty: str
    tail: str
    pattern: str
    build: Callable[[str, str], str]
    end: str
    #: What takes the next value out of the tail, or "" where the tail is it.
    unwrap: str = ""


SPINES = {
    "chain": Spine("Chain", "Chain", "Link(@Nat, @Chain)",
                   lambda n, t: f"Link({n}, {t})", "End"),
    "list": Spine("List<Nat>", "List<Nat>", "Cons(@Nat, @List<Nat>)",
                  lambda n, t: f"Cons({n}, {t})", "Nil"),
    "mutual": Spine("Od2", "Ev2", "Od2(@Nat, @Ev2)",
                    lambda n, t: f"Od2({n}, Ev2({n}, {t}))", "OdE",
                    "Ev2(@Nat, @Od2)"),
}

_SPINE_DECLS = _DECLS + """\
private data Od2 { Od2(Nat, Ev2), OdE }

private data Ev2 { Ev2(Nat, Od2) }

"""

REACHES = ("match", "nested", "helper", "equal", "unequal")
DEPTHS = (1, 2, 3, 4, 5)


@dataclass(frozen=True)
class DepthCell:
    spine: str
    reach: str
    depth: int

    @property
    def id(self) -> str:
        return f"{self.spine}-{self.reach}-{self.depth}"


DEPTH_CELLS = [DepthCell(s, r, d)
               for s in SPINES for r in REACHES for d in DEPTHS
               if s != "list" or r not in ("equal", "unequal")]  # NOT_A_CELL


def _spine_value(spine: Spine, depth: int, leaf: str) -> str:
    """*depth* levels, *leaf* at the last and 5 at the others."""
    built = spine.build(leaf, spine.end)
    for _ in range(depth - 1):
        built = spine.build("5", built)
    return built


def _spine_read(spine: Spine, depth: int, *, nested: bool) -> str:
    """The `Nat` *depth* levels down as an `Int`, or 0: one `match` a level,
    or one pattern for them all."""
    if nested:
        pattern = spine.pattern
        for _ in range(depth - 1):
            down = (spine.unwrap.replace(f"@{spine.ty}", pattern)
                    if spine.unwrap else pattern)
            pattern = spine.pattern.replace(f"@{spine.tail})", f"{down})")
        # Every level binds a `Nat`; the last bound is the deepest.
        return (f"match @{spine.ty}.0 {{ {pattern} -> nat_to_int(@Nat.0), "
                "_ -> 0 }")
    read = "nat_to_int(@Nat.0)"
    for level in range(depth):
        if level and spine.unwrap:
            read = f"match @{spine.tail}.0 {{ {spine.unwrap} -> {read} }}"
        read = (f"match @{spine.ty}.0 {{ {spine.pattern} -> {read}, "
                f"{spine.end} -> 0 }}")
    return read


def _depth_program(cell: DepthCell, *, false: bool = False) -> str:
    spine = SPINES[cell.spine]
    ty, more = spine.ty, ""
    if cell.reach in ("equal", "unequal"):
        value = _spine_value(spine, cell.depth, "@Int.0")
        op, says = (("==", "false") if cell.reach == "equal"
                    else ("!=", "true"))
        ens = f"@Bool.result == {says}"
        if false:
            ens = f"@Bool.result != {says}"
        f = _fn("private", f"f(@{ty}, @Int -> @Bool)",
                f"@{ty}.0 {op} {value}", ens=(ens,), req="@Int.0 < 0")
        go = f"if f({_spine_value(spine, cell.depth, '3')}, -1) then " \
             "{ 1 } else { 0 }"
        return _SPINE_DECLS + f + _fn("public", "go(@Nat -> @Int)", go)
    ens = "@Int.result > 5" if false else "@Int.result >= 0"
    read = _spine_read(spine, cell.depth, nested=cell.reach == "nested")
    if cell.reach == "helper":
        more = _fn("private", f"rd(@{ty} -> @Int)", read,
                   ens=("@Int.result >= 0",))
        read = f"rd(@{ty}.0)"
    return (_SPINE_DECLS + more
            + _fn("private", f"f(@{ty} -> @Int)", read, ens=(ens,))
            + _fn("public", "go(@Nat -> @Int)",
                  f"f({_spine_value(spine, cell.depth, '@Nat.0')})"))


def _assert_the_level_is_read(cell: DepthCell) -> None:
    source = _depth_program(cell)
    rows = [s for _, s in _statuses(source, "f", "ensures")]
    assert rows == ["verified"], (rows, source)
    false = _depth_program(cell, false=True)
    assert "verified" not in [
        s for _, s in _statuses(false, "f", "ensures")], false
    if cell.reach in ("equal", "unequal"):
        # No chain holds the negative leaf: the run stops building it, and
        # never at the `ensures`.
        ran = pipeline.run(source, "go", [1], file=FILE)
        assert "Negative value" in str(ran.trap), (ran, source)
        return
    for leaf in (0, 1, INT_MAX):
        ran = pipeline.run(source, "go", [leaf], file=FILE)
        assert (ran.trap, ran.value) == (None, leaf), (ran, source)


@pytest.mark.parametrize("cell", DEPTH_CELLS, ids=lambda c: c.id)
def test_a_component_reads_its_level_at_every_depth(cell: DepthCell) -> None:
    """The `Nat` at the cell's depth is `>= 0` however it is reached: the
    `ensures` that says so is proved, the false one beside it is not, and
    the run gives the leaf at 0, 1 and the largest `Nat`, or stops at the
    negative one a comparison is written with."""
    _assert_the_level_is_read(cell)


def _deep_negation(depth: int) -> str:
    """`0 - n` for the `Nat` *depth* levels down a chain, in range since the
    smallest such difference is above the smallest `Int`."""
    read = "0 - nat_to_int(@Nat.0)"
    for _ in range(depth):
        read = (f"match @Chain.0 {{ End -> 0, Link(@Nat, @Chain) -> {read} "
                "}")
    return _DECLS + _fn("public", "f(@Chain -> @Int)", read) + _fn(
        "public", "go(@Nat -> @Int)",
        f"f({_spine_value(SPINES['chain'], depth, '@Nat.0')})")


def _assert_the_negation_is_in_range(depth: int) -> None:
    source = _deep_negation(depth)
    rows = [s for _, s in _statuses(source, "f", "int_overflow")]
    assert rows == ["verified"], (rows, source)
    for leaf in (0, INT_MAX):
        assert pipeline.run(source, "go", [leaf], file=FILE).value == -leaf


def test_repro_a_nat_two_levels_down_negates_in_range() -> None:
    _assert_the_negation_is_in_range(2)


def test_repro_a_nat_three_levels_down_negates_in_range() -> None:
    _assert_the_negation_is_in_range(3)


def test_repro_a_nat_four_levels_down_negates_in_range() -> None:
    """Tier 3 at the base, which stated nothing below the third level."""
    _assert_the_negation_is_in_range(4)


def test_repro_a_comparison_four_levels_down_is_decided() -> None:
    """Refuted at the base with a chain no program can build."""
    _assert_the_level_is_read(DepthCell("chain", "equal", 4))


# =====================================================================
# What the definitions grant: nothing, of a value nothing vouches for
# =====================================================================

#: Reads the `Nat` two levels into a boxed chain; the sum is in range
#: exactly where that `Nat` is `>= 0`.
_INNER = (f"match @Box<Chain>.0 {{ MkBox(@Chain) -> match @Chain.0 {{ "
          "Link(@Nat, @Chain) -> match @Chain.0 { Link(@Nat, @Chain) -> "
          f"nat_to_int(@Nat.0) + (-{INT_MAX} - 1), End -> 0 }}, End -> 0 }} "
          "}")


@dataclass(frozen=True)
class Place:
    """Where the read stands, and what the row is where the parameter's type
    is assumed: no row of a closure's body is Tier 1, ranges or none."""
    body: str
    vouched: str = "verified"


PLACES = {
    "plain": Place(_INNER),
    "branch": Place(f"if @Bool.0 then {{ {_INNER} }} else {{ 0 }}"),
    "handler": Place("handle[Exn<Int>] {\n    throw(@Int) -> { 7 }\n  } "
                     f"in {{\n    {_INNER}\n  }}"),
    "closure": Place("apply_fn(fn(@Unit -> @Int) effects(pure) "
                     f"{{ {_INNER} }}, ())", "tier3"),
}


def _place_program(place: str) -> str:
    return _DECLS + _fn("public", "f(@Box<Chain>, @Bool -> @Int)",
                        PLACES[place].body)


def _place_rows(place: str) -> list[str]:
    return [s for e, s in _statuses(_place_program(place), "f",
                                    "int_overflow")
            if e.startswith("nat_to_int")]


@pytest.fixture
def nothing_vouches(monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    """No type states anything of a value: every reader of a declared type's
    facts is handed none.  The definitions are stated as before."""
    monkeypatch.setattr(ContractVerifier, "_type_invariant",
                        lambda self, *a, **k: [])
    monkeypatch.setattr(ContractVerifier, "_established_facts",
                        lambda self, facts, **k: [])
    yield


@pytest.mark.parametrize("place", sorted(PLACES))
def test_a_vouched_value_reads_its_range(place: str) -> None:
    """The control: the parameter's type is assumed, and the row is what the
    place allows."""
    assert _place_rows(place) == [PLACES[place].vouched]


@pytest.mark.parametrize("place", sorted(PLACES))
def test_the_definitions_alone_prove_no_range(
        place: str, nothing_vouches: None) -> None:
    """With nothing assumed of the parameter the same row is not proved,
    although the definitions are stated of its components."""
    rows = _place_rows(place)
    assert rows and "verified" not in rows, rows


#: A widening under an element quantifier: `f` holds the narrow fact of every
#: element, and `g` asks the wide one.
_QUANTIFIED = _DECLS + _fn(
    "private", "g(@Array<Box<Option<Int>>> -> @Int)", "0") + _fn(
    "public", "f(@Array<Box<Option<Nat>>> -> @Int)",
    "g(@Array<Box<Option<Nat>>>.0)")


def _definitions(source: str, monkeypatch: pytest.MonkeyPatch,
                 ) -> list[z3.ExprRef]:
    """Every definition verifying *source* states: the facts naming a
    `ranges:K`, assumed everywhere."""
    stated: list[z3.ExprRef] = []
    note = ContractVerifier._note_ranges
    earn = ContractVerifier._earn_ranges
    everywhere = SmtContext.assume_everywhere
    inside = [0]

    def within(method: Callable[..., None]) -> Callable[..., None]:
        def run(*a: object, **k: object) -> None:
            inside[0] += 1
            try:
                method(*a, **k)
            finally:
                inside[0] -= 1
        return run

    def recording(self: SmtContext, fact: z3.ExprRef) -> None:
        if inside[0]:
            stated.append(fact)
        everywhere(self, fact)

    with monkeypatch.context() as patch:
        patch.setattr(ContractVerifier, "_note_ranges", within(note))
        patch.setattr(ContractVerifier, "_earn_ranges", within(earn))
        patch.setattr(SmtContext, "assume_everywhere", recording)
        assert pipeline.verify(source, file=FILE).ran
    return stated


def _bounds(fact: z3.ExprRef) -> Iterator[z3.ExprRef]:
    """Every lower bound of an unknown in *fact*, outside a quantifier."""
    todo, seen = [fact], set()
    while todo:
        cur = todo.pop()
        if cur.get_id() in seen or z3.is_quantifier(cur):
            continue
        seen.add(cur.get_id())
        if z3.is_ge(cur) and not z3.is_int_value(z3.simplify(cur.arg(0))):
            yield cur
        todo.extend(cur.children())


@pytest.mark.parametrize("source", [
    pytest.param(_place_program(p), id=p) for p in sorted(PLACES)
] + [
    pytest.param(_QUANTIFIED, id="quantifier"),
    pytest.param(_arg_program(
        ArgCell("option", "box", "then", "joined"), "@Int.0", "true", "{G}"),
        id="join"),
    pytest.param(_arg_program(
        ArgCell("option", "elements", "then", "joined", True), "@Int.0",
        "true", "{G}"), id="widened-elements"),
])
def test_every_value_out_of_range_satisfies_the_definitions(
        source: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """The definitions on their own, in a solver that holds nothing else:
    every `Int` they read can be below its range at once, so they assert no
    range of anything, a quantified one included."""
    stated = _definitions(source, monkeypatch)
    assert stated
    solver = z3.Solver()
    solver.add(*stated)
    solver.add(*(z3.Not(b) for fact in stated for b in _bounds(fact)))
    assert solver.check() == z3.sat, solver


#: Field types by constructor, for the types the test below expands: the
#: rule of the declarations written again, apart from the verifier's walk.
_TRUTH_DECLS = _DECLS + """\
type Pos = { @Int | @Int.0 > 0 };

type Full = { @Option<Nat> | @Option<Nat>.0 != None };

private data Cell { MkCell(Pos, Full) }

"""


def _fields_of(ty: AdtType) -> dict[str, tuple[object, ...]]:
    return {
        "Box": {"MkBox": ty.type_args},
        "Option": {"None": (), "Some": ty.type_args},
        "Tuple": {"Tuple": ty.type_args},
        "Cell": {"MkCell": (INT, AdtType("Option", (NAT,)))},
    }[ty.name]


def _in_range(ty: object, term: z3.ExprRef) -> z3.BoolRef:
    """Every range *ty* states of *term*, at every depth, with no symbol."""
    if ty in (INT, NAT):
        return z3.And(term >= (0 if ty == NAT else INT_MIN), term <= INT_MAX)
    if not isinstance(ty, AdtType):
        return z3.BoolVal(True)
    sort, held = term.sort(), []
    fields = _fields_of(ty)
    for i in range(sort.num_constructors()):
        # The solver qualifies a constructor's name with its instance's.
        said = sort.constructor(i).name()
        [name] = [n for n in fields if said.endswith(n)]
        level = [_in_range(field, sort.accessor(i, j)(term))
                 for j, field in enumerate(fields[name])]
        held.append(z3.Implies(sort.recognizer(i)(term), z3.And(*level)))
    return z3.And(*held)


#: Programs over types that end, which between them read, earn and widen.
TRUE_OF = {
    "read": ("@Box<Box<Option<Nat>>>",
             "match @Box<Box<Option<Nat>>>.0 { MkBox(@Box<Option<Nat>>) -> "
             "match @Box<Option<Nat>>.0 { MkBox(@Option<Nat>) -> "
             "match @Option<Nat>.0 { Some(@Nat) -> 1, None -> 0 } } }", ""),
    "earned": ("@Option<Nat>, @Bool",
               "h(MkBox(if @Bool.0 then { Some(3) } else "
               "{ @Option<Nat>.0 }))", _g("h", "Box<Option<Nat>>")),
    "widened": ("@Box<Option<Nat>>", "h(@Box<Option<Nat>>.0)",
                _g("h", "Box<Option<Int>>")),
    "two types of one sort": (
        "@Box<Option<Int>>, @Box<Option<Nat>>, "
        "@Tuple<Option<Nat>, Option<Int>>, "
        "@Tuple<Option<Int>, Option<Nat>>",
        "h(@Box<Option<Int>>.0) + h(@Box<Option<Nat>>.0)",
        _g("h", "Box<Option<Int>>")),
    "refined field": (
        "@Box<Cell>", "match @Box<Cell>.0 { MkBox(@Cell) -> "
        "match @Cell.0 { MkCell(@Pos, @Full) -> h(MkBox(@Cell.0)) } }",
        _g("h", "Box<Cell>")),
    "refined argument": (
        "@Box<Option<Pos>>", "match @Box<Option<Pos>>.0 "
        "{ MkBox(@Option<Pos>) -> match @Option<Pos>.0 "
        "{ Some(@Pos) -> 1, None -> 0 } }", ""),
}


@pytest.mark.parametrize("name", sorted(TRUE_OF))
def test_each_definition_is_true_of_every_value(
        name: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """Satisfiable is not enough: a definition is stated everywhere, so it
    has to be true, of a value that breaks a refinement too (a refinement
    below the head can have no check, E506).  With `ranges:K(t)` written out in full, each one is
    valid: no value makes it false."""
    params, body, helpers = TRUE_OF[name]
    types: dict[str, object] = {}
    symbol = ContractVerifier._ranges_symbol

    def naming(self: ContractVerifier, smt: SmtContext, ty: object,
               term: z3.ExprRef) -> z3.ExprRef:
        atom = symbol(self, smt, ty, term)  # type: ignore[arg-type]
        types[atom.decl().name()] = ty
        return atom

    monkeypatch.setattr(ContractVerifier, "_ranges_symbol", naming)
    stated = _definitions(
        _TRUTH_DECLS + helpers + _fn("public", f"f({params} -> @Int)", body),
        monkeypatch)
    assert stated
    met = 0
    for fact in stated:
        bodies = [fact.body()] if z3.is_quantifier(fact) else [fact]
        for inner in bodies:
            atoms, todo = {}, [inner]
            while todo:
                cur = todo.pop()
                if (z3.is_app(cur) and cur.decl().name() in types):
                    atoms[cur.get_id()] = cur
                todo.extend(cur.children())
            assert atoms, fact
            met += len(atoms)
            full = z3.substitute(inner, *(
                (a, _in_range(types[a.decl().name()], a.arg(0)))
                for a in atoms.values()))
            solver = z3.Solver()
            solver.add(z3.Not(full))
            assert solver.check() == z3.unsat, fact
    assert met


@pytest.fixture
def ranged(monkeypatch: pytest.MonkeyPatch,
           ) -> tuple[ContractVerifier, SmtContext, z3.SortRef]:
    """A verifier and its context, emptied, and the sort `Option<Nat>` and
    `Option<Int>` share."""
    met: list[tuple[ContractVerifier, SmtContext, z3.SortRef]] = []
    built = ContractVerifier._type_invariant

    def capture(self: ContractVerifier, smt: SmtContext, ty: object,
                term: z3.ExprRef, **k: object) -> list[z3.ExprRef]:
        met.append((self, smt, term.sort()))
        return built(self, smt, ty, term, **k)  # type: ignore[arg-type]

    with monkeypatch.context() as patch:
        patch.setattr(ContractVerifier, "_type_invariant", capture)
        pipeline.verify(_DECLS + _fn(
            "public", "f(@Option<Nat> -> @Int)", "0"), file=FILE)
    verifier, smt, sort = next(
        m for m in met if isinstance(m[2], z3.DatatypeSortRef))
    smt.reset()
    return verifier, smt, sort


def test_the_order_the_ranges_are_met_in_does_not_matter(
        ranged: tuple[ContractVerifier, SmtContext, z3.SortRef],
        monkeypatch: pytest.MonkeyPatch) -> None:
    """A value read is read at each type of its sort, a fact written at the
    wide type follows from the narrow one and never the reverse, an
    element's under its quantifier: whichever comes first, and each of them
    once."""
    verifier, smt, sort = ranged
    nat, wide = (AdtType("Option", (a,)) for a in (NAT, INT))
    x, y = z3.Const("x", sort), z3.Const("y", sort)
    i = z3.Int("i")
    element = z3.Function("at", z3.IntSort(), sort)(i)
    events: list[tuple[object, z3.ExprRef, tuple[z3.ExprRef, ...], bool]] = [
        (nat, x, (), True), (nat, x, (), False), (wide, y, (), True),
        (wide, y, (), False), (wide, element, (i,), False)]
    stated: list[z3.ExprRef] = []
    monkeypatch.setattr(SmtContext, "assume_everywhere",
                        lambda self, fact: stated.append(fact))

    def of(ty: object, term: z3.ExprRef) -> z3.ExprRef:
        return verifier._ranges_symbol(smt, ty, term)  # type: ignore[arg-type]

    def level(ty: object, term: z3.ExprRef) -> z3.ExprRef:
        return verifier._ranges_level(smt, ty, term)  # type: ignore[arg-type]

    wanted = [
        *(z3.Implies(of(ty, v), level(ty, v))
          for ty in (nat, wide) for v in (x, y)),
        z3.Implies(of(nat, y), of(wide, y)),
        z3.ForAll([i], z3.Implies(of(nat, element), of(wide, element)))]
    for order in itertools.permutations(events):
        smt.range_types.clear()
        smt.range_values.clear()
        stated.clear()
        for ty, term, bound, read in (*order, *order):
            verifier._note_ranges(
                smt, ty, term, bound, read=read)  # type: ignore[arg-type]
        assert sorted(map(smt.alpha_key, stated)) == sorted(
            map(smt.alpha_key, wanted)), order


def test_what_an_argument_earns(
        ranged: tuple[ContractVerifier, SmtContext, z3.SortRef],
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The definitions one argument states, counted: of each component the
    solver holds nothing of, and not of the argument itself, which the guard
    asks one level of, nor of a component of a value it was given, whose
    level states it."""
    source = (_DECLS + _g("h", "Box<Option<Nat>>") + _fn(
        "public", "f(@Box<Option<Nat>>, @Option<Nat>, @Bool, @Bool -> @Int)",
        "{A}"))
    for argument, earned in {
        "h(@Box<Option<Nat>>.0)": 0,
        "h(MkBox(Some(1)))": 1,
        "h(MkBox(@Option<Nat>.0))": 1,
        "h(MkBox(if @Bool.0 then { Some(1) } else { @Option<Nat>.0 }))": 2,
        "match @Box<Option<Nat>>.0 { MkBox(@Option<Nat>) -> "
        "h(MkBox(@Option<Nat>.0)) }": 0,
    }.items():
        stated = _definitions(source.replace("{A}", argument), monkeypatch)
        found = [d for d in stated if z3.is_implies(d)
                 and _is_symbol(d.arg(1)) and not _is_symbol(d.arg(0))]
        assert len(found) == earned, (argument, found)


def _is_symbol(fact: z3.ExprRef) -> bool:
    """Whether *fact* is `ranges:K` of a term, and no level of one."""
    return bool(fact.decl().kind() == z3.Z3_OP_UNINTERPRETED)


def test_a_type_with_no_number_states_no_definition(
        monkeypatch: pytest.MonkeyPatch) -> None:
    source = _DECLS + _g("h", "Box<Option<Bool>>") + _fn(
        "public", "f(@Box<Box<Option<Bool>>> -> @Int)",
        "match @Box<Box<Option<Bool>>>.0 { MkBox(@Box<Option<Bool>>) -> "
        "h(@Box<Option<Bool>>.0) + h(MkBox(Some(true))) }")
    assert _definitions(source, monkeypatch) == []


#: A leaf whose narrowing is refuted (`@Int.0`) or undecided (a random
#: `Int`), and the effect its function has.
PRODUCERS = {
    "refuted": ("pure", "@Int.0"),
    "undecided": ("<Random>", "Random.random_int(-5, 5)"),
}


@pytest.mark.parametrize("place", sorted(PLACES))
@pytest.mark.parametrize("producer", sorted(PRODUCERS))
def test_an_unestablished_leaf_proves_no_narrowing(
        producer: str, place: str) -> None:
    """The leaf's own narrowing is never proved by reading the leaf back out
    of the value it was put in, wherever the value is read."""
    effects, leaf = PRODUCERS[producer]
    source = _DECLS + _fn(
        "public", "f(@Int, @Bool -> @Int)",
        f"let @Box<Chain> = MkBox(Link(5, Link({leaf}, End)));\n  "
        f"{PLACES[place].body}", effects=effects)
    rows = [s for e, s in _statuses(source, "f", "nat_bind") if e == leaf]
    assert rows and "verified" not in rows, (rows, source)


#: `mk`'s payload is narrowed out of a value it did not build, which no check
#: guards, so what its return type states below the head is disclosed.
_DISCLOSED = _DECLS + """\
type Small = { @Nat | @Nat.0 < 10 };

private fn mk(@Float64 -> @Box<Option<Small>>)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Box<Option<Int>> = MkBox(Some(float_to_int(@Float64.0)));
  @Box<Option<Int>>.0
}

"""


def test_a_disclosed_value_reads_no_refinement_through_its_ranges() -> None:
    """`ranges:K` is keyed on the type without its refinements, so reading it
    states no refinement: the disclosed `< 10` proves nothing two levels
    down, for the function that reads it or the one it is handed to."""
    source = _DISCLOSED + _fn(
        "public", "f(@Float64 -> @Int)",
        "match mk(@Float64.0) { MkBox(@Option<Small>) -> "
        "match @Option<Small>.0 { Some(@Small) -> nat_to_int(@Small.0), "
        "None -> 0 } }", ens=("@Int.result < 10",))
    rows = [s for _, s in _statuses(source, "f", "ensures")]
    assert rows and "verified" not in rows, rows


# =====================================================================
# The guard requires what the callee's entry assumes
# =====================================================================

_SIDE_TYPES = sorted({w.ty.format(I=p.ty) for w in WHOLES.values()
                      for n, p in PARTS.items() if n != "array"}
                     | {p.ty for p in PARTS.values()})


def _sides(ty: str, monkeypatch: pytest.MonkeyPatch, *,
           drop_entry: bool = False, drop_guard: bool = False,
           ) -> tuple[frozenset[int], frozenset[int]]:
    """What a function's entry assumes of a parameter of type *ty* and what a
    call requires of a value of the same term, as formula numbers.
    *drop_entry* and *drop_guard* leave the last fact out of one side.

    `f` hands its own parameter on, so the two are built over one term, in
    one function's context."""
    source = _DECLS + _fn("private", f"g(@{ty} -> @Int)", "0") + _fn(
        "public", f"f(@{ty} -> @Int)", f"g(@{ty}.0)")
    built = ContractVerifier._parameter_premise
    sides: dict[bool, frozenset[int]] = {}

    def premise(self: ContractVerifier, smt: SmtContext, *a: object,
                standing: bool = True, **k: object) -> ParameterPremise:
        made = built(self, smt, *a, standing=standing, **k)  # type: ignore[arg-type]
        facts = made.facts()
        if (drop_entry if standing else drop_guard):
            facts = facts[:-1]
        # The last entry before the call is `f`'s own.
        if standing or False not in sides:
            sides[standing] = frozenset(map(smt.alpha_key, facts))
        return made

    with monkeypatch.context() as patch:
        patch.setattr(ContractVerifier, "_parameter_premise", premise)
        _statuses(source, "f", "ensures")
    return sides[True], sides[False]


@pytest.mark.parametrize("ty", _SIDE_TYPES)
def test_the_guard_is_what_the_entry_assumes(
        ty: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """The two sides are one set of formulas; leaving one fact out of either
    makes them differ, so the comparison sees both."""
    entry, guard = _sides(ty, monkeypatch)
    assert entry and entry == guard
    entry, guard = _sides(ty, monkeypatch, drop_entry=True)
    assert entry < guard
    entry, guard = _sides(ty, monkeypatch, drop_guard=True)
    assert guard < entry


def test_a_data_type_holding_an_array_has_no_term(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Why `ranges:K` states no array element's range, which is withheld of a
    disclosed value: no term of a data sort has a type with an `Array` in it.
    A sort for such a type has to bring that rule with it."""
    built = ContractVerifier._parameter_premise
    data: list[str] = []

    def premise(self: ContractVerifier, smt: SmtContext, ty: object,
                term: z3.ExprRef, **k: object) -> ParameterPremise:
        if isinstance(term.sort(), z3.DatatypeSortRef):
            data.append(str(term))
        return built(self, smt, ty, term, **k)  # type: ignore[arg-type]

    monkeypatch.setattr(ContractVerifier, "_parameter_premise", premise)
    _statuses(_DECLS + _fn(
        "public", "f(@Box<Array<Nat>>, @Tuple<Int, Array<Nat>>, "
        "@Box<Box<Array<Nat>>>, @Box<Nat> -> @Int)", "0"), "f", "ensures")
    assert set(data) == {"@Box<Nat>.0"}


def test_an_entry_short_of_the_range_parts_loses_the_callees_own_proof(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The entry's side mutated: without what the type states, a function
    cannot prove what the guard makes its callers pay for.  (The guard's
    side is mutated in each twin above.)"""
    source = _depth_program(DepthCell("chain", "equal", 2))

    def own() -> list[str]:
        return [s for _, s in _statuses(source, "f", "ensures")]

    assert own() == ["verified"]
    monkeypatch.setattr(ContractVerifier, "_type_invariant",
                        lambda self, *a, **k: [])
    assert "verified" not in own()


# =====================================================================
# The number of a formula, against a comparison of the two
# =====================================================================


def _alpha_equal(a: z3.ExprRef, b: z3.ExprRef) -> bool:
    """The oracle: *a* and *b* walked side by side.  A bound variable is a
    de Bruijn index in its body, so two quantifiers agree when their kind,
    their variables' sorts and their bodies do; everything else by
    structure.  This was the verifier's own comparison before the numbers."""
    if a.eq(b):
        return True
    if z3.is_quantifier(a) and z3.is_quantifier(b):
        return (a.is_forall() == b.is_forall()
                and a.is_lambda() == b.is_lambda()
                and a.num_vars() == b.num_vars()
                and all(a.var_sort(i) == b.var_sort(i)
                        for i in range(a.num_vars()))
                and _alpha_equal(a.body(), b.body()))
    if z3.is_quantifier(a) or z3.is_quantifier(b):
        return False
    if z3.is_var(a) or z3.is_var(b):
        return False
    return (a.num_args() == b.num_args() and a.num_args() > 0
            and a.decl().eq(b.decl())
            and all(_alpha_equal(x, y)
                    for x, y in zip(a.children(), b.children())))


class _Formulas:
    """Random formulas over few symbols, so that two are often the same but
    for their bound variables' names, and often nearly."""

    def __init__(self, seed: int) -> None:
        self.r = random.Random(seed)
        self.array = z3.Array("a", z3.IntSort(), z3.IntSort())
        self.p = z3.Function("p", z3.IntSort(), z3.BoolSort())
        self.q = z3.Function("q", z3.IntSort(), z3.BoolSort())

    def term(self, scope: list[z3.ExprRef], shape: random.Random) -> z3.ExprRef:
        ints = [v for v in scope if v.sort() == z3.IntSort()]
        pick = shape.randrange(5)
        if pick < 2 and ints:
            return ints[shape.randrange(len(ints))]
        if pick == 2:
            return self.array[z3.Int("x") if not ints else ints[-1]]
        if pick == 3:
            return z3.IntVal(shape.randrange(2))
        return z3.Int("xy"[shape.randrange(2)])

    def formula(self, depth: int, scope: list[z3.ExprRef],
                shape: random.Random, names: random.Random) -> z3.ExprRef:
        """*shape* decides the formula and *names* only what its bound
        variables are called: few names, so a binder often shadows."""
        pick = shape.randrange(8)
        if depth == 0 or pick < 2:
            f = (self.p, self.q)[shape.randrange(2)]
            if shape.randrange(2):
                return f(self.term(scope, shape))
            return self.term(scope, shape) >= self.term(scope, shape)
        if pick < 5:
            sorts = [z3.IntSort(), z3.RealSort()]
            chosen = [sorts[shape.randrange(4) == 0]
                      for _ in range(1 + shape.randrange(2))]
            called = names.sample("ijx", len(chosen))
            bound = [z3.Const(n, s) for n, s in zip(called, chosen)]
            inside = [v for v in scope
                      if all(v.decl().name() != b.decl().name()
                             or v.sort() != b.sort() for b in bound)]
            body = self.formula(depth - 1, [*inside, *bound], shape, names)
            return (z3.ForAll if shape.randrange(3) else z3.Exists)(
                bound, body)
        if pick == 5:
            return z3.Not(self.formula(depth - 1, scope, shape, names))
        both = [self.formula(depth - 1, scope, shape, names)
                for _ in range(2)]
        return (z3.And if pick == 6 else z3.Implies)(*both)


@pytest.mark.parametrize("seed", range(6))
def test_two_formulas_share_a_number_exactly_when_they_are_one(
        seed: int) -> None:
    """Against the side-by-side comparison, over formulas built from few
    shapes under several namings: nested binders, a name bound twice, two
    sorts, `forall` beside `exists`.  A number shared by two formulas that
    differ would drop a part of a call's guard."""
    make, smt = _Formulas(seed), SmtContext()
    formulas = [make.formula(3, [], random.Random(shape),
                             random.Random(naming))
                for shape in range(seed * 40, seed * 40 + 40)
                for naming in range(3)]
    numbers = [smt.alpha_key(f) for f in formulas]
    renamed = 0
    for i, a in enumerate(formulas):
        for j, b in enumerate(formulas[:i]):
            same = _alpha_equal(a, b)
            assert (numbers[i] == numbers[j]) == same, (a, b)
            renamed += same and not a.eq(b)
    assert renamed > 5, "no two formulas differed by a name alone"


def test_the_number_tells_what_the_names_hide() -> None:
    """The near misses, written out: the order of two bound variables, a
    bound variable against a constant, a quantifier against what is not
    one, the kind, the sort, and a name bound twice."""
    smt = SmtContext()
    x, y, r = z3.Int("x"), z3.Int("y"), z3.Real("x")
    a = z3.Array("a", z3.IntSort(), z3.IntSort())
    i, j = z3.Int("i"), z3.Int("j")

    def same(one: z3.ExprRef, two: z3.ExprRef) -> bool:
        assert _alpha_equal(one, two) == (
            smt.alpha_key(one) == smt.alpha_key(two)), (one, two)
        return smt.alpha_key(one) == smt.alpha_key(two)

    forall = z3.ForAll([i], a[i] >= 0)
    assert same(forall, z3.ForAll([j], a[j] >= 0))
    assert same(z3.And(forall, x >= 0),
                z3.And(z3.ForAll([j], a[j] >= 0), x >= 0))
    assert not same(z3.ForAll([i, j], a[i] < a[j]),
                    z3.ForAll([i, j], a[j] < a[i]))
    assert not same(forall, z3.ForAll([i], a[0] >= 0))
    assert not same(forall, x >= 0)
    assert not same(forall, z3.Exists([i], a[i] >= 0))
    assert not same(z3.ForAll([x], x == x), z3.ForAll([r], r == r))
    assert not same(z3.ForAll([i], z3.ForAll([i], a[i] >= 0)),
                    z3.ForAll([i], z3.ForAll([j], a[i] >= 0)))
    assert not same(x >= 0, y >= 0)
    # Two symbols over the same parts, one of which holds a quantifier.
    assert not same(z3.And(forall, x >= 0), z3.Or(forall, x >= 0))
    assert not same(z3.And(forall, x >= 0), z3.And(x >= 0, forall))


def test_a_premise_is_asked_of_the_premises_that_stand() -> None:
    """The premises are numbered once for each set of them: a function's own
    replace the last one's, and an empty set holds nothing."""
    smt = SmtContext()
    x, i, j = z3.Int("x"), z3.Int("i"), z3.Int("j")
    a = z3.Array("a", z3.IntSort(), z3.IntSort())
    first = (x >= 0, z3.ForAll([i], a[i] >= 0))
    assert not smt.holds_as_premise(x >= 0)
    smt.standing_premises = first
    assert smt.holds_as_premise(x >= 0)
    assert smt.holds_as_premise(z3.ForAll([j], a[j] >= 0))
    assert not smt.holds_as_premise(x >= 1)
    smt.standing_premises = (x >= 1,)
    assert smt.holds_as_premise(x >= 1)
    assert not smt.holds_as_premise(x >= 0)
    smt.standing_premises = first
    smt.reset()
    assert not smt.holds_as_premise(x >= 0)


def test_a_number_outlives_no_term() -> None:
    """Z3 gives a freed term's id to the next one, so a number kept by id
    must keep its term.  The formulas here are dropped and made again under
    other shapes; each keeps the number of what it is."""
    smt = SmtContext()
    seen: dict[str, int] = {}
    for n in range(400):
        i = z3.Int(f"i{n % 3}")
        fact = z3.ForAll([i], z3.Int(f"v{n % 40}") + i >= n % 50)
        said = f"{n % 40}/{n % 50}"
        number = smt.alpha_key(fact)
        assert seen.setdefault(said, number) == number, said
        del fact, i
        if n % 50 == 0:
            gc.collect()
    assert len(set(seen.values())) == len(seen)
    for held, (term, _number) in smt._alpha_keys.items():
        assert term.get_id() == held
    smt.reset()
    assert not smt._alpha_keys and not smt._alpha_forms


def test_the_records_of_ranges_hold_the_terms_they_name(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The same for what the ranges were stated of: every record keyed by a
    term's id holds that term, and a context's records end at `reset`."""
    source = _arg_program(ArgCell("option", "elements", "then", "joined"),
                          "5", "true", "{G} + 1")
    contexts: list[SmtContext] = []
    earn = ContractVerifier._earn_ranges

    def earning(self: ContractVerifier, smt: SmtContext, *a: object) -> None:
        earn(self, smt, *a)  # type: ignore[arg-type]
        contexts.append(smt)
        for values in smt.range_values.values():
            assert all(v.term.get_id() == i for i, v in values.items())
        assert all(term.get_id() == key[0]
                   for key, term in smt.range_earned.items())
        assert all(literal.get_id() == i
                   for i, (literal, _) in smt.literal_elements.items())

    monkeypatch.setattr(ContractVerifier, "_earn_ranges", earning)
    pipeline.verify(source, file=FILE)
    smt = contexts[0]
    smt.reset()
    assert not (smt.range_types or smt.range_values or smt.range_earned
                or smt.literal_elements)
