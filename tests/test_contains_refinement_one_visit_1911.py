"""The class instrument for #1911: the refinement walk visits each type once.

`ContractVerifier._contains_refinement` (`vera/verifier.py`) and its twin in
the obligation table, `_Builder._contains_refinement`
(`vera/obligations/table.py`), ask whether a `RefinedType` is reachable from
a type through its type arguments and its constructors' fields.  Both walked
an argument that is also the field holding it (`Some` of an `Option<T>`, a
`Future<T>`'s value, a `Tuple`'s components, a user `Box<T>`'s payload) once
as an argument and again as the field, through a `seen` set copied per path,
so the work doubled with each level of nesting: `vera verify` on a parameter
nested 30 deep did not return.  The table's twin is reached from a call site
(`_boundary_formal`) and from an element carrier's entry rows, so a call
that forwards such a value stayed exponential with the verifier's walk fixed.
`ContractVerifier._states_anything`, which `_element_invariant` asks of an
`Array`'s element type (does `_invariant_at` state anything there: an `Int`
or `Nat`, or a refinement over a data type), had the same shape and doubled
wherever its answer is no.

The class is every type a nesting of one constructor family builds, at
every site that asks one of the three walks.  Its axes are the families the
issue names (`Option`, `Future`, `Tuple`, a user data type, `Array`, which
has no constructor field and was never doubled), the leaf (an unrefined
`Int`, a refinement at the bottom, which the nested-refinement facts then
walk level by level, or a `Bool`, where `_states_anything` answers no), and
the site (the parameter alone; a call that forwards it, which asks the
table's twin; or the nesting as an `Array`'s element type, which asks
`_states_anything`).

Each cell counts the work, not the time: every entry into each walk while
the cell verifies at depth 30, held to bounds written out below that are
linear in the depth.  A question (one call from outside the walk) enters
the walk a few times per level; a doubling walk enters it about 2^30 times,
and the count stops it at the bound, so a red cell fails at once rather
than hanging.  The wall clock is only a guard against a hang.

What each cell holds to account, measured against the old walks, for
`Option`, `Future`, `Tuple` and `Box`: an `Int` or `Bool` leaf at every site
makes the old refinement walks answer no at every level, and passes the
bound; with only the old `_states_anything` put back, the `Bool` leaf at the
element site still passes it, and the `Int` leaf there does not, since
`Int` is what it states.  A refined leaf is found on the walks' first path,
so those cells stay within the bound on the old walks too: they hold the
level-by-level walks to it, not the doubling.  `Array` is the control at
every leaf and site (an array of arrays asks no element question of
`_states_anything`).

The answer must not move: a "no" that should be "yes" withholds the nested
refinement obligation, which is the verifier assuming more, and either
change to `_states_anything` moves what `_invariant_at` states.  The
oracles are the old walks, kept here verbatim; the differentials hold the
three new walks to them on every type the corpus asks about and on
generated types (recursive, mutually recursive, refined and unrefined
arguments mixed, a refinement placed at each depth).
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from vera.obligations import table as obligation_table
from vera.types import BOOL, INT, NAT, STRING, AdtType, RefinedType, Type
from vera.verifier import ContractVerifier
from tests.corpus_helpers import parseable

pytestmark = pytest.mark.matrix(
    decides=["vera/verifier.py", "vera/obligations/table.py"])

ROOT = Path(__file__).resolve().parent.parent
DEPTH = 30
#: Entries into a walk one question may make: at most four per level (a
#: type argument, the same type again as the field holding it, a side
#: argument and its field), the type itself, and the leaf.  Measured at
#: depth 30 after #1911, the most any question makes is 121
#: (`_states_anything` over `Tuple<T, Bool>`).
PER_QUESTION_BOUND = 5 * DEPTH + 10
#: Entries into each walk over a whole cell: at most one question per level
#: (the nested-refinement facts ask once at each level they descend), each
#: within the bound above, plus the questions a function's signature asks.
#: Measured at depth 30, the most any cell makes is 4,061 (the refinement
#: walk, a forwarded `Tuple` with a refined leaf).
PER_CELL_BOUND = (DEPTH + 10) * PER_QUESTION_BOUND
#: A guard against a hang, not an assertion about speed: the pipeline ends
#: a cell still running after this many seconds.  A loaded runner takes a
#: second or two; a doubling walk is stopped by the counts long before.
HANG_GUARD_S = 60.0

_POS = "type PosInt = { @Int | @Int.0 > 0 };\n\n"

#: Each family: the declaration it needs, and one level of nesting.
FAMILIES: dict[str, tuple[str, Callable[[str], str]]] = {
    "Option": ("", lambda t: f"Option<{t}>"),
    "Future": ("", lambda t: f"Future<{t}>"),
    "Tuple": ("", lambda t: f"Tuple<{t}, Bool>"),
    "Box": ("private data Box<T> {\n  MkBox(T)\n}\n\n", lambda t: f"Box<{t}>"),
    "Array": ("", lambda t: f"Array<{t}>"),
}
LEAVES = ("Int", "PosInt", "Bool")
SITES = ("parameter", "forwarded", "element")


def _nested(family: str, leaf: str, depth: int) -> str:
    wrap = FAMILIES[family][1]
    t = leaf
    for _ in range(depth):
        t = wrap(t)
    return t


def _program(family: str, leaf: str, site: str, depth: int = DEPTH) -> str:
    t = _nested(family, leaf, depth)
    if site == "element":
        t = f"Array<{t}>"
    src = _POS + FAMILIES[family][0] + (
        f"private fn h(@{t} -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  0\n}\n")
    if site == "forwarded":
        src += (
            f"\npublic fn g(@{t} -> @Int)\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  h(@{t}.0)\n}}\n")
    return src


class _TooMuchWork(Exception):
    """Raised at the entry that passes a bound, so a doubling walk stops."""


class _Work:
    """The entries into one walk: per question, and over the cell."""

    def __init__(self) -> None:
        self.nesting = 0
        self.question = 0
        self.most = 0
        self.total = 0
        self.passed: str | None = None

    def enter(self) -> None:
        self.question += 1
        self.total += 1
        self.most = max(self.most, self.question)
        if self.passed is None:
            if self.question > PER_QUESTION_BOUND:
                self.passed = f"one question entered {self.question} times"
            elif self.total > PER_CELL_BOUND:
                self.passed = f"the cell entered {self.total} times"
        if self.passed is not None:
            raise _TooMuchWork(self.passed)


#: Each walk: the class, the method a caller asks, and the method each step
#: of the walk enters.  Before #1911 there was no step method: each walk
#: recursed through the method its callers ask, so counting both counts
#: every entry of either shape.
_WALKS = {
    "verifier": (ContractVerifier, "_contains_refinement",
                 "_refinement_reachable"),
    "table": (obligation_table._Builder, "_contains_refinement",
              "_refinement_reachable"),
    "states": (ContractVerifier, "_states_anything", "_states_reachable"),
}


@contextmanager
def _counting(monkeypatch: pytest.MonkeyPatch) -> Iterator[dict[str, _Work]]:
    work = {label: _Work() for label in _WALKS}
    for label, (cls, asked, step) in _WALKS.items():
        w = work[label]

        def ask(self: Any, *args: Any, _orig: Any = getattr(cls, asked),
                _w: _Work = w) -> bool:
            if _w.nesting == 0:
                _w.question = 0
            _w.nesting += 1
            try:
                _w.enter()
                return bool(_orig(self, *args))
            finally:
                _w.nesting -= 1

        monkeypatch.setattr(cls, asked, ask)
        if hasattr(cls, step):
            def enter(self: Any, *args: Any, _orig: Any = getattr(cls, step),
                      _w: _Work = w) -> bool:
                _w.enter()
                return bool(_orig(self, *args))

            monkeypatch.setattr(cls, step, enter)
    yield work


def _counted_verify(
        src: str, monkeypatch: pytest.MonkeyPatch,
) -> tuple[pipeline.Verified | None, dict[str, _Work]]:
    """Verify *src* counting every walk's entries; `None` for the result
    when a count passed its bound and stopped the run."""
    with _counting(monkeypatch) as work:
        try:
            verified = pipeline.verify(src, budget_s=HANG_GUARD_S)
        except _TooMuchWork:
            verified = None
    return verified, work


def _assert_linear(label: str, verified: pipeline.Verified | None,
                   work: dict[str, _Work]) -> None:
    passed = {k: w.passed for k, w in work.items() if w.passed is not None}
    assert passed == {}, f"{label}: {passed}"
    # Premise: the program is one the verifier finishes on, so the counts
    # are a whole verification's and not an early refusal's.
    assert verified is not None and verified.ran, label
    assert verified.ok, verified.errors


# =====================================================================
# The oracle: the walk as it was before #1911, verbatim but for its helpers
# =====================================================================


def _old_walk(
    ty: Type | None,
    seen: frozenset[str],
    ctors: Callable[[AdtType], tuple[str, ...]],
    fields: Callable[[str, AdtType], tuple[Type, ...] | None],
) -> bool:
    if isinstance(ty, RefinedType):
        return True
    if not isinstance(ty, AdtType):
        return False
    key = repr(ty)
    if key in seen:
        return False
    deeper = seen | {key}
    if any(_old_walk(a, deeper, ctors, fields) for a in ty.type_args):
        return True
    for ctor in ctors(ty):
        fs = fields(ctor, ty)
        if fs and any(_old_walk(f, deeper, ctors, fields) for f in fs):
            return True
    return False


def _old_verifier(v: ContractVerifier, ty: Type | None,
                  seen: frozenset[str] = frozenset()) -> bool:
    return _old_walk(ty, seen, v._adt_constructor_names, v._payload_field_types)


def _old_builder(b: Any, ty: Type | None,
                 seen: frozenset[str] = frozenset()) -> bool:
    return _old_walk(ty, seen, lambda t: b.ctors(t.name), b.ftypes)


def _old_states(v: ContractVerifier, ty: Type | None,
                seen: frozenset[str] = frozenset()) -> bool:
    """`ContractVerifier._states_anything` as it was before #1911."""
    base = v._strip_refinements(ty)
    if isinstance(ty, RefinedType):
        if isinstance(base, AdtType):
            return True
    if base in (INT, NAT):
        return True
    if not isinstance(base, AdtType):
        return False
    key = repr(base)
    if key in seen:
        return False
    deeper = seen | {key}
    if any(_old_states(v, arg, deeper) for arg in base.type_args):
        return True
    for ctor in v._adt_constructor_names(base):
        fields = v._payload_field_types(ctor, base)
        if fields and any(_old_states(v, f, deeper) for f in fields):
            return True
    return False


class _Record:
    """The questions both walks were asked, each with both answers, and the
    instances that answered them."""

    def __init__(self) -> None:
        #: (walk, repr of the type, seen, new answer, old answer)
        self.asked: list[tuple[str, str, frozenset[str], bool, bool]] = []
        self.verifiers: list[ContractVerifier] = []
        self.builders: list[Any] = []

    def mismatches(self) -> list[tuple[str, str, frozenset[str], bool, bool]]:
        return [a for a in self.asked if a[3] != a[4]]


@contextmanager
def _recording(monkeypatch: pytest.MonkeyPatch) -> Iterator[_Record]:
    """Answer every question with the new walk, and record the old walk's
    answer to it, asked of the same instance at the same moment."""
    rec = _Record()
    new_v = ContractVerifier._contains_refinement
    new_b = obligation_table._Builder._contains_refinement
    new_s = ContractVerifier._states_anything
    init_v = ContractVerifier.__init__
    init_b = obligation_table._Builder.__init__

    def ask_v(self: ContractVerifier, ty: Type | None,
              seen: frozenset[str]) -> bool:
        got = new_v(self, ty, seen)
        rec.asked.append(("verifier", repr(ty), seen, got,
                          _old_verifier(self, ty, seen)))
        return got

    def ask_b(self: Any, ty: Type | None,
              seen: frozenset[str] = frozenset()) -> bool:
        got = new_b(self, ty, seen)
        rec.asked.append(("table", repr(ty), seen, got,
                          _old_builder(self, ty, seen)))
        return got

    def ask_s(self: ContractVerifier, ty: Type | None,
              seen: frozenset[str]) -> bool:
        got = new_s(self, ty, seen)
        rec.asked.append(("states", repr(ty), seen, got,
                          _old_states(self, ty, seen)))
        return got

    def make_v(self: ContractVerifier, *args: Any, **kwargs: Any) -> None:
        init_v(self, *args, **kwargs)
        rec.verifiers.append(self)

    def make_b(self: Any, *args: Any, **kwargs: Any) -> None:
        init_b(self, *args, **kwargs)
        rec.builders.append(self)

    monkeypatch.setattr(ContractVerifier, "_contains_refinement", ask_v)
    monkeypatch.setattr(obligation_table._Builder, "_contains_refinement", ask_b)
    monkeypatch.setattr(ContractVerifier, "_states_anything", ask_s)
    monkeypatch.setattr(ContractVerifier, "__init__", make_v)
    monkeypatch.setattr(obligation_table._Builder, "__init__", make_b)
    yield rec


# =====================================================================
# The reported instance
# =====================================================================


def test_repro_1911_option_nested_30_walks_linearly(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The issue's program, `Option` nested 30 deep, under `vera verify
    --no-reconcile`: about 2^30 entries into the walk before the fix, which
    never returned, and a few per level after it."""
    src = (
        f"private fn h(@{_nested('Option', 'Int', DEPTH)} -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n  0\n}\n")
    verified, work = _counted_verify(src, monkeypatch)
    _assert_linear("Option/Int/parameter", verified, work)
    # Premise: the walk was asked, so a count of zero is not the pass.
    assert work["verifier"].total > DEPTH


# =====================================================================
# The class: every family, leaf and site at depth 30
# =====================================================================


@pytest.mark.parametrize("site", SITES)
@pytest.mark.parametrize("leaf", LEAVES)
@pytest.mark.parametrize("family", list(FAMILIES))
def test_nested_family_walks_linearly(
        family: str, leaf: str, site: str,
        monkeypatch: pytest.MonkeyPatch) -> None:
    label = f"{family}/{leaf}/{site}"
    verified, work = _counted_verify(_program(family, leaf, site), monkeypatch)
    _assert_linear(label, verified, work)
    # Premise: the walk the site is there to ask was asked at the depth, so
    # the bound holds a walk that ran and not one nothing reached.
    asked = {"parameter": "verifier", "forwarded": "table",
             "element": "states"}[site]
    if not (family == "Array" and site == "element"):
        assert work[asked].total > DEPTH, (label, work[asked].total)


@pytest.mark.parametrize("leaf", LEAVES)
@pytest.mark.parametrize("family", list(FAMILIES))
def test_nested_family_answer_matches_the_old_walk(
        family: str, leaf: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """At a depth the old walks can still finish (8), every question the
    family's forwarded and element programs ask is answered as the old walks
    answer it, and the leaf decides the answer from the outermost level: a
    refinement for the refinement walks, an `Int` under it or bare for
    `_states_anything`."""
    with _recording(monkeypatch) as rec:
        for site in ("forwarded", "element"):
            verified = pipeline.verify(_program(family, leaf, site, 8))
            assert verified.ok, verified.errors
    # An array of arrays states nothing per element (no element premise is
    # built for it), so the `Array` family never asks `_states_anything`.
    asked = {"verifier", "table"} | (set() if family == "Array" else {"states"})
    assert {a[0] for a in rec.asked} == asked
    assert rec.mismatches() == []
    v, b = rec.verifiers[0], rec.builders[0]
    pos = v.env.type_aliases["PosInt"].resolved_type
    ty: Type = {"Int": INT, "PosInt": pos, "Bool": BOOL}[leaf]
    for _ in range(8):
        ty = _wrap_type(family, ty)
    assert v._contains_refinement(ty, frozenset()) is (leaf == "PosInt")
    assert b._contains_refinement(ty) is (leaf == "PosInt")
    assert v._states_anything(ty, frozenset()) is (leaf != "Bool")


def _wrap_type(family: str, ty: Type) -> Type:
    if family == "Tuple":
        return AdtType("Tuple", (ty, BOOL))
    return AdtType(family, (ty,))


# =====================================================================
# The differential over the corpus
# =====================================================================


def _corpus() -> list[Path]:
    found: list[Path] = []
    for d in ("examples", "tests/conformance"):
        found.extend(sorted((ROOT / d).rglob("*.vera")))
    return parseable(found)


_CORPUS = _corpus()


@pytest.mark.parametrize(
    "path", _CORPUS, ids=[p.relative_to(ROOT).as_posix() for p in _CORPUS])
def test_corpus_questions_answered_as_the_old_walk(
        path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Every type either walk is asked about while the program verifies is
    answered as the old walk answers it, at the same instance and moment; the
    program is compiled and reconciled too, so code generation's table asks."""
    with _recording(monkeypatch) as rec:
        pipeline.verify(path, root=path.parent, reconcile=True)
    assert rec.mismatches() == []


def test_corpus_differential_reads_both_answers() -> None:
    """The corpus differential's own premise: on a program that asks, all
    three walks are asked, and each walk's answers include a yes and a no,
    so agreement is not walks that stopped answering."""
    def fn(name: str, param: str, body: str = "0") -> str:
        return (f"\nprivate fn {name}(@{param} -> @Int)\n  requires(true)\n"
                f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}\n")

    mp = pytest.MonkeyPatch()
    try:
        with _recording(mp) as rec:
            verified = pipeline.verify(
                _program("Option", "PosInt", "forwarded", 3)
                + fn("k", "Option<Int>")
                + fn("m", "Option<Int>", "k(@Option<Int>.0)")
                + fn("el", "Array<Option<Bool>>")
                + fn("fl", "Array<Option<Int>>"))
    finally:
        mp.undo()
    assert verified.ok, verified.errors
    answers: dict[str, set[bool]] = {}
    for walk, _ty, _seen, got, _old in rec.asked:
        answers.setdefault(walk, set()).add(got)
    assert answers == {"verifier": {True, False}, "table": {True, False},
                       "states": {True, False}}
    assert rec.mismatches() == []



# =====================================================================
# The differential over generated types
# =====================================================================

#: Declarations the generated types are built over: a user generic, a pair
#: (refined and unrefined arguments side by side), a recursive generic, a
#: mutually recursive generic pair, a recursive type over two parameters, a
#: recursive pair whose refinement is reached only through the back edge
#: (`Ring` / `Link`, and the generic `Wrap` / `Inner`), a field-refined
#: record, an unrefined recursive tree over `Int`, and recursive types with
#: nothing `_states_anything` states (`BList`, and the mutual `Ping` /
#: `Pong`).
_DECLS = _POS + """\
private data Box<T> {
  MkBox(T)
}

private data Pair<A, B> {
  MkPair(A, B)
}

private data Chain<T> {
  Link1(T, Chain<T>),
  End1
}

private data Even<T> {
  ECons(T, Odd<T>),
  ENil
}

private data Odd<T> {
  OCons(T, Even<T>)
}

private data Duo<A, B> {
  D(A, Duo<A, B>),
  DB(B)
}

private data Ring {
  Hop(Link),
  Stop(PosInt)
}

private data Link {
  Next(Ring)
}

private data Wrap<T> {
  W(Inner<T>)
}

private data Inner<T> {
  I(Wrap<T>),
  J(T)
}

private data Rec {
  MkRec(PosInt)
}

private data Tree {
  Node(Tree, Tree),
  Leaf(Int)
}

private data BList {
  BCons(Bool, BList),
  BNil
}

private data Ping {
  P(Pong),
  PEnd(Bool)
}

private data Pong {
  Q(Ping)
}

private fn h(@Box<Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}
"""

_UNARY = ("Option", "Future", "Array", "Box", "Chain", "Even", "Odd",
          "Wrap", "Inner")
_BINARY = ("Tuple", "Pair", "Duo")


@pytest.fixture(scope="module")
def walkers() -> tuple[ContractVerifier, Any, Type]:
    mp = pytest.MonkeyPatch()
    try:
        with _recording(mp) as rec:
            verified = pipeline.verify(_DECLS)
    finally:
        mp.undo()
    assert verified.ok, verified.errors
    v, b = rec.verifiers[0], rec.builders[0]
    pos = v.env.type_aliases["PosInt"].resolved_type
    assert isinstance(pos, RefinedType)
    return v, b, pos


def _leaves(pos: RefinedType) -> tuple[list[Type], list[Type]]:
    """The leaves no walk answers yes at (quiet), and the ones some walk
    does (loud): a refinement for the refinement walks, an `Int`, a `Nat`
    or a refinement over a data type for `_states_anything`.  The refined
    `Bool` is loud for the refinement walks and quiet for
    `_states_anything`, which reads it as its base."""
    refined_bool = RefinedType(BOOL, pos.predicate)
    refined_box = RefinedType(AdtType("Box", (BOOL,)), pos.predicate)
    quiet = [BOOL, STRING, AdtType("BList", ()), AdtType("Ping", ()),
             AdtType("Pong", ())]
    loud = [INT, NAT, pos, refined_bool, refined_box, AdtType("Ring", ()),
            AdtType("Link", ()), AdtType("Rec", ()), AdtType("Tree", ())]
    return quiet, loud


def _depth_one(pos: RefinedType) -> list[Type]:
    quiet, loud = _leaves(pos)
    atoms = quiet + loud
    out = list(atoms)
    out += [AdtType(u, (a,)) for u in _UNARY for a in atoms]
    out += [AdtType(n, (a, c)) for n in _BINARY for a in atoms for c in atoms]
    return out


def _random_type(rng: random.Random, pos: RefinedType, depth: int) -> Type:
    quiet, loud = _leaves(pos)
    if depth == 0 or rng.random() < 0.2:
        # Loud leaves rare, so many types answer no and a cut-short yes
        # would show.
        return rng.choice(loud) if rng.random() < 0.1 else rng.choice(quiet)
    if rng.random() < 0.7:
        return AdtType(rng.choice(_UNARY),
                       (_random_type(rng, pos, depth - 1),))
    return AdtType(rng.choice(_BINARY),
                   (_random_type(rng, pos, depth - 1),
                    _random_type(rng, pos, depth - 1)))


def _marked_at_each_depth(pos: RefinedType, height: int = 6) -> list[Type]:
    """A chain of every family, `height` deep over `Bool`, with one loud
    leaf as the chain's leaf or as a side argument at each level, and the
    chain with none."""
    _, loud = _leaves(pos)
    families = _UNARY + _BINARY
    out: list[Type] = []
    for marker in loud[:5]:
        for start in range(len(families)):
            for where in [None, *range(height + 1)]:
                ty: Type = marker if where == 0 else BOOL
                for level in range(1, height + 1):
                    name = families[(start + level) % len(families)]
                    if name in _BINARY:
                        side = marker if where == level else BOOL
                        ty = AdtType(name, (ty, side))
                    else:
                        ty = AdtType(name, (ty,))
                out.append(ty)
    return out


def _generated(pos: RefinedType) -> list[Type]:
    rng = random.Random(1911)
    return (_depth_one(pos) + _marked_at_each_depth(pos)
            + [_random_type(rng, pos, 4) for _ in range(600)])


def test_generated_types_answered_as_the_old_walk(
        walkers: tuple[ContractVerifier, Any, Type]) -> None:
    v, b, pos = walkers
    assert isinstance(pos, RefinedType)
    types = _generated(pos)
    # `_states_anything`'s one caller passes no cut; the cuts exercise the
    # parameter all three walks take.
    cuts = [frozenset(), frozenset({repr(AdtType("Ring", ()))}),
            frozenset({repr(AdtType("Chain", (INT,)))}),
            frozenset({repr(AdtType("Ping", ()))})]
    wrong: list[tuple[str, str, frozenset[str]]] = []
    answers: dict[str, set[bool]] = {"verifier": set(), "states": set()}
    for ty in types:
        for seen in cuts:
            old_v = _old_verifier(v, ty, seen)
            old_b = _old_builder(b, ty, seen)
            old_s = _old_states(v, ty, seen)
            if v._contains_refinement(ty, seen) is not old_v:
                wrong.append(("verifier", repr(ty), seen))
            if b._contains_refinement(ty, seen) is not old_b:
                wrong.append(("table", repr(ty), seen))
            if v._states_anything(ty, seen) is not old_s:
                wrong.append(("states", repr(ty), seen))
            answers["verifier"].add(old_v)
            answers["states"].add(old_s)
    assert wrong == []
    # Premise: the generated set holds both answers of each question, so
    # it can tell a walk that answers yes everywhere, or no, from the old.
    assert answers == {"verifier": {True, False}, "states": {True, False}}

# =====================================================================
# A recursive type cut off on the path is not remembered as refinement-free
# =====================================================================


@pytest.mark.parametrize("order", ["ring_first", "link_first"])
def test_back_edge_refinement_found_in_either_order(
        order: str, walkers: tuple[ContractVerifier, Any, Type]) -> None:
    """`Link`'s only refinement is reached through its back edge to `Ring`:
    walking `Ring` enters `Link`, whose one field is `Ring` again and is cut
    off there with a provisional no.  A walk that kept that no as `Link`'s
    answer would say `Link` holds no refinement when asked next; each call
    must find it, whatever was asked before, on the same instance."""
    v, b, _ = walkers
    ring, link = AdtType("Ring", ()), AdtType("Link", ())
    wrap = AdtType("Wrap", (INT,))
    inner = AdtType("Inner", (INT,))
    ring_tuple = AdtType("Tuple", (link, ring))
    asks = [ring, link, ring_tuple] if order == "ring_first" else [
        link, ring, ring_tuple]
    for ty in asks:
        assert v._contains_refinement(ty, frozenset()) is True, repr(ty)
        assert b._contains_refinement(ty) is True, repr(ty)
    # The generic pair holds no refinement at `Int`, in either order, and
    # does at `PosInt`: the cut answers no only for the visit it cuts.
    for ty in (wrap, inner):
        assert v._contains_refinement(ty, frozenset()) is False
        assert b._contains_refinement(ty) is False
    pos = v.env.type_aliases["PosInt"].resolved_type
    for name in (("Inner", "Wrap") if order == "link_first"
                 else ("Wrap", "Inner")):
        ty = AdtType(name, (pos,))
        assert v._contains_refinement(ty, frozenset()) is True
        assert b._contains_refinement(ty) is True
    # A cut the caller names is honoured: `Link` with `Ring` cut has no
    # path to the refinement, as the old walk says too.
    cut = frozenset({repr(ring)})
    assert v._contains_refinement(link, cut) is False
    assert _old_verifier(v, link, cut) is False
