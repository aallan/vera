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

The class is every type a nesting of one constructor family builds.  Its
axes are the families the issue names (`Option`, `Future`, `Tuple`, a user
data type, `Array`, which has no constructor field and was never doubled),
the leaf (an unrefined `Int`, or a refinement at the bottom, which the
nested-refinement facts then walk level by level), and the site (the
parameter alone, or a call that forwards it, which asks the table's twin).
Each cell verifies in under a second at depth 30.

What each cell holds to account: an `Int` leaf of `Option`, `Future`,
`Tuple` and `Box` makes the old walk answer no at every level, 2^30 visits,
and did not finish (killed at 20 seconds, at both sites).  A refined leaf is
found on the walk's first path, so the old walk answered it at once: those
cells hold the nested-refinement facts' level-by-level walk to the bound,
not the doubling.  `Array` is the control at both leaves.

The answer must not move: a "no" that should be "yes" withholds the nested
refinement obligation, which is the verifier assuming more.  The oracle is
the old walk, kept here verbatim; the differentials hold both new walks to
it on every type the corpus asks about and on generated types (recursive,
mutually recursive, refined and unrefined arguments mixed, a refinement
placed at each depth).
"""

from __future__ import annotations

import random
import time
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from vera.obligations import table as obligation_table
from vera.types import BOOL, INT, STRING, AdtType, RefinedType, Type
from vera.verifier import ContractVerifier

pytestmark = pytest.mark.matrix(
    decides=["vera/verifier.py", "vera/obligations/table.py"])

ROOT = Path(__file__).resolve().parent.parent
DEPTH = 30
#: The whole verify, check included, of a one-function program.
LIMIT_S = 1.0
#: The pipeline's budget for one cell, well past the bound the cell asserts.
BUDGET_S = 60.0

_POS = "type PosInt = { @Int | @Int.0 > 0 };\n\n"

#: Each family: the declaration it needs, and one level of nesting.
FAMILIES: dict[str, tuple[str, Callable[[str], str]]] = {
    "Option": ("", lambda t: f"Option<{t}>"),
    "Future": ("", lambda t: f"Future<{t}>"),
    "Tuple": ("", lambda t: f"Tuple<{t}, Int>"),
    "Box": ("private data Box<T> {\n  MkBox(T)\n}\n\n", lambda t: f"Box<{t}>"),
    "Array": ("", lambda t: f"Array<{t}>"),
}
LEAVES = ("Int", "PosInt")
SITES = ("parameter", "forwarded")


def _nested(family: str, leaf: str, depth: int) -> str:
    wrap = FAMILIES[family][1]
    t = leaf
    for _ in range(depth):
        t = wrap(t)
    return t


def _program(family: str, leaf: str, site: str, depth: int = DEPTH) -> str:
    t = _nested(family, leaf, depth)
    src = _POS + FAMILIES[family][0] + (
        f"private fn h(@{t} -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  0\n}\n")
    if site == "forwarded":
        src += (
            f"\npublic fn g(@{t} -> @Int)\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  h(@{t}.0)\n}}\n")
    return src


def _timed_verify(src: str) -> tuple[pipeline.Verified, float]:
    t0 = time.monotonic()
    verified = pipeline.verify(src, budget_s=BUDGET_S)
    return verified, time.monotonic() - t0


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

    def make_v(self: ContractVerifier, *args: Any, **kwargs: Any) -> None:
        init_v(self, *args, **kwargs)
        rec.verifiers.append(self)

    def make_b(self: Any, *args: Any, **kwargs: Any) -> None:
        init_b(self, *args, **kwargs)
        rec.builders.append(self)

    monkeypatch.setattr(ContractVerifier, "_contains_refinement", ask_v)
    monkeypatch.setattr(obligation_table._Builder, "_contains_refinement", ask_b)
    monkeypatch.setattr(ContractVerifier, "__init__", make_v)
    monkeypatch.setattr(obligation_table._Builder, "__init__", make_b)
    yield rec


# =====================================================================
# The reported instance
# =====================================================================


def test_repro_1911_option_nested_30_verifies_under_a_second() -> None:
    """The issue's program, `Option` nested 30 deep, under `vera verify
    --no-reconcile`: 2^30 visits before the fix, which never returned."""
    src = (
        f"private fn h(@{_nested('Option', 'Int', DEPTH)} -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n  0\n}\n")
    verified, elapsed = _timed_verify(src)
    assert verified.ok, verified.errors
    assert elapsed < LIMIT_S, f"{elapsed:.2f}s"


# =====================================================================
# The class: every family, leaf and site at depth 30
# =====================================================================


@pytest.mark.parametrize("site", SITES)
@pytest.mark.parametrize("leaf", LEAVES)
@pytest.mark.parametrize("family", list(FAMILIES))
def test_nested_family_verifies_under_a_second(
        family: str, leaf: str, site: str) -> None:
    verified, elapsed = _timed_verify(_program(family, leaf, site))
    # Premise: the program is one the verifier finishes on, so the bound
    # below times a verification and not an early refusal.
    assert verified.ran, verified.checked.errors
    assert verified.ok, verified.errors
    assert elapsed < LIMIT_S, f"{family}/{leaf}/{site}: {elapsed:.2f}s"


@pytest.mark.parametrize("leaf", LEAVES)
@pytest.mark.parametrize("family", list(FAMILIES))
def test_nested_family_answer_matches_the_old_walk(
        family: str, leaf: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """At a depth the old walk can still finish (8), every question the
    family's forwarded program asks is answered as the old walk answers it,
    and a refined leaf is found from the outermost level."""
    with _recording(monkeypatch) as rec:
        verified = pipeline.verify(_program(family, leaf, "forwarded", 8))
    assert verified.ok, verified.errors
    assert rec.asked, "no walk was asked about the program's types"
    assert rec.mismatches() == []
    v, b = rec.verifiers[0], rec.builders[0]
    pos = v.env.type_aliases["PosInt"].resolved_type
    leaf_ty = pos if leaf == "PosInt" else INT
    ty: Type = leaf_ty
    for _ in range(8):
        ty = _wrap_type(family, ty)
    want = leaf == "PosInt"
    assert v._contains_refinement(ty, frozenset()) is want
    assert b._contains_refinement(ty) is want


def _wrap_type(family: str, ty: Type) -> Type:
    if family == "Tuple":
        return AdtType("Tuple", (ty, INT))
    return AdtType(family, (ty,))


# =====================================================================
# The differential over the corpus
# =====================================================================


def _corpus() -> list[Path]:
    found: list[Path] = []
    for d in ("examples", "tests/conformance"):
        found.extend(sorted((ROOT / d).rglob("*.vera")))
    return found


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
    """The corpus differential's own premise: on a program that asks, both
    walks are asked, and the answers include a yes and a no, so agreement is
    not two walks that both stopped answering."""
    mp = pytest.MonkeyPatch()
    try:
        with _recording(mp) as rec:
            pipeline.verify(_program("Option", "PosInt", "forwarded", 3)
                            + "\nprivate fn k(@Option<Int> -> @Int)\n"
                            "  requires(true)\n  ensures(true)\n"
                            "  effects(pure)\n{\n  0\n}\n\n"
                            "public fn m(@Option<Int> -> @Int)\n"
                            "  requires(true)\n  ensures(true)\n"
                            "  effects(pure)\n{\n  k(@Option<Int>.0)\n}\n")
    finally:
        mp.undo()
    walks = {a[0] for a in rec.asked}
    answers = {a[3] for a in rec.asked}
    assert walks == {"verifier", "table"}
    assert answers == {True, False}
    assert rec.mismatches() == []


# =====================================================================
# The differential over generated types
# =====================================================================

#: Declarations the generated types are built over: a user generic, a pair
#: (refined and unrefined arguments side by side), a recursive generic, a
#: mutually recursive generic pair, a recursive type over two parameters, a
#: recursive pair whose refinement is reached only through the back edge
#: (`Ring` / `Link`, and the generic `Wrap` / `Inner`), a field-refined
#: record and an unrefined recursive tree.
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
_NULLARY = ("Ring", "Link", "Rec", "Tree")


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


def _atoms(pos: Type) -> list[Type]:
    return [INT, BOOL, STRING, pos] + [AdtType(n, ()) for n in _NULLARY]


def _depth_one(pos: Type) -> list[Type]:
    atoms = _atoms(pos)
    out = list(atoms)
    out += [AdtType(u, (a,)) for u in _UNARY for a in atoms]
    out += [AdtType(n, (a, c)) for n in _BINARY for a in atoms for c in atoms]
    return out


def _random_type(rng: random.Random, pos: Type, depth: int) -> Type:
    atoms = _atoms(pos)
    if depth == 0 or rng.random() < 0.2:
        # Refined leaves rare, so most types answer no and a cut-short yes
        # would show.
        return pos if rng.random() < 0.1 else rng.choice(
            [a for a in atoms if a is not pos])
    if rng.random() < 0.7:
        return AdtType(rng.choice(_UNARY),
                       (_random_type(rng, pos, depth - 1),))
    return AdtType(rng.choice(_BINARY),
                   (_random_type(rng, pos, depth - 1),
                    _random_type(rng, pos, depth - 1)))


def _refined_at_each_depth(pos: Type, height: int = 6) -> list[Type]:
    """A chain of every family, `height` deep, with the refinement as the
    leaf or as a side argument at each level, and the chain with none."""
    families = _UNARY + _BINARY
    out: list[Type] = []
    for start in range(len(families)):
        for where in [None, *range(height + 1)]:
            ty: Type = pos if where == 0 else INT
            for level in range(1, height + 1):
                name = families[(start + level) % len(families)]
                if name in _BINARY:
                    side = pos if where == level else BOOL
                    ty = AdtType(name, (ty, side))
                else:
                    ty = AdtType(name, (ty,))
            out.append(ty)
    return out


def _generated(pos: Type) -> list[Type]:
    rng = random.Random(1911)
    return (_depth_one(pos) + _refined_at_each_depth(pos)
            + [_random_type(rng, pos, 4) for _ in range(400)])


def test_generated_types_answered_as_the_old_walk(
        walkers: tuple[ContractVerifier, Any, Type]) -> None:
    v, b, pos = walkers
    types = _generated(pos)
    cuts = [frozenset(), frozenset({repr(AdtType("Ring", ()))}),
            frozenset({repr(AdtType("Chain", (INT,)))})]
    wrong: list[tuple[str, str, frozenset[str]]] = []
    answers: set[bool] = set()
    for ty in types:
        for seen in cuts:
            old_v = _old_verifier(v, ty, seen)
            old_b = _old_builder(b, ty, seen)
            if v._contains_refinement(ty, seen) is not old_v:
                wrong.append(("verifier", repr(ty), seen))
            if b._contains_refinement(ty, seen) is not old_b:
                wrong.append(("table", repr(ty), seen))
            answers.add(old_v)
    assert wrong == []
    # Premise: the generated set holds both answers, so it can tell a walk
    # that answers yes everywhere, or no, from the old one.
    assert answers == {True, False}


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
