"""The positions below a value where its type and the type it is held to
differ: found by visiting each pair of types once, and listed only along the
paths that end in one (#1731).

Two walks list them: `_Builder._refined_paths` (`vera/obligations/table.py`)
the refinements, `narrowing.differing_tree` the `Nat`s whose source is an
`Int`.  A list has one entry per path, and the paths through data types that
name each other multiply with each type, so a walk that takes every path to
learn that nothing differs does not finish on a handful of them.

* The counts: the work on N types that name each other, where nothing
  differs, grows with N and not with the paths.
* The lists: each walk gives what the walk of every path gives, over types
  drawn at random and over a refinement at each position of three types.
  The walk of every path is written out here as the definition.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterator

import pytest

from tests import pipeline
from vera import narrowing
from vera.obligations import table as obligation_table
from vera.types import (
    BOOL, INT, NAT, AdtType, RefinedType, Type, TypeVar, base_type,
    substitute,
)

Fields = Callable[[str, "Type | None"], "tuple[Type, ...] | None"]


# -- the counts ---------------------------------------------------------


class _TooMuch(AssertionError):
    """The walk passed its budget: a count, so that no test hangs."""


def _program(n: int, source: str, target: str) -> str:
    """*n* data types of three constructors that name each other, and a
    call that passes an `A<source>` where an `A<target>` is taken."""
    names = "ABCDEFGH"[:n]
    out = ["type Pos = { @Int | @Int.0 > 0 };\n"]
    for i, name in enumerate(names):
        one, two, three = (f"{names[(i + k) % n]}<T>" for k in (1, 2, 3))
        out.append(
            f"private data {name}<T> {{ {name}Nil, {name}1(T, {one}, {two}), "
            f"{name}2(Int, {two}, {three}), {name}3({one}, {three}) }}\n")
    for fn, param, body in (
            ("pick", target, f"match @A<{target}>.0 {{ ANil -> 0, _ -> 1 }}"),
            ("twice", source, f"pick(@A<{source}>.0)")):
        out.append(f"private fn {fn}(@A<{param}> -> @Int)\n  requires(true)\n"
                   f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}\n")
    return "\n".join(out)


def _visits(monkeypatch: pytest.MonkeyPatch, n: int, source: str,
            target: str, budget: int = 5_000) -> int:
    """How many times listing the program's rows asks for the fields of a
    constructor: once or twice for each constructor a walk takes apart."""
    typed = pipeline.typed(_program(n, source, target))
    count = 0
    fields = type(typed).field_types_at

    def counted(self: object, ctor: str, ty: Type | None) -> object:
        nonlocal count
        count += 1
        if count > budget:
            raise _TooMuch(f"the walk passed {budget} visits at {n} types")
        return fields(self, ctor, ty)  # type: ignore[arg-type]

    with monkeypatch.context() as patch:
        patch.setattr(type(typed), "field_types_at", counted)
        obligation_table.build(typed)
    return count


def test_repro_1731_six_types_that_name_each_other(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The source is the target's own type, so no position differs."""
    assert _visits(monkeypatch, 6, "Int", "Int") <= 1_000


def test_repro_1731_six_types_that_differ_in_no_position(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Different types with nothing to check: a `Nat` where an `Int` is
    taken, a `Pos` where an `Int` is."""
    assert _visits(monkeypatch, 6, "Nat", "Int") <= 1_000
    assert _visits(monkeypatch, 6, "Pos", "Int") <= 1_000


def test_the_visits_grow_with_the_types_and_not_with_the_paths(
        monkeypatch: pytest.MonkeyPatch) -> None:
    for source, target in (("Int", "Int"), ("Nat", "Int"), ("Pos", "Int")):
        counts = [_visits(monkeypatch, n, source, target)
                  for n in (3, 4, 5, 6, 7)]
        steps = {b - a for a, b in zip(counts, counts[1:])}
        assert len(steps) == 1, (source, target, counts)


def test_a_differing_tree_with_no_position_builds_nothing(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """`differing_tree` alone, at six types: the tree of a source with no
    `Int` where the target has a `Nat` is not built and thrown away."""
    built = 0
    make = narrowing.Coercion.__init__

    def counted(self: narrowing.Coercion, *args: object, **kw: object) -> None:
        nonlocal built
        built += 1
        assert built <= 100, "the tree is built before it is asked for"
        make(self, *args, **kw)  # type: ignore[arg-type]

    types = _mutual(6)
    with monkeypatch.context() as patch:
        patch.setattr(narrowing.Coercion, "__init__", counted)
        assert narrowing.differing_tree(
            AdtType("A", (NAT,)), AdtType("A", (INT,)),
            types.field_types_at, types.constructors_of) is None
    assert built == 0


class _Counted:
    """A builder over *n* types that name each other, counting the
    constructors it asks for the fields of."""

    def __init__(self, n: int) -> None:
        types = _mutual(n)
        self.asked = 0
        fields = types.field_types_at

        def counted(ctor: str, ty: Type | None) -> tuple[Type, ...] | None:
            self.asked += 1
            return fields(ctor, ty)

        types.field_types_at = counted  # type: ignore[method-assign]
        self.types = types
        self.builder = obligation_table._Builder(types)  # type: ignore[arg-type]

    def listed(self, source: Type, target: Type) -> tuple[int, int]:
        """The rows of an `A<source>` held to an `A<target>`, and what
        listing them asked for."""
        before = self.asked
        rows = list(self.builder._refined_paths(
            AdtType("A", (target,)), AdtType("A", (source,)), ()))
        return len(rows), self.asked - before


def test_a_pair_of_types_is_asked_about_once() -> None:
    """A program passes values of one type many times: each after the first
    is answered from what the first found, wherever in the types it
    starts."""
    counted = _Counted(6)
    assert counted.listed(INT, INT)[1] > 0
    assert counted.listed(INT, INT) == (0, 0)
    assert list(counted.builder._refined_paths(
        AdtType("D", (INT,)), AdtType("D", (INT,)), ())) == []
    assert counted.listed(INT, INT) == (0, 0)


def test_the_work_that_lists_rows_is_bounded_by_the_rows(
        refinements: tuple[Type, Type]) -> None:
    """Where each path does end in a row, a listing asks for a constructor's
    fields at most twice for each row it gives."""
    pos, _big = refinements
    for n in (3, 4, 5):
        rows, asked = _Counted(n).listed(INT, pos)
        assert rows > 20, n
        assert asked <= 2 * rows, (n, rows, asked)


def test_equal_types_are_not_taken_apart() -> None:
    counted = _Counted(6)
    assert narrowing.differing_tree(
        AdtType("A", (INT,)), AdtType("A", (INT,)),
        counted.types.field_types_at, counted.types.constructors_of) is None
    assert counted.asked == 0


# -- the lists ----------------------------------------------------------


class _Types:
    """The two questions a walk asks of a typed program, over data types
    given as ``{type: (parameters, {constructor: fields})}``."""

    def __init__(
        self, data: dict[str, tuple[tuple[str, ...],
                                    dict[str, tuple[Type, ...]]]],
    ) -> None:
        self.data = {"Option": (("T",), {"None": (), "Some": (TypeVar("T"),)}),
                     **data}

    def constructors_of(self, name: str) -> tuple[str, ...]:
        return tuple(self.data[name][1]) if name in self.data else ()

    def field_types_at(self, ctor: str,
                       ty: Type | None) -> tuple[Type, ...] | None:
        base = base_type(ty) if ty is not None else None
        if not isinstance(base, AdtType) or not base.type_args:
            return None
        for params, ctors in self.data.values():
            if ctor in ctors:
                mapping = dict(zip(params, base.type_args))
                return tuple(substitute(f, mapping) for f in ctors[ctor])
        return None


def _mutual(n: int) -> _Types:
    names = "ABCDEFGH"[:n]
    t = TypeVar("T")

    def at(i: int) -> Type:
        return AdtType(names[i % n], (t,))

    return _Types({name: (("T",), {
        f"{name}1": (t, at(i + 1), at(i + 2)),
        f"{name}2": (INT, at(i + 2), at(i + 3)),
        f"{name}3": (at(i + 1), at(i + 3)),
    }) for i, name in enumerate(names)})


def _strip(ty: Type | None) -> Type | None:
    return base_type(ty) if ty is not None else None


def _same(a: Type | None, b: RefinedType) -> bool:
    return (isinstance(a, RefinedType) and a.predicate == b.predicate
            and base_type(a) == base_type(b))


def _below(types: _Types, req: AdtType, sem: Type | None,
           ) -> Iterator[tuple[str, Type, Type | None]]:
    """The positions one level below *req*, with what *sem* has there."""
    have = sem.type_args if isinstance(sem, AdtType) else ()
    steps = {"Tuple": tuple(f"Tuple.{i}" for i in range(len(req.type_args))),
             "Array": ("array element",), "Set": ("set element",),
             "Future": ("future element",),
             "Map": ("map key", "map value")}.get(req.name)
    if steps is not None:
        for i, step in enumerate(steps):
            yield step, req.type_args[i], have[i] if i < len(have) else None
        return
    for ctor in types.constructors_of(req.name):
        source = (types.field_types_at(ctor, sem) or ()
                  if isinstance(sem, AdtType) else ())
        for i, f in enumerate(types.field_types_at(ctor, req) or ()):
            yield f"{ctor}.{i}", f, source[i] if i < len(source) else None


def _every_path(
    types: _Types, req: Type | None, sem: Type | None,
    prefix: tuple[str, ...] = (), seen: frozenset[str] = frozenset(),
    whole: bool = True,
) -> Iterator[tuple[tuple[str, ...], Type]]:
    """The definition of `_refined_paths`: every path that enters no type
    twice.  A type met again is held whole where a second walk from there,
    which stops at a repeated pair of types, finds a difference.  A
    `Future` is not taken apart."""
    if not isinstance(req, AdtType) or req.name == "Future":
        return
    key = repr(req) if whole else f"{req!r} | {sem!r}"
    if key in seen:
        if whole and any(_every_path(types, req, sem, whole=False)):
            yield prefix, req
        return
    for step, f, sf in _below(types, req, sem):
        if isinstance(f, RefinedType) and not _same(sf, f):
            yield (*prefix, step), f
        yield from _every_path(types, _strip(f), _strip(sf), (*prefix, step),
                               seen | {key}, whole)


def _nat_paths(types: _Types, sem: Type, req: Type,
               prefix: tuple[str, ...] = (),
               seen: tuple[tuple[Type, Type], ...] = (),
               whole: bool = True,
               ) -> Iterator[tuple[tuple[str, ...], str]]:
    """The leaves of the differing tree, by every path: a `Nat` whose
    source is an `Int`, and a pair met again that one is reachable from."""
    source = base_type(sem)
    if req == NAT:
        if source == INT:
            yield prefix, "nat"
        return
    if not (isinstance(req, AdtType) and isinstance(source, AdtType)
            and source.name == req.name) or source == req:
        return
    if (source, req) in seen:
        if whole and any(_nat_paths(types, source, req, whole=False)):
            yield prefix, "again"
        return
    for step, f, sf in _below(types, req, source):
        assert sf is not None
        yield from _nat_paths(types, sf, f, (*prefix, step),
                              (*seen, (source, req)), whole)


def _leaves(tree: narrowing.Coercion | None, prefix: tuple[str, ...] = (),
            ) -> Iterator[tuple[tuple[str, ...], str]]:
    if tree is None:
        return
    if tree.kind in ("nat", "again"):
        assert not tree.parts
        yield prefix, tree.kind
        return
    assert tree.parts, "a node with no position below it"
    for ctor, i, child in tree.parts:
        step = (f"{tree.kind} {ctor}" if ctor in ("key", "value")
                else f"{tree.kind} element" if ctor == "" else f"{ctor}.{i}")
        yield from _leaves(child, (*prefix, step))


def _assert_same_lists(types: _Types, sem: Type | None, req: Type) -> int:
    """Both walks give what every path gives, in its order; the number of
    positions they list."""
    builder = obligation_table._Builder(types)  # type: ignore[arg-type]
    want = [(p, repr(t)) for p, t in _every_path(types, req, sem)]
    # Twice from one builder: what the first walk remembers is what the
    # second one reads.
    for _ in range(2):
        got = [(p, repr(t)) for p, t in builder._refined_paths(req, sem, ())]
        assert got == want, (sem, req)
    if sem is None:
        return len(want)
    leaves = list(_leaves(narrowing.differing_tree(
        sem, req, types.field_types_at, types.constructors_of)))
    paths = list(_nat_paths(types, sem, req))
    assert leaves == paths, (sem, req)
    return len(want) + len(paths)


@pytest.fixture(scope="module")
def refinements() -> tuple[Type, Type]:
    """`Pos` and `Big`, as the checker makes them."""
    typed = pipeline.typed(
        "type Pos = { @Int | @Int.0 > 0 };\n"
        "type Big = { @Int | @Int.0 > 9 };\n"
        "public fn f(@Tuple<Pos, Big> -> @Int)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  1\n}\n")
    found = [r.target for r in obligation_table.build(typed).rows
             if isinstance(r.target, RefinedType)]
    pos = next(t for t in found if "0" in repr(t) and "9" not in repr(t))
    big = next(t for t in found if "9" in repr(t))
    return pos, big


def test_a_refinement_at_each_position_of_three_types(
        refinements: tuple[Type, Type]) -> None:
    """Three types of eight fields between them, one of which is the
    parameter: held to a refinement from an `Int`, and to a `Nat` from one.
    Each place lists a position, and each source that states it lists none."""
    pos, big = refinements
    t = TypeVar("T")
    a, b, c = (AdtType(n, (t,)) for n in "ABC")
    shape: list[tuple[str, tuple[Type, ...]]] = [
        ("A1", (b, c)), ("A2", (INT,)), ("B1", (c, a)), ("B2", (INT, b)),
        ("C1", (a,)), ("C2", (b, INT))]
    for ctor, fields in shape:
        for at in range(len(fields) + 1):
            data: dict[str, tuple[tuple[str, ...],
                                  dict[str, tuple[Type, ...]]]] = {
                n: (("T",), {}) for n in "ABC"}
            for name, fs in shape:
                data[name[0]][1][name] = (
                    (*fs[:at], t, *fs[at:]) if name == ctor else fs)
            types = _Types(data)
            for source, target, some in (
                    (INT, pos, True), (big, pos, True), (NAT, pos, True),
                    (INT, NAT, True), (pos, NAT, True),
                    (pos, pos, False), (pos, INT, False), (NAT, INT, False)):
                for name in "ABC":
                    found = _assert_same_lists(
                        types, AdtType(name, (source,)),
                        AdtType(name, (target,)))
                    assert bool(found) is some, (ctor, at, source, target)
                    _assert_same_lists(types, None, AdtType(name, (target,)))


def test_types_that_rotate_their_parameters(
        refinements: tuple[Type, Type]) -> None:
    """`Rot<P0, P1, …>` holds a `Wrap<P1, …, P0>`: the target comes round at
    once and the source only after as many turns as it has parameters, so
    the pair of types, and not the target's, says where a walk may stop."""
    pos, _big = refinements
    for width in (2, 3, 4):
        ps = tuple(f"P{i}" for i in range(width))
        vs = tuple(TypeVar(p) for p in ps)
        types = _Types({
            "Rot": (ps, {"RL": (vs[0], AdtType("Wrap", (*vs[1:], vs[0]))),
                         "RE": ()}),
            "Wrap": (ps, {"W": (AdtType("Rot", vs),)})})
        for good, bad in ((pos, INT), (NAT, INT)):
            for at in range(width):
                source = tuple(bad if i == at else good for i in range(width))
                assert _assert_same_lists(
                    types, AdtType("Rot", source),
                    AdtType("Rot", (good,) * width)) > 0, (width, at)


def test_types_drawn_at_random(refinements: tuple[Type, Type]) -> None:
    """Two or three types of one to three parameters that name each other,
    directly, through a container, and at another instance."""
    pos, big = refinements
    rng = random.Random(1731)
    scalars: tuple[Type, ...] = (INT, NAT, pos, big, BOOL)
    listed = empty = 0
    for _ in range(60):
        names = "ABC"[:rng.choice((2, 3))]
        ps = tuple(f"P{i}" for i in range(rng.choice((1, 1, 2, 3))))
        vs = tuple(TypeVar(p) for p in ps)

        def field(owner: str, depth: int = 0) -> Type:
            r = rng.random()
            if r < 0.45:
                name = rng.choice(names)
                return AdtType(name, vs if name == owner else tuple(
                    rng.choice(vs) if rng.random() < 0.85
                    else rng.choice(scalars[:3]) for _ in vs))
            if r < 0.6 and depth < 2:
                head = rng.choice(
                    ("Option", "Array", "Set", "Future", "Tuple", "Map"))
                return AdtType(head, tuple(
                    field(owner, depth + 1)
                    for _ in range(2 if head in ("Tuple", "Map") else 1)))
            return rng.choice(vs if r < 0.85 else scalars)

        most = 2 if len(names) == 3 else 3
        types = _Types({n: (ps, {
            f"{n}{i}": tuple(field(n) for _ in range(rng.randint(1, most)))
            for i in range(rng.choice((1, 2)))}) for n in names})
        for _ in range(4):
            name = rng.choice(names)
            source, target = (
                AdtType(name, tuple(rng.choice(scalars[:4]) for _ in ps))
                for _ in range(2))
            found = _assert_same_lists(types, source, target)
            _assert_same_lists(types, None, target)
            listed += found > 0
            empty += found == 0
    assert listed >= 40 and empty >= 40, (listed, empty)
