"""The class instrument for #1883: a data-type measure is ranked without
walking the whole structure at every hop.

Spec §5.6.1 enforces a `decreases` clause at run time.  An ADT component is
ordered by its structural size: one per constructor, summed over every field
whose type is itself a data type.  Code generation used to compute that size
afresh each time the measure was evaluated, twice per self-tail hop (at the
call site and again at the callee's entry), with a helper that recursed once
per field.  A tail loop over an n-element list visited about n² nodes, and the
guard's own walk exhausted the call stack at 32,750 elements while the loop
ran at constant depth.

The fix (`vera/codegen/contracts.py`, `_dec_rank_helper`) keeps an ADT
component's baseline as the previous activation's pointer and ranks a hop by
comparing the two values: the same pointer is equal, a new value found a few
levels below the old one through fields is smaller, and anything else is
ranked by size, the walk that counts the old value looking for the new one at
every depth on the way (a find is smaller too), with every walk iterative (an
explicit stack above `$heap_ptr`).  The baseline's size, once worked out, is kept beside it, and a
self-tail hop's callee skips an entry comparison the call site's check and
transitivity already settle.

The class is every recursion a data-type measure guards, crossed with the
shape of the measure and the size of the structure.  Its axes, from the code
that decides it: the measure's shape (a list, whose one recursive field makes
every hop one level deep; a binary tree, whose search meets a sibling first; a
lexicographic tuple with a data-type component, whose hops alternate between
the same pointer and a field), the recursion's shape (a self-tail call, checked
at the call site; a non-tail call, checked at the callee's entry; a mutual
cycle, whose tail calls lower to plain calls and are checked at entry two
levels down), and the size (1,000, 32,000 and 100,000).  Each cell asserts the
result, and the work: the nodes the guard's walks visit, counted by an
instrumented build of the same module, held to a bound linear in n.  A tail
loop runs at every size.  A non-tail or mutual loop is bounded by a stack by
itself: at a size where it stops, the cell asserts that it stopped on a
stack's own bound (the native stack, or the GC shadow stack's capacity guard,
which the instrumented build marks), in the loop's own frame, and that the
control, the same loop measured by an `Int` fuel it carries, whose guard
walks and roots nothing, stops on the same bound at the same largest size.

What must not move is what the guard refuses.  The differential below runs a
generated set of single hops (the same value, an equal copy, a field and a
field's field to past the search depth, an unrelated smaller, equal and larger
value, a value holding the old one, a lexicographic tie broken either way, and
the hop that a cached baseline size decides) through a self-tail call, a
non-tail call, a mutual cycle, a non-tail call followed by a tail call, and two
calls against one baseline, and compares each run's verdict with the one the
structural sizes give, computed here from the values the program builds and
never from the compiler under test.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass

import pytest
import wasmtime

from tests import pipeline
from tests.codegen_helpers import _compile_ok, exceptions_engine
from tests.codegen_helpers import skip_map_inserts  # noqa: F401  (the fixture)
from vera.codegen.api import CompileResult

pytestmark = pytest.mark.matrix(decides=["vera/codegen/contracts.py"])


# =====================================================================
# Programs
# =====================================================================

_CLAUSES = "  requires(true)\n  ensures(true)\n"


def _fn(signature: str, measure: str, body: str, vis: str = "private") -> str:
    return (f"{vis} fn {signature}\n{_CLAUSES}  decreases({measure})\n"
            f"  effects(pure)\n{{\n{body}\n}}\n")


_LST = """\
private data Lst {
  Nil,
  Cons(Nat, Lst)
}

""" + _fn("build(@Nat, @Lst -> @Lst)", "@Nat.0", """\
  if @Nat.0 == 0 then {
    @Lst.0
  } else {
    build(@Nat.0 - 1, Cons(@Nat.0, @Lst.0))
  }""") + "\n" + _fn("drop(@Nat, @Lst -> @Lst)", "@Nat.0", """\
  if @Nat.0 == 0 then {
    @Lst.0
  } else {
    match @Lst.0 {
      Nil -> Nil,
      Cons(@Nat, @Lst) -> drop(@Nat.1 - 1, @Lst.0)
    }
  }""") + "\n"

_TREE = """\
private data Tree {
  Leaf,
  Node(Tree, Nat, Tree)
}

""" + _fn("spine(@Nat, @Tree -> @Tree)", "@Nat.0", """\
  if @Nat.0 == 0 then {
    @Tree.0
  } else {
    spine(@Nat.0 - 1, Node(Leaf, @Nat.0, @Tree.0))
  }""") + "\n"


def _main(body: str) -> str:
    return ("public fn main(@Nat -> @Nat)\n" + _CLAUSES
            + f"  effects(pure)\n{{\n{body}\n}}\n")


# --- the instrument's loops: shape x recursion ------------------------

#: The loop each (shape, recursion) cell runs, measured by the data type,
#: and the result it returns at size n.
_LOOPS: dict[tuple[str, str], tuple[str, str, Callable[[int], int]]] = {
    ("list", "tail"): (_LST + _fn("walk(@Lst, @Nat -> @Nat)", "@Lst.0", """\
  match @Lst.0 {
    Nil -> @Nat.0,
    Cons(@Nat, @Lst) -> walk(@Lst.0, @Nat.1 + 1)
  }"""), "walk(build(@Nat.0, Nil), 0)", lambda n: n),
    ("list", "non-tail"): (_LST + _fn("walk(@Lst -> @Nat)", "@Lst.0", """\
  match @Lst.0 {
    Nil -> 0,
    Cons(@Nat, @Lst) -> 1 + walk(@Lst.0)
  }"""), "walk(build(@Nat.0, Nil))", lambda n: n),
    ("list", "mutual"): (_LST + _fn("walk(@Lst, @Nat -> @Nat)", "@Lst.0", """\
  match @Lst.0 {
    Nil -> @Nat.0,
    Cons(@Nat, @Lst) -> step(@Lst.0, @Nat.1 + 1)
  }""") + "\n" + _fn("step(@Lst, @Nat -> @Nat)", "@Lst.0", """\
  match @Lst.0 {
    Nil -> @Nat.0,
    Cons(@Nat, @Lst) -> walk(@Lst.0, @Nat.1 + 1)
  }"""), "walk(build(@Nat.0, Nil), 0)", lambda n: n),
    ("tree", "tail"): (_TREE + _fn("walk(@Tree, @Nat -> @Nat)", "@Tree.0", """\
  match @Tree.0 {
    Leaf -> @Nat.0,
    Node(@Tree, @Nat, @Tree) -> walk(@Tree.0, @Nat.1 + 1)
  }"""), "walk(spine(@Nat.0, Leaf), 0)", lambda n: n),
    ("tree", "non-tail"): (_TREE + _fn("walk(@Tree -> @Nat)", "@Tree.0", """\
  match @Tree.0 {
    Leaf -> 0,
    Node(@Tree, @Nat, @Tree) -> walk(@Tree.1) + 1 + walk(@Tree.0)
  }"""), "walk(spine(@Nat.0, Leaf))", lambda n: n),
    ("tree", "mutual"): (_TREE + _fn("walk(@Tree, @Nat -> @Nat)", "@Tree.0", """\
  match @Tree.0 {
    Leaf -> @Nat.0,
    Node(@Tree, @Nat, @Tree) -> step(@Tree.0, @Nat.1 + 1)
  }""") + "\n" + _fn("step(@Tree, @Nat -> @Nat)", "@Tree.0", """\
  match @Tree.0 {
    Leaf -> @Nat.0,
    Node(@Tree, @Nat, @Tree) -> walk(@Tree.0, @Nat.1 + 1)
  }"""), "walk(spine(@Nat.0, Leaf), 0)", lambda n: n),
    # Two hops on the same list (the `Nat` deciding), then one to its tail.
    ("tuple", "tail"): (_LST + _fn(
        "walk(@Lst, @Nat, @Nat -> @Nat)", "@Lst.0, @Nat.1", """\
  if @Nat.1 > 0 then {
    walk(@Lst.0, @Nat.1 - 1, @Nat.0 + 1)
  } else {
    match @Lst.0 {
      Nil -> @Nat.0,
      Cons(@Nat, @Lst) -> walk(@Lst.0, 2, @Nat.1 + 1)
    }
  }"""), "walk(build(@Nat.0, Nil), 0, 0)", lambda n: 3 * n),
    ("tuple", "non-tail"): (_LST + _fn(
        "walk(@Lst, @Nat -> @Nat)", "@Lst.0, @Nat.0", """\
  if @Nat.0 > 0 then {
    1 + walk(@Lst.0, @Nat.0 - 1)
  } else {
    match @Lst.0 {
      Nil -> 0,
      Cons(@Nat, @Lst) -> 1 + walk(@Lst.0, 2)
    }
  }"""), "walk(build(@Nat.0, Nil), 0)", lambda n: 3 * n),
    ("tuple", "mutual"): (_LST + _fn(
        "walk(@Lst, @Nat, @Nat -> @Nat)", "@Lst.0, @Nat.1", """\
  if @Nat.1 > 0 then {
    step(@Lst.0, @Nat.1 - 1, @Nat.0 + 1)
  } else {
    match @Lst.0 {
      Nil -> @Nat.0,
      Cons(@Nat, @Lst) -> step(@Lst.0, 2, @Nat.1 + 1)
    }
  }""") + "\n" + _fn("step(@Lst, @Nat, @Nat -> @Nat)", "@Lst.0, @Nat.1", """\
  if @Nat.1 > 0 then {
    walk(@Lst.0, @Nat.1 - 1, @Nat.0 + 1)
  } else {
    match @Lst.0 {
      Nil -> @Nat.0,
      Cons(@Nat, @Lst) -> walk(@Lst.0, 2, @Nat.1 + 1)
    }
  }"""), "walk(build(@Nat.0, Nil), 0, 0)", lambda n: 3 * n),
}


def _loop_source(shape: str, recursion: str) -> str:
    decls, call, _ = _LOOPS[(shape, recursion)]
    return decls + "\n" + _main(f"  {call}")


def _scalar_twin(shape: str, recursion: str) -> str:
    """The same loop measured by an `Int` fuel it carries as its first
    parameter instead: the control, whose guard compares two integers and
    roots nothing.  The loops bind no other `Int`, so the fuel is `@Int.0`
    wherever it is read, and every other slot keeps its index."""
    decls, call, _ = _LOOPS[(shape, recursion)]
    prefix = _LST if shape in ("list", "tuple") else _TREE
    assert decls.startswith(prefix) and "@Int" not in decls
    loop = decls[len(prefix):]
    loop = re.sub(r"decreases\([^\n]*\)", "decreases(@Int.0)", loop)
    loop = re.sub(r"fn (walk|step)\(", r"fn \1(@Int, ", loop)
    loop = re.sub(r"(?<!fn )\b(walk|step)\(", r"\1(@Int.0 - 1, ", loop)
    start = re.sub(r"^walk\(", "walk(@Nat.0 * 4 + 5, ", call)
    return prefix + loop + "\n" + _main(f"  {start}")


_limits: dict[str, int] = {}


def _limit(source: str) -> int:
    """The largest size up to 32,000 at which the loop returns."""
    if source not in _limits:
        result = _compiled_once(source)
        lo, hi = 0, 32_000
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if _run_counted(result, mid).value is not None:
                lo = mid
            else:
                hi = mid - 1
        _limits[source] = lo
    return _limits[source]


# =====================================================================
# The instrumented build: count the nodes the guard visits
# =====================================================================

_VISIT_MARK = ";; dec-visit: one node counted"
#: The GC shadow stack's capacity guard, which every root push runs, ends
#: in a bare `unreachable`.  The instrumented build raises `$shadow_full`
#: before it, so a trap is read as that bound only where the guard fired.
_SHADOW_GUARD = re.compile(
    r"(global\.get \$gc_stack_limit\n\s*i32\.gt_u\n\s*if\n\s*)unreachable")
_SHADOW_MARK = "i32.const 1 global.set $shadow_full"
_COUNT = ("global.get $dec_visits i64.const 1 i64.add "
          "global.set $dec_visits")


def _instrument(wat: str) -> str:
    """The same module, counting each node a rank walk visits in an
    exported `dec_visits` global.

    The walk marks the point where it takes a node off its stack.  A
    module from before #1883 has no mark: its `$dec_size_<T>` visited one
    node per call, so the count goes at the top of each such function,
    which keeps the instrument able to show the old cost."""
    if _VISIT_MARK in wat:
        out = wat.replace(_VISIT_MARK, _COUNT)
    else:
        out = re.sub(r"(\(func \$dec_size_\S+ \(param \$p i32\) "
                     r"\(result i64\)\n(?:\s*\(local [^\n]*\n)*)",
                     lambda m: m.group(1) + "    " + _COUNT + "\n", wat)
    out = _SHADOW_GUARD.sub(r"\g<1>" + _SHADOW_MARK + " unreachable", out)
    first_global = out.index("  (global ")
    return (out[:first_global]
            + '  (global $dec_visits (export "dec_visits") (mut i64) '
            "(i64.const 0))\n"
            + '  (global $shadow_full (export "shadow_full") (mut i32) '
            "(i32.const 0))\n" + out[first_global:])


@dataclass(frozen=True)
class _Run:
    value: int | None
    trap: str | None
    visits: int | None
    #: The functions on the trap's trace, innermost first.
    frames: tuple[str, ...] = ()


def _run_counted(result: CompileResult, n: int) -> _Run:
    """Run `main(n)` on the instrumented module; the value or the trap,
    and the nodes the guard's walks visited.

    The loops are pure: the only imports are the two signals, which are
    followed by `unreachable`, so a stub that returns is enough."""
    engine = exceptions_engine()
    store = wasmtime.Store(engine)
    module = wasmtime.Module(engine, _instrument(result.wat))
    linker = wasmtime.Linker(engine)
    signalled: list[str] = []
    for imp in module.imports:
        ty = imp.type
        assert isinstance(ty, wasmtime.FuncType), imp.name
        name = imp.name or ""
        linker.define_func(
            imp.module, name, ty,
            lambda *_args, _name=name: signalled.append(_name))
    instance = linker.instantiate(store, module)
    exports = instance.exports(store)
    main = exports["main"]
    visits = exports["dec_visits"]
    assert isinstance(main, wasmtime.Func)
    assert isinstance(visits, wasmtime.Global)
    full = exports["shadow_full"]
    assert isinstance(full, wasmtime.Global)
    try:
        value = main(store, n)
    except wasmtime.Trap as exc:
        frames = tuple(frame.func_name or "" for frame in exc.frames or ())
        if exc.trap_code == wasmtime.TrapCode.STACK_OVERFLOW:
            return _Run(None, "stack_exhausted", None, frames)
        if signalled:
            return _Run(None, signalled[-1], None, frames)
        if (exc.trap_code == wasmtime.TrapCode.UNREACHABLE
                and full.value(store) == 1):
            return _Run(None, "shadow_stack_exhausted", None, frames)
        # Any other trap keeps its own code, which no cell accepts.
        return _Run(None, f"trap:{exc.trap_code}", None, frames)
    count = visits.value(store)
    assert isinstance(value, int) and isinstance(count, int)
    return _Run(value, None, count)


_compiled: dict[str, CompileResult] = {}


def _compiled_once(source: str) -> CompileResult:
    if source not in _compiled:
        _compiled[source] = _compile_ok(source)
    return _compiled[source]


# =====================================================================
# The reported instance
# =====================================================================

#: The issue's reproduction, verbatim: a proved tail loop over a list.
_REPRO = _LST.split("\n\nprivate fn drop", 1)[0] + "\n\n" + _fn(
    "len(@Lst, @Nat -> @Nat)", "@Lst.0", """\
  match @Lst.0 {
    Nil -> @Nat.0,
    Cons(@Nat, @Lst) -> len(@Lst.0, @Nat.1 + 1)
  }""") + "\n" + _main("  len(build(@Nat.0, Nil), 0)")


def test_repro_1883_the_issue_program_counts_past_the_old_limit() -> None:
    """At 32,751 elements the guard's own walk exhausted the call stack
    (`in dec_size_Lst` repeated); 32,750 took seven seconds.  Both sizes
    the brief names, and the next order of magnitude, return the count."""
    result = _compiled_once(_REPRO)
    for n in (32_750, 32_751, 100_000):
        ran = pipeline.run(result, "main", [n], capture_stderr=False)
        assert ran.execution.value == n


def test_repro_1883_a_tail_hop_visits_one_node() -> None:
    """The work, not the time: the issue's loop over 32,000 elements makes
    32,000 hops, and the guard visits one node per hop (the old value, whose
    field is the new one).  Before #1883 it visited about n²."""
    ran = _run_counted(_compiled_once(_REPRO), 32_000)
    assert ran.value == 32_000
    assert ran.visits is not None and ran.visits <= 32_000 + 1, ran


def test_repro_1883_a_non_decreasing_hop_still_traps() -> None:
    """The guard still refuses: the #1172 program, whose tail call hands
    its arguments back swapped, traps with the termination message."""
    source = _LST + _fn("spin(@Lst, @Lst -> @Nat)", "@Lst.1", """\
  spin(@Lst.0, @Lst.1)""") + "\n" + _main(
        "  spin(build(@Nat.0, Nil), build(@Nat.0, Nil))")
    assert _verdict(_compiled_once(source), 5, "spin") == "refused"


# =====================================================================
# The instrument: shape x recursion x size
# =====================================================================

_SIZES = (1_000, 32_000, 100_000)

#: The most nodes the guard may visit per element.  Measured after #1883:
#: one per hop for a self-tail or non-tail loop (the new value is a field
#: of the old), two for a tree's non-tail walk (its left subtree is a hop
#: too), and up to five for a mutual cycle, whose entry check meets a value
#: two levels down (the search counts the first level again).  Before
#: #1883 a loop over 1,000 elements visited about half a million.
_VISITS_PER_ELEMENT = 6


@pytest.mark.parametrize("size", _SIZES)
@pytest.mark.parametrize("recursion", ("tail", "non-tail", "mutual"))
@pytest.mark.parametrize("shape", ("list", "tree", "tuple"))
def test_the_guard_ranks_in_linear_work_at_constant_depth(
        shape: str, recursion: str, size: int) -> None:
    """A self-tail loop returns its result at every size, in work linear in
    the size.  A non-tail or mutual loop holds a frame (and its GC roots)
    per element, so a stack bounds it whatever the measure.  Where one
    stops, it stops on a stack's own bound, in the loop's own frame, and
    the control, the same loop measured by an `Int` it carries, stops too,
    at the same largest size: the guard over the data type costs the loop
    no depth.  Measured: 2,047 elements for the list loops, 1,365 for the
    tree, 1,023 for the tuple, the same before #1883."""
    _decls, _call, expect = _LOOPS[(shape, recursion)]
    source = _loop_source(shape, recursion)
    ran = _run_counted(_compiled_once(source), size)
    if ran.value is None:
        assert recursion != "tail", (
            f"a self-tail loop trapped at {size}: {ran}")
        assert size > 1_000, f"stopped below the loop's own limit: {ran}"
        assert ran.trap in ("stack_exhausted", "shadow_stack_exhausted"), ran
        assert ran.frames, ran
        assert not ran.frames[0].startswith("dec_"), (
            f"the guard, not the loop, stopped at {size}: {ran.frames[:3]}")
        assert ran.frames[0] in (":walk", ":step"), ran.frames[:3]
        control = _scalar_twin(shape, recursion)
        twin = _run_counted(_compiled_once(control), size)
        assert twin.value is None and twin.trap == ran.trap, (ran, twin)
        assert _limit(source) == _limit(control)
        return
    assert ran.value == expect(size)
    assert ran.visits is not None
    assert ran.visits <= _VISITS_PER_ELEMENT * size, (
        f"{ran.visits} nodes visited for {size} elements")


# =====================================================================
# The differential: the guard refuses exactly what the sizes refuse
# =====================================================================

_ROSE = """\
private data Rose {
  R(Nat, Forest)
}

private data Forest {
  FNil,
  FCons(Rose, Forest)
}

""" + _fn("fan(@Nat, @Forest -> @Forest)", "@Nat.0", """\
  if @Nat.0 == 0 then {
    @Forest.0
  } else {
    fan(@Nat.0 - 1, FCons(R(@Nat.0, FNil), @Forest.0))
  }""") + "\n" + _fn("kid(@Nat, @Forest -> @Rose)", "@Nat.0", """\
  match @Forest.0 {
    FNil -> R(0, FNil),
    FCons(@Rose, @Forest) -> if @Nat.0 == 0 then {
      @Rose.0
    } else {
      kid(@Nat.0 - 1, @Forest.0)
    }
  }""") + """
private fn kids(@Rose -> @Forest)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Rose.0 {
    R(@Nat, @Forest) -> @Forest.0
  }
}
"""

_FULL = _TREE + _fn("full(@Nat -> @Tree)", "@Nat.0", """\
  if @Nat.0 == 0 then {
    Leaf
  } else {
    Node(full(@Nat.0 - 1), @Nat.0, full(@Nat.0 - 1))
  }""") + "".join(f"""
private fn {side}(@Tree -> @Tree)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match @Tree.0 {{
    Leaf -> Leaf,
    Node(@Tree, @Nat, @Tree) -> @Tree.{slot}
  }}
}}
""" for side, slot in (("lt", 1), ("rt", 0)))


def _list_size(n: int) -> int:
    """`build(n, Nil)`: n `Cons` and the `Nil`."""
    return n + 1


def _full_size(h: int) -> int:
    """`full(h)`: a `Node` over two `full(h - 1)`, `Leaf` at the bottom."""
    return 1 if h == 0 else 1 + 2 * _full_size(h - 1)


def _rose_size(children: int) -> int:
    """`R(0, fan(c, FNil))`: the root, c `FCons`, the `FNil`, and c leaf
    roses `R(i, FNil)` of two nodes each."""
    return 1 + children + 1 + 2 * children


#: Each family: its data and helpers, the measure's type, the base value
#: `A` main binds, its size, and the hops: a name, the new value as an
#: expression over `A` (`@T.0` in main), and that value's size.
_A_LIST = _list_size(30)
_A_TREE = _full_size(5)
_A_ROSE = _rose_size(8)

_LIST_HOPS: tuple[tuple[str, str, int], ...] = (
    ("same", "@Lst.0", _A_LIST),
    ("equal_copy", "build(30, Nil)", _list_size(30)),
    ("field", "drop(1, @Lst.0)", _A_LIST - 1),
    ("depth2", "drop(2, @Lst.0)", _A_LIST - 2),
    ("depth4", "drop(4, @Lst.0)", _A_LIST - 4),
    ("depth5", "drop(5, @Lst.0)", _A_LIST - 5),
    ("depth9", "drop(9, @Lst.0)", _A_LIST - 9),
    ("bottom", "drop(30, @Lst.0)", 1),
    ("unrelated_smaller", "build(29, Nil)", _list_size(29)),
    ("unrelated_larger", "build(31, Nil)", _list_size(31)),
    ("holds_old", "Cons(0, @Lst.0)", _A_LIST + 1),
    ("holds_field", "Cons(0, drop(1, @Lst.0))", _A_LIST),
    ("holds_depth2", "Cons(0, drop(2, @Lst.0))", _A_LIST - 1),
    ("grown_field", "build(3, drop(1, @Lst.0))", _A_LIST - 1 + 3),
)

_TREE_HOPS: tuple[tuple[str, str, int], ...] = (
    ("same", "@Tree.0", _A_TREE),
    ("equal_copy", "full(5)", _full_size(5)),
    ("left", "lt(@Tree.0)", _full_size(4)),
    ("right", "rt(@Tree.0)", _full_size(4)),
    ("depth2", "rt(lt(@Tree.0))", _full_size(3)),
    ("depth3", "lt(rt(rt(@Tree.0)))", _full_size(2)),
    ("depth5", "lt(lt(rt(lt(lt(@Tree.0)))))", _full_size(0)),
    ("unrelated_smaller", "full(4)", _full_size(4)),
    ("unrelated_larger", "full(6)", _full_size(6)),
    ("holds_old", "Node(@Tree.0, 0, Leaf)", 1 + _A_TREE + 1),
    ("holds_left", "Node(lt(@Tree.0), 0, Leaf)", 1 + _full_size(4) + 1),
    ("holds_both", "Node(lt(@Tree.0), 0, rt(@Tree.0))", _A_TREE),
    ("holds_depth2", "Node(Leaf, 0, rt(rt(@Tree.0)))",
     1 + 1 + _full_size(3)),
)

_ROSE_HOPS: tuple[tuple[str, str, int], ...] = (
    ("same", "@Rose.0", _A_ROSE),
    ("equal_copy", "R(0, fan(8, FNil))", _rose_size(8)),
    *((f"child{k}_depth{k + 2}", f"kid({k}, kids(@Rose.0))", 2)
      for k in (0, 1, 2, 3, 7)),
    ("unrelated_smaller", "R(0, fan(7, FNil))", _rose_size(7)),
    ("unrelated_larger", "R(0, fan(9, FNil))", _rose_size(9)),
    ("holds_old", "R(0, FCons(@Rose.0, FNil))", 1 + 1 + _A_ROSE + 1),
    ("holds_forest", "R(1, kids(@Rose.0))", _A_ROSE),
    ("holds_child", "R(0, FCons(kid(0, kids(@Rose.0)), FNil))", 1 + 1 + 2 + 1),
)

_FAMILIES: dict[str, tuple[str, str, str, int,
                           tuple[tuple[str, str, int], ...]]] = {
    "list": (_LST, "Lst", "build(30, Nil)", _A_LIST, _LIST_HOPS),
    "tree": (_FULL, "Tree", "full(5)", _A_TREE, _TREE_HOPS),
    "rose": (_ROSE, "Rose", "R(0, fan(8, FNil))", _A_ROSE, _ROSE_HOPS),
}

#: (i, j) for the lexicographic families: the `Nat` component falls,
#: ties, or rises.
_NATS = {"falls": (5, 4), "ties": (5, 5), "rises": (5, 6)}


def _hop_fn(name: str, ty: str, recursion: str, lex: str | None) -> str:
    """`hop(a, b[, i, j], flag)`: measured by `a` (and `i`), it calls
    itself once on `(b, b[, j, j], 0)` and returns 7 from there.

    *recursion* places that call: in tail position, under `1 +`, or
    through `mid`, which carries the same measure and passes the call
    on (a mutual cycle, whose tail calls lower to plain calls)."""
    if lex is None:
        sig = f"{name}(@{ty}, @{ty}, @Nat -> @Nat)"
        measure = f"@{ty}.1"
        args = f"@{ty}.0, @{ty}.0, 0"
        through = f"@{ty}.1, @{ty}.0, @Nat.0"
    else:
        sig = f"{name}(@{ty}, @{ty}, @Nat, @Nat, @Nat -> @Nat)"
        measure = (f"@{ty}.1, @Nat.2" if lex == "adt_first"
                   else f"@Nat.2, @{ty}.1")
        args = f"@{ty}.0, @{ty}.0, @Nat.1, @Nat.1, 0"
        through = f"@{ty}.1, @{ty}.0, @Nat.2, @Nat.1, @Nat.0"
    if name == "mid":
        return _fn(sig, measure, f"  hop({through})")
    call = {"tail": f"hop({args})", "non-tail": f"1 + hop({args})",
            "mutual": f"mid({args})"}[recursion]
    hop = _fn(sig, measure, f"""\
  if @Nat.0 == 0 then {{
    7
  }} else {{
    {call}
  }}""")
    if recursion == "mutual":
        hop += "\n" + _hop_fn("mid", ty, recursion, lex)
    return hop


def _selector(cases: list[str]) -> str:
    """`if sel == 0 then {case 0} else { if sel == 1 ... }`."""
    body = cases[-1]
    for k in range(len(cases) - 2, -1, -1):
        body = (f"if @Nat.0 == {k} then {{\n    {cases[k]}\n  }} "
                f"else {{\n    {body}\n  }}")
    return body


@dataclass(frozen=True)
class _Cell:
    name: str
    call: str
    passes: bool


def _family_cells(family: str, lex: str | None) -> list[_Cell]:
    _decls, ty, _base, size_a, hops = _FAMILIES[family]
    cells: list[_Cell] = []
    for hop_name, expr, size_b in hops:
        if lex is None:
            cells.append(_Cell(hop_name, f"hop(@{ty}.0, {expr}, 1)",
                               size_b < size_a))
            continue
        for nat_name, (i, j) in _NATS.items():
            if lex == "adt_first":
                passes = size_b < size_a or (size_b == size_a and j < i)
            else:
                passes = j < i or (j == i and size_b < size_a)
            cells.append(_Cell(f"{hop_name}/{nat_name}",
                               f"hop(@{ty}.0, {expr}, {i}, {j}, 1)", passes))
    return cells


def _family_source(family: str, recursion: str, lex: str | None) -> str:
    decls, ty, base, _size_a, _hops = _FAMILIES[family]
    cells = _family_cells(family, lex)
    return (decls + "\n" + _hop_fn("hop", ty, recursion, lex) + "\n"
            + _main(f"  let @{ty} = {base};\n  "
                    + _selector([c.call for c in cells])))


def _verdict(result: CompileResult, sel: int, fn: str) -> int | str:
    """The value `main(sel)` returns, or `"refused"` for the guard's trap
    (its kind and message checked here, so any other trap fails)."""
    ran = pipeline.run(result, "main", [sel], capture_stderr=False)
    if ran.trap is not None:
        assert ran.trap.kind == "contract_violation", ran.trap
        assert f"decreases() measure in '{fn}' failed to decrease" in str(
            ran.trap), ran.trap
        return "refused"
    value = ran.execution.value
    assert isinstance(value, int)
    return value


_SINGLE = [(family, recursion, None)
           for family in _FAMILIES
           for recursion in ("tail", "non-tail", "mutual")]
_LEX = [("list", recursion, lex)
        for lex in ("adt_first", "nat_first")
        for recursion in ("tail", "non-tail", "mutual")]


@pytest.mark.parametrize(
    "family, recursion, lex", _SINGLE + _LEX,
    ids=[f"{f}-{r}-{x or 'single'}" for f, r, x in _SINGLE + _LEX])
def test_the_guard_refuses_exactly_what_the_sizes_refuse(
        family: str, recursion: str, lex: str | None) -> None:
    """One hop per selector, from `A` to a new value: the run returns
    (7 for a tail or mutual hop, 8 under `1 +`) exactly when the
    structural sizes, worked out above, rank the new measure strictly
    below the old one lexicographically, and otherwise traps with the
    guard's kind and message.  The family holds both verdicts, so the
    cell cannot pass on a guard that always refuses or never does."""
    cells = _family_cells(family, lex)
    assert {c.passes for c in cells} == {True, False}
    result = _compiled_once(_family_source(family, recursion, lex))
    returned = 8 if recursion == "non-tail" else 7
    got = {c.name: _verdict(result, sel, "hop")
           for sel, c in enumerate(cells)}
    want = {c.name: (returned if c.passes else "refused") for c in cells}
    assert got == want


#: Two hops from `A`: the first to `b`, the second to `c`.  "nested"
#: makes the second from `b` itself by a tail call, inside the non-tail
#: activation of `b` (the callee's entry is the one #1883 skips, which
#: transitivity settles); "twice" makes both from `A`, one after the
#: other, so the second is ranked against the size the first worked out
#: and kept.  Each: (name, b, size of b, c, size of c).
_PAIRS: tuple[tuple[str, str, int, str, int], ...] = (
    ("field_then_field", "drop(1, @Lst.0)", _A_LIST - 1,
     "drop(2, @Lst.0)", _A_LIST - 2),
    ("field_then_same", "drop(1, @Lst.0)", _A_LIST - 1,
     "drop(1, @Lst.0)", _A_LIST - 1),
    ("field_then_old", "drop(1, @Lst.0)", _A_LIST - 1, "@Lst.0", _A_LIST),
    ("field_then_deep", "drop(1, @Lst.0)", _A_LIST - 1,
     "drop(9, @Lst.0)", _A_LIST - 9),
    ("field_then_holds_field", "drop(1, @Lst.0)", _A_LIST - 1,
     "Cons(0, drop(1, @Lst.0))", _A_LIST),
    ("smaller_then_copy", "build(29, Nil)", _list_size(29),
     "build(30, Nil)", _list_size(30)),
    ("smaller_then_equal", "build(29, Nil)", _list_size(29),
     "build(29, Nil)", _list_size(29)),
    ("smaller_then_smaller", "build(29, Nil)", _list_size(29),
     "build(28, Nil)", _list_size(28)),
    ("smaller_then_deep", "build(29, Nil)", _list_size(29),
     "drop(9, @Lst.0)", _A_LIST - 9),
    ("smaller_then_larger", "build(29, Nil)", _list_size(29),
     "build(31, Nil)", _list_size(31)),
    ("smaller_then_holds_depth2", "build(29, Nil)", _list_size(29),
     "Cons(0, drop(2, @Lst.0))", _A_LIST - 1),
    ("deep_then_old", "drop(9, @Lst.0)", _A_LIST - 9, "@Lst.0", _A_LIST),
    ("copy_then_field", "build(30, Nil)", _list_size(30),
     "drop(1, @Lst.0)", _A_LIST - 1),
)


def _pair_source(shape: str) -> str:
    """`hop(a, b, c, flag)`, measured by `a`.  Nested: flag 2 calls
    `1 + hop(b, c, c, 1)`, which tail-calls `hop(c, c, c, 0)`.  Twice:
    flag 1 calls `hop(b, b, b, 0) + hop(c, c, c, 0)`."""
    if shape == "nested":
        body = """\
  if @Nat.0 == 0 then {
    7
  } else {
    if @Nat.0 == 1 then {
      hop(@Lst.0, @Lst.0, @Lst.0, 0)
    } else {
      1 + hop(@Lst.1, @Lst.0, @Lst.0, 1)
    }
  }"""
        flag = 2
    else:
        body = """\
  if @Nat.0 == 0 then {
    7
  } else {
    hop(@Lst.1, @Lst.1, @Lst.1, 0) + hop(@Lst.0, @Lst.0, @Lst.0, 0)
  }"""
        flag = 1
    hop = _fn("hop(@Lst, @Lst, @Lst, @Nat -> @Nat)", "@Lst.2", body)
    return (_LST + "\n" + hop + "\n" + _main(
        "  let @Lst = build(30, Nil);\n  " + _selector(
            [f"hop(@Lst.0, {b}, {c}, {flag})"
             for _n, b, _sb, c, _sc in _PAIRS])))


@pytest.mark.parametrize("shape", ("nested", "twice"))
def test_two_hops_refuse_exactly_what_the_sizes_refuse(shape: str) -> None:
    """The two hops the single-hop cells cannot reach: a tail hop whose
    callee skips its entry comparison, and a hop ranked against a cached
    baseline size.  Each returns (8 nested, 14 twice) exactly when both
    of its hops decrease by size, and otherwise traps with the guard's
    kind and message."""
    if shape == "nested":
        want = {n: (8 if sb < _A_LIST and sc < sb else "refused")
                for n, _b, sb, _c, sc in _PAIRS}
    else:
        want = {n: (14 if sb < _A_LIST and sc < _A_LIST else "refused")
                for n, _b, sb, _c, sc in _PAIRS}
    assert set(want.values()) >= {"refused"} and len(set(want.values())) == 2
    result = _compiled_once(_pair_source(shape))
    got = {name: _verdict(result, sel, "hop")
           for sel, (name, *_rest) in enumerate(_PAIRS)}
    assert got == want


def test_repro_1883_a_second_hop_against_one_baseline_sizes_it_once() -> None:
    """The cached size, by its cost: two calls from `A` (31 nodes) to two
    unrelated smaller lists (30 and 29 nodes), one after the other.  Each
    hop searches four levels of `A` first (a search d levels deep visits
    `A` and the d nodes below it: 2 + 3 + 4 + 5); the first then counts
    `A` whole and sizes its list; the second reads `A`'s size from the
    baseline the first call left and sizes its own list alone.  With the
    cache lost (a compare that ignores the size it is handed) `A` is
    counted again: 149 nodes, not 118."""
    sel = [name for name, *_ in _PAIRS].index("smaller_then_smaller")
    ran = _run_counted(_compiled_once(_pair_source("twice")), sel)
    assert ran.value == 14
    search = 2 + 3 + 4 + 5
    assert ran.visits == 2 * search + _A_LIST + _list_size(29) + _list_size(
        28), ran


def test_repro_1883_a_hop_below_the_search_depth_is_linear() -> None:
    """A loop whose every hop moves five elements down the list, a level
    past the search: the walk that counts the old list finds the new one
    five nodes in and stops, so the work stays linear.  Before the walk
    looked for it, each hop counted both lists, about n² / 5 in all."""
    source = _LST + _fn("walk(@Lst, @Nat -> @Nat)", "@Lst.0", """\
  match @Lst.0 {
    Nil -> @Nat.0,
    Cons(@Nat, @Lst) -> walk(drop(4, @Lst.0), @Nat.1 + 1)
  }""") + "\n" + _main("  walk(build(@Nat.0, Nil), 0)")
    ran = _run_counted(_compiled_once(source), 8_000)
    assert ran.value == 1_600
    assert ran.visits is not None and ran.visits <= 4 * 8_000, ran


# =====================================================================
# A dropped function takes its guard with it
# =====================================================================

#: `bad` is guarded by a measure over `Ordering`, a built-in data type
#: whose registration declares no allocator, and holds a `map_insert`,
#: which the `skip_map_inserts` fixture makes code generation refuse
#: (E602), so `bad` is dropped, and `caller`, which calls it, with it
#: (E620).  `ok` uses nothing.  The rank helpers read `$heap_ptr`, which
#: no survivor declares: emitted for the dropped functions, they left the
#: module unable to assemble, and `ok` with it.
_DROPPED = """\
private fn bad(@Ordering, @Int -> @Int)
  requires(true)
  ensures(true)
  decreases(@Ordering.0)
  effects(pure)
{
  match @Ordering.0 {
    Less -> bad(Equal, @Int.0),
    Equal -> {
      let @Map<String, Int> = map_insert(map_new(), "a", 1);
      map_size(@Map<String, Int>.0) + @Int.0
    },
    Greater -> bad(Less, @Int.0)
  }
}

private fn caller(@Ordering, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0, @Ordering.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    bad(@Ordering.0, 1)
  } else {
    caller(@Ordering.0, @Nat.0 - 1)
  }
}

public fn ok(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  41
}
"""


@pytest.mark.usefixtures("skip_map_inserts")
def test_repro_1883_a_dropped_function_takes_its_rank_helpers() -> None:
    result = pipeline.compile(_DROPPED).result
    assert result.ok, [d.description for d in result.diagnostics]
    codes = [d.error_code for d in result.diagnostics]
    assert "E602" in codes and "E620" in codes, codes
    assert result.exports == ["ok"]
    assert "dec_" not in result.wat
    assert pipeline.run(result, "ok", []).value == 41


def test_repro_1883_a_surviving_function_keeps_its_rank_helpers() -> None:
    """The same measure over `Ordering`, guarding a function that is not
    dropped: its helpers and globals are emitted, and the guard runs."""
    source = """\
private fn pick(@Ordering, @Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0, @Ordering.0)
  effects(pure)
{
  match @Ordering.0 {
    Greater -> if @Nat.0 == 0 then { 0 } else { pick(Less, @Nat.0 - 1) },
    _ -> @Nat.0
  }
}

public fn main(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  pick(Greater, @Nat.0)
}
"""
    result = _compiled_once(source)
    for name in ("$dec_cmp_Ordering", "$dec_size_Ordering",
                 "$dec_rank_pick_1", "$dec_hop_pick"):
        assert name in result.wat, name
    assert pipeline.run(result, "main", [3]).value == 2


# ---------------------------------------------------------------------
# A rank helper is in the module exactly while a surviving guard calls it
# ---------------------------------------------------------------------
#
# Each function's rank helpers are in its declaration record (#1795), which
# the module takes only for a function that survives, and a record holds a
# helper only while a guard of the function calls it: a measure whose
# translation fails after a helper was registered rolls it back
# (`_dec_translate_measure`).  Nothing at assembly filters the helpers.

_C = "  requires(true)\n  ensures(true)\n"
_DATA = "private data L { Nil, Cons(Int, L) }\n\n"
_DROP = "  let @Int = hash(@Decimal.0);\n"


def _walk(name: str, *, decimal: bool = False, ensures: str = "true",
          lead: str = "", nil: str = "nat_to_int(@Nat.0)") -> str:
    """`name` walks a list `L` under `decreases(@L.0)`; with *decimal* it
    carries a `Decimal` for its dropper."""
    extra = ", @Decimal" if decimal else ""
    again = ", @Decimal.0" if decimal else ""
    return (
        f"private fn {name}(@L, @Nat{extra} -> @Int)\n"
        f"  requires(true)\n  ensures({ensures})\n"
        f"  decreases(@L.0)\n  effects(pure)\n{{\n{lead}"
        f"  match @L.0 {{\n    Nil -> {nil},\n"
        f"    Cons(@Int, @L) -> {name}(@L.0, @Nat.0 + 1{again})\n  }}\n}}\n\n")


_KEEP_MAIN = (
    _walk("keep") + "public fn main(-> @Int)\n" + _C + "  effects(pure)\n{\n"
    "  keep(Cons(1, Cons(2, Nil)), 0)\n}\n")

_G = "private fn g(@Decimal -> @Int)\n" + _C + "  effects(pure)\n{\n" + _DROP + "  1\n}\n\n"

#: `gone` shares `keep`'s helpers over `L` and compiles first, so its record
#: built them first; each route drops it (or what owns it).
_SHARED_DROPS = {
    "body": _walk("gone", decimal=True, lead=_DROP),
    "postcondition": _walk("gone", decimal=True,
                           ensures="hash(@Decimal.0) == 0"),
    "caller": _G + _walk("gone", decimal=True, nil="g(@Decimal.0)"),
    "owned_where_helper": (
        "private fn f(@Decimal, @L -> @Int)\n" + _C + "  effects(pure)\n{\n"
        + _DROP + "  gone(@L.0, 0)\n}\nwhere {\n"
        + "".join(f"  {line}\n" for line in
                  _walk("gone").replace("private fn", "fn").rstrip()
                  .splitlines())
        + "}\n\n"),
    "owned_clone": (
        "private forall<T> fn gone(@T, @L, @Nat -> @Int)\n" + _C
        + "  decreases(@L.0)\n  effects(pure)\n{\n"
        "  match @L.0 {\n    Nil -> nat_to_int(@Nat.0),\n"
        "    Cons(@Int, @L) -> gone(@T.0, @L.0, @Nat.0 + 1)\n  }\n}\n\n"
        "private fn f(@Decimal, @L -> @Int)\n" + _C + "  effects(pure)\n{\n"
        + _DROP + "  gone(true, @L.0, 0)\n}\n\n"),
}

_DEFINED_HELPER = re.compile(r"\(func (\$dec_(?:cmp|size)_[\w$]+)")


@pytest.mark.parametrize("route", list(_SHARED_DROPS))
def test_repro_1883_a_survivor_keeps_a_helper_a_dropped_function_shared(
        route: str) -> None:
    """`gone` and `keep` both rank `L`: with `gone` dropped (or the function
    that owns it), the module holds `keep`'s guard and the helpers it calls,
    each once, and none of `gone`'s globals."""
    result = pipeline.compile(_DATA + _SHARED_DROPS[route] + _KEEP_MAIN).result
    assert result.ok, [d.description for d in result.diagnostics]
    assert "E602" in {d.error_code for d in result.diagnostics}
    assert result.exports == ["main"]
    assert _DEFINED_HELPER.findall(result.wat) == [
        "$dec_cmp_L", "$dec_size_L"]
    assert "call $dec_cmp_L" in result.wat
    assert "$dec_active_keep" in result.wat
    assert "gone" not in " ".join(
        re.findall(r"\(global (\$\S+)", result.wat))
    assert pipeline.run(result, "main", []).value == 2


def test_repro_1883_a_failed_translation_leaves_no_rank_helper(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """A measure `(@L.0, @M.0)` whose second helper cannot be built after
    the first registered `L`'s: the function gets no guard, and the
    rollback leaves no helper in its record, so none in the module.

    No source program reaches this path today (the obligation table refuses
    a component code generation cannot rank before it is translated), so
    the second helper is made to fail here."""
    from vera.codegen.contracts import ContractsMixin

    built = ContractsMixin._dec_rank_helper
    asked: list[str] = []

    def failing(self: ContractsMixin, adt_name: str) -> str | None:
        asked.append(adt_name)
        return None if adt_name == "M" else built(self, adt_name)

    monkeypatch.setattr(ContractsMixin, "_dec_rank_helper", failing)
    source = (
        _DATA + "private data M { Stop, Go(M) }\n\n"
        "private fn mix(@L, @M -> @Int)\n" + _C
        + "  decreases(@L.0, @M.0)\n  effects(pure)\n{\n"
        "  match @L.0 {\n    Nil -> 0,\n"
        "    Cons(@Int, @L) -> mix(@L.0, @M.0)\n  }\n}\n\n"
        "public fn main(-> @Int)\n" + _C + "  effects(pure)\n{\n"
        "  mix(Cons(1, Nil), Stop)\n}\n")
    result = pipeline.compile(source).result
    assert result.ok, [d.description for d in result.diagnostics]
    assert asked[:2] == ["L", "M"], asked
    assert "$dec_" not in result.wat
    assert pipeline.run(result, "main", []).value == 0
