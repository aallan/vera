"""`$alloc` hands out a block with nothing in it: every byte past the header
is zero, whoever held the memory before (spec §12.5.2).

The heap is scanned conservatively: any word of a live block that equals
another block's address keeps that block.  A builder does not write every
word of its block (a constructor and a closure skip the alignment gap before
an 8-byte field, a text of nine bytes leaves the rest of its last word), so
while a reused block kept its old words, a new value could hold a dead one,
and that one another: a program that built and dropped trees held twelve
times the heap its trees took.  And `url_join` reads the word past a
`UrlParts`'s fields, where `url_parse` leaves flags and a constructor nothing,
so a `UrlParts` built where an array had been was joined with delimiters it
does not have.

The promise is kept once for each source of a block.  `$alloc_take`, which
every reuse of a free block goes through, clears the span it hands out; and
`$gc_collect` clears the bitmap it built above `$heap_ptr` when it is done
with it, so what a bump takes next is zero.  The tests read the blocks
through the module's own allocator, then the three shapes the compiler
leaves words unwritten in, then what a program sees.
"""
from __future__ import annotations

import functools

import pytest
import wasmtime

from tests import pipeline
from tests.codegen_helpers import _compile_ok
from tests.test_alloc_split_merge_2016 import _EXPORTS, _fenced, _Heap, _span

#: No word of a block the tests write: neither an address nor zero.
_DIRT = 0xA5A5A5A5


def _dirty(heap: _Heap, start: int, end: int) -> None:
    for at in range(start, end, 4):
        heap.w32(at, _DIRT)


def _bytes(heap: _Heap, start: int, end: int) -> bytes:
    return bytes(heap.mem.read(heap.store, start, end))


def _block(heap: _Heap, ptr: int, size: int) -> bytes:
    """The whole span of a block of *size* bytes, past its header."""
    return _bytes(heap, ptr, ptr - 4 + _span(size))


def test_repro_a_reused_block_is_zero_at_every_size() -> None:
    """Every request of 0 to 300 bytes, and three long ones: the exact fit,
    and the front of a longer block."""
    for size in (*range(301), 1000, 4096, 5001):
        for freed in (size, size + 40):
            heap = _Heap()
            _, block, right = _fenced(heap, freed)
            _dirty(heap, block + 4, right - 4)
            assert heap.alloc(size) == block, (size, freed)
            assert not any(_block(heap, block, size)), (size, freed)


def test_repro_a_reused_block_does_not_keep_its_link() -> None:
    """The first of two free blocks holds the second's address."""
    heap = _Heap()
    left, first, middle, second, right = (heap.alloc(8) for _ in range(5))
    heap.keep(left, middle, right)
    heap.collect()
    assert heap.free_list() == [first, second] and heap.u32(first) == second
    assert heap.alloc(8) == first
    assert heap.u32(first) == 0


def test_the_neighbours_of_a_reused_block_keep_their_bytes() -> None:
    """What is cleared ends where the block does: the rest keeps its header
    and its link, and the block after it its bytes."""
    for size in (4, 12, 100, 124, 132, 1000):
        heap = _Heap()
        _, block, right = _fenced(heap, size + 40)
        _dirty(heap, right, right + 8)
        assert heap.alloc(size) == block
        rest = block + _span(size)
        assert heap.free_list() == [rest]
        assert heap.end(rest) == right - 4
        assert (heap.u32(right), heap.u32(right + 4)) == (_DIRT, _DIRT)
        assert heap.size(right) == 8


def test_repro_memory_above_the_heap_is_zero_after_a_collection() -> None:
    """The collector's bitmap stands there, a bit for each block."""
    heap = _Heap()
    roots: list[int] = []
    for more in (*[1] * 130, 2000):
        roots += [heap.alloc(4) for _ in range(more)]
        heap.keep(*roots)
        heap.collect()
        assert heap.free_list() == []
        assert not any(_bytes(heap, heap.heap_ptr, heap.mem_end)), len(roots)


# ---------------------------------------------------------------------------
# The words the compiler leaves unwritten
# ---------------------------------------------------------------------------

_SHAPES = """
type Adder = fn(Int -> Int) effects(pure);

public data Box {
  Box(Int)
}

public fn boxed(@Int -> @Box)
  requires(true)
  ensures(true)
  effects(pure)
{
  Box(@Int.0)
}

public fn adder(@Int -> @Adder)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Int) effects(pure) { @Int.0 + @Int.1 }
}

public fn nine(@Int -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_repeat("x", 9)
}
"""


@functools.cache
def _shapes_module() -> tuple[wasmtime.Engine, wasmtime.Module]:
    wat = (_compile_ok(_SHAPES).wat or "").rstrip()
    assert wat.endswith(")")
    engine = wasmtime.Engine()
    return engine, wasmtime.Module(engine, wat[:-1] + _EXPORTS + ")")


class _Shapes(_Heap):
    """The allocator of the module that builds the three shapes."""

    def __init__(self) -> None:
        engine, module = _shapes_module()
        self.store = wasmtime.Store(engine)
        linker = wasmtime.Linker(engine)
        linker.define_unknown_imports_as_traps(module)
        self.exports = linker.instantiate(self.store, module).exports(self.store)
        e = self.exports
        self.mem = e["vera.memory"]
        self._alloc = e["vera.alloc"]
        self._collect = e["dbg_collect"]
        self._free_head = e["dbg_free_head"]
        self._heap_ptr = e["vera.heap_ptr"]
        self._sp = e["vera.gc_sp"]
        self.start = e["dbg_heap_start"].value(self.store)
        self.stack_base = e["dbg_stack_base"].value(self.store)

    def build(self, name: str) -> int:
        """What *name* returns, built where a dirty block was freed."""
        _, block, right = _fenced(self, 400)
        _dirty(self, block + 4, right - 4)
        got = self.exports[name](self.store, 7)
        ptr = got[0] if isinstance(got, list) else got
        assert block <= ptr < right, "the value is not in the reused block"
        assert isinstance(ptr, int)
        return ptr


def test_repro_a_constructor_s_gap_is_zero() -> None:
    """`Box(Int)`: a tag, a gap of 4 bytes, the field."""
    heap = _Shapes()
    ptr = heap.build("boxed")
    assert heap.size(ptr) == 16
    assert _block(heap, ptr, 16) == bytes(8) + (7).to_bytes(8, "little") + bytes(4)


def test_repro_a_closure_s_gap_is_zero() -> None:
    """A captured `Int`: the function's index, a gap of 4 bytes, the capture."""
    heap = _Shapes()
    ptr = heap.build("adder")
    assert heap.size(ptr) == 16
    assert _block(heap, ptr, 16)[4:] == bytes(4) + (7).to_bytes(8, "little") + bytes(4)


def test_repro_the_slack_after_a_text_is_zero() -> None:
    """Nine bytes: the collector reads the last word whole."""
    heap = _Shapes()
    ptr = heap.build("nine")
    assert heap.size(ptr) == 12
    assert _block(heap, ptr, 9) == b"x" * 9 + bytes(3)


# ---------------------------------------------------------------------------
# What a program sees
# ---------------------------------------------------------------------------

_JOINED = """
private fn joined(@Nat -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<Int> = array_map(array_range(0, 100 + @Nat.0 * 37 % 701), fn(@Int -> @Int) effects(pure) { 0 - 1 });
  url_join(UrlParts("http", "a.b", "/p", "", ""))
}

public fn wrong(@Nat, @Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    @Nat.1
  } else {
    wrong(@Nat.1 + if joined(@Nat.0) == "http://a.b/p" then { 0 } else { 1 }, @Nat.0 - 1)
  }
}
"""


def test_repro_a_url_joins_its_parts_whatever_the_memory_held() -> None:
    """The word past a `UrlParts`'s fields says which delimiters it has;
    a constructor writes none."""
    ran = pipeline.run(_JOINED, "wrong", [0, 1000])
    assert ran.trap is None and ran.execution.value == 0


_TREES = """
private data Tree {
  Leaf,
  Node(Tree, Int, Tree)
}

private fn grown(@Nat -> @Tree)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    Leaf
  } else {
    Node(grown(@Nat.0 - 1), 1, grown(@Nat.0 - 1))
  }
}

private fn weight(@Tree -> @Int)
  requires(true)
  ensures(true)
  decreases(@Tree.0)
  effects(pure)
{
  match @Tree.0 {
    Leaf -> 0,
    Node(@Tree, @Int, @Tree) -> weight(@Tree.0) + @Int.0 + weight(@Tree.1)
  }
}

public fn total(@Int, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    @Int.0
  } else {
    total(@Int.0 + weight(grown(10)), @Nat.0 - 1)
  }
}
"""

#: One tree of depth 10: 1,023 nodes of 32 bytes and 1,024 leaves of 16.
_ONE_TREE = 1023 * 32 + 1024 * 16


def test_repro_a_dropped_tree_is_not_held_by_the_next(monkeypatch: pytest.MonkeyPatch) -> None:
    """A program that holds one tree at a time: a collection keeps no more
    than two trees' bytes on average, however many came before."""
    monkeypatch.setenv("VERA_WORK_COUNTERS", "1")
    ran = pipeline.run(_TREES, "total", [0, 400])
    assert ran.trap is None and ran.execution.value == 400 * 1023
    work = ran.execution.work
    assert work["collections"] > 20
    assert work["marked_bytes"] / work["collections"] <= 2 * _ONE_TREE, work
