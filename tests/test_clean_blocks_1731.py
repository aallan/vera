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

The promise is kept in one place, `$alloc_clear`, `$alloc_with`'s one exit,
which clears the span of the block it hands out, reused or bumped.  Memory above `$heap_ptr` is
not zero between allocations: the collector's bitmap stands there, and the
walk that ranks a `decreases` measure over a data type.  So the collector also
clears its bitmap's room before it reads a bit of it.  The tests read the
blocks through the module's own allocator, then the three shapes the compiler
leaves words unwritten in, then what that walk leaves, then what a program
sees.
"""
from __future__ import annotations

import functools

import pytest
import wasmtime

from tests import pipeline
from tests.codegen_helpers import _compile_ok
from tests.test_alloc_split_merge_2016 import _EXPORTS, _fenced, _Heap, _span, _usable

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


def test_repro_a_block_found_from_the_list_s_head_is_zero() -> None:
    """The heap is full and the last walk ran out, so the next starts at the
    end of the list and the block before it is found by the second walk."""
    heap = _Heap(spare=0)
    _, block, right = _fenced(heap, 40)
    _dirty(heap, block + 4, right - 4)
    heap.alloc(_usable(heap.start, heap.mem_end) - heap.heap_ptr - 4)
    pressed = len(heap.pressed)
    assert heap.alloc(40) == block
    assert len(heap.pressed) == pressed, "it was found after a collection"
    assert not any(_block(heap, block, 40))


def test_repro_a_block_a_collection_freed_is_zero() -> None:
    """The heap is full of dropped blocks: the allocation collects and takes
    one in the walk it retries."""
    heap = _Heap(spare=0)
    for _ in range(10_000):
        top, pressed = heap.heap_ptr, len(heap.pressed)
        block = heap.alloc(200)
        if len(heap.pressed) > pressed:
            break
        _dirty(heap, block, block + 200)
    assert len(heap.pressed) == pressed + 1 and heap.heap_ptr == top
    assert block < top
    assert not any(_block(heap, block, 200))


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


def test_repro_a_bumped_block_is_zero_at_every_size() -> None:
    """Whatever stood above `$heap_ptr`, at the sizes of the reuse test."""
    for size in (*range(301), 1000, 4096, 5001):
        heap = _Heap()
        top = heap.heap_ptr
        _dirty(heap, top, top + _span(size) + 64)
        assert heap.alloc(size) == top + 4, size
        assert not any(_block(heap, top + 4, size)), size
        assert heap.u32(heap.heap_ptr) == _DIRT, size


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
def _module(source: str) -> tuple[wasmtime.Engine, wasmtime.Module]:
    wat = (_compile_ok(source).wat or "").rstrip()
    assert wat.endswith(")")
    engine = wasmtime.Engine()
    return engine, wasmtime.Module(engine, wat[:-1] + _EXPORTS + ")")


class _Program(_Heap):
    """The allocator of *source*'s module."""

    def __init__(self, source: str = _SHAPES) -> None:
        engine, module = _module(source)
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
    heap = _Program()
    ptr = heap.build("boxed")
    assert heap.size(ptr) == 16
    assert _block(heap, ptr, 16) == bytes(8) + (7).to_bytes(8, "little") + bytes(4)


def test_repro_a_closure_s_gap_is_zero() -> None:
    """A captured `Int`: the function's index, a gap of 4 bytes, the capture."""
    heap = _Program()
    ptr = heap.build("adder")
    assert heap.size(ptr) == 16
    assert _block(heap, ptr, 16)[4:] == bytes(4) + (7).to_bytes(8, "little") + bytes(4)


def test_repro_the_slack_after_a_text_is_zero() -> None:
    """Nine bytes: the collector reads the last word whole."""
    heap = _Program()
    ptr = heap.build("nine")
    assert heap.size(ptr) == 12
    assert _block(heap, ptr, 9) == b"x" * 9 + bytes(3)


# ---------------------------------------------------------------------------
# What the walk of a `decreases` measure leaves above `$heap_ptr`
# ---------------------------------------------------------------------------

_WALKS = """
public data Tree {
  Leaf,
  Node(Tree, Int, Tree)
}

public fn grown(@Nat -> @Tree)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    Leaf
  } else {
    Node(grown(@Nat.0 - 1), 2, grown(@Nat.0 - 1))
  }
}

private fn same(@Tree -> @Tree)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Tree.0
}

private fn other(@Tree -> @Tree)
  requires(true)
  ensures(true)
  effects(pure)
{
  Leaf
}

public fn found(@Tree -> @Int)
  requires(true)
  ensures(true)
  decreases(@Tree.0)
  effects(pure)
{
  match @Tree.0 {
    Leaf -> 0,
    Node(@Tree, @Int, @Tree) -> found(same(@Tree.0)) + @Int.0
  }
}

public fn not_found(@Tree -> @Int)
  requires(true)
  ensures(true)
  decreases(@Tree.0)
  effects(pure)
{
  match @Tree.0 {
    Leaf -> 0,
    Node(@Tree, @Int, @Tree) -> not_found(other(@Tree.1)) + @Int.0
  }
}
"""


def _walked(name: str, value: int) -> _Program:
    """The heap after *name* ranked a tree of 31 nodes at run time, every
    block of it live."""
    heap = _Program(_WALKS)
    assert "$dec_size_" in (_compile_ok(_WALKS).wat or "")
    tree = heap.exports["grown"](heap.store, 5)
    assert isinstance(tree, int)
    heap.keep(tree)
    assert heap.exports[name](heap.store, tree) == value
    assert heap.free_list() == []
    assert any(_bytes(heap, heap.heap_ptr, heap.heap_ptr + 64)), "no walk ran"
    return heap


def _blocks(heap: _Heap) -> list[int]:
    found, at = [], heap.start + 4
    while at < heap.heap_ptr:
        found.append(at)
        at = heap.end(at) + 4
    return found


def _a_collection_reads_no_bit_of_the_walk(heap: _Heap) -> None:
    """Each address inside a block that is not its base is a root, as an
    integer may be: a bit left in the bitmap's room passes one for a base,
    and the mark is then written inside a live block."""
    blocks = _blocks(heap)
    inside = [at for b in blocks for at in range(b + 8, heap.end(b), 8)]
    before = [_block(heap, b, heap.size(b)) for b in blocks]
    heap.keep(*blocks, *inside)
    heap.collect()
    assert [_block(heap, b, heap.size(b)) for b in blocks] == before
    granules = (heap.heap_ptr - heap.start) // 8
    room = _bytes(heap, heap.heap_ptr, heap.heap_ptr + (granules + 7) // 8)
    assert [heap.start + 8 * g + 4 for g in range(granules)
            if room[g // 8] >> g % 8 & 1] == blocks


def test_repro_a_collection_after_a_walk_that_found_its_target() -> None:
    _a_collection_reads_no_bit_of_the_walk(_walked("found", 10))


def test_repro_a_collection_after_a_walk_that_did_not() -> None:
    _a_collection_reads_no_bit_of_the_walk(_walked("not_found", 2))


def test_repro_a_block_bumped_after_a_walk_that_found_its_target() -> None:
    heap = _walked("found", 10)
    top = heap.heap_ptr
    assert heap.alloc(200) == top + 4
    assert not any(_block(heap, top + 4, 200))


def test_repro_a_block_bumped_after_a_walk_that_did_not() -> None:
    heap = _walked("not_found", 2)
    top = heap.heap_ptr
    assert heap.alloc(200) == top + 4
    assert not any(_block(heap, top + 4, 200))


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
