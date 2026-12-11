"""#2016: `$alloc` gives a request the bytes it asks for, and the sweep joins
neighbouring free blocks.

Before this `$alloc` took the first free block at least as large as the
request and handed over all of it, and the sweep linked each unmarked block
into the free list on its own.  So a small value allocated after a larger
block was freed held the whole larger block for as long as it lived: a kept
`float_to_string` text held the printer's 800-byte working block, and a
user program that drops a large array and keeps a small value has the same
shape.  Now a reused block whose span (``align_up(size + 4, 8)`` bytes from
its header) is longer than the request's is split (`$alloc_take`): the
request keeps the front, the rest becomes a free block of its own with its
own header and takes the node's place on the free list.  Spans are
multiples of 8, so a reused block is never more than the 7 bytes of
alignment slack longer than the request, as a bump allocation is.  Splitting
alone shreds the heap into pieces no larger request fits (measured: an
allocate-and-drop workload of growing arrays reached 2.4 times `main`'s
high-water under eager collection), so the sweep merges each run of adjacent
unmarked blocks into one free block.

The cells drive the module's own emitted `$alloc` and `$gc_collect`
(the harness program's), with three globals exported by splicing:

- the allocator's cells: an exact fit, a fit whose rest is shorter than a
  block (the size differs, the span does not), a rest of exactly one
  minimal block (8 bytes), a larger rest, a rest a later request reuses, a
  freed neighbour merged, the last block of the heap, and a remainder's
  base held as a root while it is free (#1718: it is no object);
- a randomised allocate/keep/drop/collect sequence, 300 seeds, checked
  after every step against a model written here: the heap is a chain of
  blocks from `$gc_heap_start` to `$heap_ptr`; no two live blocks overlap
  and each one's header says the size asked for (so it spans exactly what
  the request needs, and the mark scan reads no word past it); each holds the bytes
  written to it; after a collection the free list is exactly the chain's
  unmarked blocks, no two of them adjacent, and none is live.
"""

from __future__ import annotations

import random
import re
import struct

import pytest
import wasmtime

from tests.codegen_helpers import _compile_ok, instantiate_with_trap_signal

pytestmark = pytest.mark.matrix(decides=["vera/codegen/assembly.py"])

_HARNESS_SRC = """\
public fn main(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{ array_reverse([1, 2, 3])[0] }
"""

_EXPORTS = (
    '  (export "dbg_collect" (func $gc_collect))\n'
    '  (export "dbg_free_head" (global $gc_free_head))\n'
    '  (export "dbg_heap_start" (global $gc_heap_start))\n'
    '  (export "dbg_stack_base" (global $gc_stack_base))\n'
)


def _span(size: int) -> int:
    return (size + 11) & -8


class _Heap:
    """The harness module's allocator, collector and memory."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch) -> None:
        monkeypatch.delenv("VERA_EAGER_GC", raising=False)
        wat = _compile_ok(_HARNESS_SRC).wat or ""
        assert re.findall(r'\(import "vera" "([^"]+)"', wat) == ["trap"]
        wat = wat.rstrip()
        assert wat.endswith(")")
        wat = wat[:-1] + _EXPORTS + ")"
        engine = wasmtime.Engine()
        self.store = wasmtime.Store(engine)
        e = instantiate_with_trap_signal(
            self.store, wasmtime.Module(engine, wat)).exports(self.store)
        self.mem = e["vera.memory"]
        self._alloc = e["vera.alloc"]
        self._collect = e["dbg_collect"]
        self._free_head = e["dbg_free_head"]
        self._heap_ptr = e["vera.heap_ptr"]
        self._sp = e["vera.gc_sp"]
        self.start = e["dbg_heap_start"].value(self.store)
        self.stack_base = e["dbg_stack_base"].value(self.store)
        self.roots: list[int] = []

    def u32(self, addr: int) -> int:
        data = self.mem.read(self.store, addr, addr + 4)
        return int(struct.unpack("<I", data)[0])

    def alloc(self, size: int) -> int:
        ptr = self._alloc(self.store, size)
        assert isinstance(ptr, int)
        return ptr

    def keep(self, *roots: int) -> None:
        """The shadow stack holds exactly *roots*."""
        self.roots = list(roots)
        for i, root in enumerate(self.roots):
            self.mem.write(self.store, struct.pack("<I", root),
                           self.stack_base + 4 * i)
        self._sp.set_value(self.store, self.stack_base + 4 * len(self.roots))

    def collect(self) -> None:
        self._collect(self.store)

    @property
    def heap_ptr(self) -> int:
        value = self._heap_ptr.value(self.store)
        assert isinstance(value, int)
        return value

    def size(self, ptr: int) -> int:
        return self.u32(ptr - 4) >> 1

    def chain(self) -> list[int]:
        """Every block's payload address, walked from the heap's start by
        each header's span; the walk ends exactly at `$heap_ptr`."""
        out, at = [], self.start
        while at < self.heap_ptr:
            out.append(at + 4)
            at += _span(self.u32(at) >> 1)
        assert at == self.heap_ptr, (at, self.heap_ptr)
        return out

    def free_list(self) -> list[int]:
        out, node = [], self._free_head.value(self.store)
        while node:
            assert node not in out, "the free list cycles"
            out.append(node)
            node = self.u32(node)
        return out


def _fenced(heap: _Heap, size: int) -> tuple[int, int, int]:
    """A free block of payload *size* between two kept fences."""
    left, block, right = heap.alloc(8), heap.alloc(size), heap.alloc(8)
    heap.keep(left, right)
    heap.collect()
    assert heap.free_list() == [block], heap.free_list()
    return left, block, right


@pytest.fixture
def heap(monkeypatch: pytest.MonkeyPatch) -> _Heap:
    return _Heap(monkeypatch)


def test_an_exact_fit_takes_the_block_whole(heap: _Heap) -> None:
    _, block, _ = _fenced(heap, 24)
    assert heap.alloc(24) == block
    assert heap.size(block) == 24 and heap.free_list() == []


def test_a_rest_shorter_than_a_block_stays_with_the_request(heap: _Heap) -> None:
    """Payload 12 and request 9 both span 16 bytes: nothing to split off.
    The header says 9, so the mark scan reads no stale word past it."""
    _, block, right = _fenced(heap, 12)
    assert heap.alloc(9) == block
    assert heap.size(block) == 9 and heap.free_list() == []
    assert block - 4 + _span(9) == right - 4


def test_a_rest_of_one_minimal_block_is_split_off(heap: _Heap) -> None:
    """Payload 12 spans 16; request 4 spans 8; the rest is a header and a link."""
    _, block, right = _fenced(heap, 12)
    assert heap.alloc(4) == block
    assert heap.size(block) == 4
    assert heap.free_list() == [block + 8] and heap.size(block + 8) == 4
    assert block + 8 in heap.chain() and right in heap.chain()


def test_a_larger_rest_is_split_off(heap: _Heap) -> None:
    _, block, right = _fenced(heap, 800)
    assert heap.alloc(32) == block
    assert heap.size(block) == 32
    rest = block + _span(32)
    assert heap.free_list() == [rest]
    # The rest reaches the next block's header exactly.
    assert rest - 4 + _span(heap.size(rest)) == right - 4


def test_a_rest_is_reused_by_a_later_request(heap: _Heap) -> None:
    _, block, _ = _fenced(heap, 800)
    first = heap.alloc(32)
    second = heap.alloc(64)
    assert (first, second) == (block, block + _span(32))
    third = heap.alloc(_span(800) - _span(32) - _span(64) - 4)
    assert third == second + _span(64) and heap.free_list() == []


def test_freed_neighbours_are_merged(heap: _Heap) -> None:
    left = heap.alloc(8)
    a, b, c = heap.alloc(16), heap.alloc(40), heap.alloc(8)
    right = heap.alloc(8)
    heap.keep(left, right)
    heap.collect()
    assert heap.free_list() == [a]
    assert a - 4 + _span(heap.size(a)) == right - 4
    assert heap.alloc(_span(16) + _span(40) + _span(8) - 4) == a
    del b, c


def test_the_last_block_of_the_heap(heap: _Heap) -> None:
    """A freed last block is split; the chain still ends at `$heap_ptr`."""
    left, last = heap.alloc(8), heap.alloc(200)
    heap.keep(left)
    heap.collect()
    assert heap.free_list() == [last]
    end = heap.heap_ptr
    assert heap.alloc(8) == last and heap.heap_ptr == end
    assert heap.chain()[-1] == last + _span(8)


def test_a_rest_held_as_a_root_is_no_object(heap: _Heap) -> None:
    """#1718 for a rest: its base on the shadow stack marks nothing, so the
    next collection still finds it free, and its link is intact."""
    left, block, right = _fenced(heap, 800)
    assert heap.alloc(32) == block
    rest = block + _span(32)
    heap.keep(left, right, block, rest)
    heap.collect()
    assert rest in heap.free_list()
    assert heap.u32(rest - 4) & 1 == 0


# ---------------------------------------------------------------------------
# A randomised sequence against a model of the heap
# ---------------------------------------------------------------------------

_SIZES = (0, 1, 4, 5, 8, 12, 16, 17, 24, 40, 64, 100, 256, 800)


def _check(heap: _Heap, live: dict[int, tuple[int, int]], collected: bool) -> None:
    chain = heap.chain()
    on_chain = set(chain)
    spans = sorted((ptr - 4, ptr - 4 + _span(size)) for ptr, (size, _) in live.items())
    for (_, end), (start, _) in zip(spans, spans[1:]):
        assert end <= start, "two live blocks overlap"
    for ptr, (size, fill) in live.items():
        assert ptr in on_chain, ptr
        assert heap.size(ptr) == size, (ptr, heap.size(ptr), size)
        assert heap.mem.read(heap.store, ptr, ptr + size) == bytes([fill]) * size
    free = heap.free_list()
    assert set(free) <= on_chain and not set(free) & set(live)
    if collected:
        assert set(free) == on_chain - set(live)
        for ptr in free:
            assert ptr - 4 + _span(heap.size(ptr)) + 4 not in free, \
                "two free blocks are adjacent after a sweep"


@pytest.mark.parametrize("seed", range(300))
def test_a_random_sequence_matches_the_model(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    rng = random.Random(seed)
    heap = _Heap(monkeypatch)
    live: dict[int, tuple[int, int]] = {}
    for _ in range(60):
        op = rng.random()
        if op < 0.6:
            size = rng.choice(_SIZES)
            ptr = heap.alloc(size)
            # Every word the mark scans (it reads whole words up to the
            # size) is written, with bytes of 0x80 and up: no word is a heap
            # address, so the conservative scan keeps exactly what the
            # roots name, and no stale word of a reused block is read.
            fill = rng.randrange(0x80, 0x100)
            heap.mem.write(heap.store, bytes([fill]) * ((size + 3) & -4), ptr)
            live[ptr] = (size, fill)
        elif op < 0.9 and live:
            del live[rng.choice(sorted(live))]
        heap.keep(*sorted(live))
        collected = op >= 0.9
        if collected:
            heap.collect()
        _check(heap, live, collected)
