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
unmarked blocks into one free block, and builds the free list in address
order.

A free block's header states its whole payload, its span less the header:
the sweep writes it for every free run, a lone freed block included, and the
split writes it for the rest.  `$alloc` fits by that header, so a request
whose span equals a freed block's span reuses it (a block whose object asked
for 9 bytes, freed, takes a request for 12: both span 16).  Before, a lone
freed block kept the size its object asked for and the request bumped.

The cells drive the module's own emitted `$alloc` and `$gc_collect`
(the harness program's), with four globals exported by splicing:

- the allocator's cells: an exact fit, a fit whose rest is shorter than a
  block (the size differs, the span does not), a rest of exactly one
  minimal block (8 bytes), a larger rest, a rest a later request reuses, a
  freed neighbour merged, the last block of the heap, a free run at the
  heap's end (the last one, two or three blocks, and a run that stops one
  live block short of it), and a remainder's base held as a root while it
  is free (#1718: it is no object);
- every request of 0 to 64 bytes against every freed block of 0 to 128;
- a randomised sequence, 300 seeds under the ordinary module and 300 under
  `VERA_EAGER_GC=1`'s, of allocations whose words point at other blocks,
  dropped roots, rewritten words and collections, checked after every step
  against a model of the allocator written here (`_Model`).  The model
  derives everything from the operations alone and reads the heap only to
  compare: which blocks are reachable from the roots through the pointer
  graph, what every word of every allocated block holds, which address each
  allocation returns (the first free block after `$gc_fl_prev` whose
  payload fits, split, or a bump; at the end of memory the first fitting
  block from the head, else a collection and the first fitting block of
  its list, else a growth), the memory's size, the free list in address order with each
  block's whole payload in its header, the free list after a collection
  (exactly the gaps between the reachable blocks, each one block),
  `$heap_ptr`, and which headers carry the mark (exactly the blocks that survived the last collection).
  Comparing the free list after every allocation, not only after a
  collection, sees a split's rest lost from the list at the step it is lost,
  before the next sweep would reclaim it.  Each sequence ends with every
  root dropped and a collection: the heap is then one free run to
  `$heap_ptr`.  Half the sequences run at the end of memory, and at every
  collection `$alloc` runs and every growth, no block on the heap's free
  list fits the request (`_PRESSURE_POINTS`);
- a free block before where the walks start, reused at a memory cap rather
  than collected past (`test_repro_a_block_before_the_walks_start_is_reused_at_a_memory_cap`).
"""

from __future__ import annotations

import gc
import os
import random
import re
import struct
import threading
import weakref

import pytest
import wasmtime

from tests.codegen_helpers import _compile_ok
from tests.kept import kept
from vera.codegen.assembly import GC_FREE_FRACTION
from vera.heap_layout import HEAP_CEILING, header_of_size, header_size
from vera.wasm.helpers import GC_STACK_CHUNK, GC_STACK_CHUNK_HEADER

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

#: Pages grown at the start of every harness, so no allocation in a cell
#: reaches the end of memory unless the cell puts it there (a sequence
#: under pressure, the cap cells).  A sequence allocates at most 70 blocks
#: of at most 808 bytes.
_SPARE_PAGES = 4

#: The allocator's two pressure points, each spliced to call the host with
#: the request's size first (`_Heap.pressure`): the collection `$alloc` runs
#: when no free block it has looked at fits and the bump runs past the
#: heap's usable end (the eager prefix's collection, at the top, is indented
#: less), and its growth by the request (`$gc_grow_to`, which grows nothing
#: when memory already reaches the end it is given).  At both, no block on
#: the free list may fit the request.
_PRESSURE_POINTS = (
    ("        call $gc_collect\n", 0),
    ("      call $gc_grow_to\n", 1),
)


def _need(start: int, top: int) -> int:
    """Where memory must end for a heap from *start* to *top*: *top* plus
    the mark bitmap's room, a bit an 8-byte granule rounded up to a byte
    (spec §12.5.4, A collection allocates no memory)."""
    return top + (top - start + 63) // 64


def _usable(start: int, end: int) -> int:
    """The heap's usable end in a memory that ends at *end*: the furthest
    8-aligned `$heap_ptr` whose heap, with the bitmap's room, fits."""
    top = (start + (end - start) * 64 // 65) & -8
    while _need(start, top + 8) <= end:
        top += 8
    while _need(start, top) > end:
        top -= 8
    return top


def _span(size: int) -> int:
    return (size + 11) & -8


def _with_pressure_hook(wat: str) -> str:
    """*wat* with `$alloc`'s pressure points reporting to the host."""
    imp = '(import "vera" "trap"'
    at = wat.index(imp)
    wat = (wat[:at] + '(import "dbg" "pressure" (func $dbg_pressure (param i32 i32)))\n  '
           + wat[at:])
    head, alloc = wat.split("  (func $alloc_with ", 1)
    alloc, tail = alloc.split("\n  )\n", 1)
    for point, kind in _PRESSURE_POINTS:
        assert alloc.count(point) == 1, point
        alloc = alloc.replace(
            point, f"local.get $size\ni32.const {kind}\ncall $dbg_pressure\n" + point)
    return head + "  (func $alloc_with " + alloc + "\n  )\n" + tail


@kept
def _harness(eager: bool) -> tuple[wasmtime.Engine, wasmtime.Module]:
    """The harness module, compiled once per collector mode, with the
    pressure points reporting (`_with_pressure_hook`)."""
    saved = os.environ.get("VERA_EAGER_GC")
    if eager:
        os.environ["VERA_EAGER_GC"] = "1"
    else:
        os.environ.pop("VERA_EAGER_GC", None)
    try:
        wat = _compile_ok(_HARNESS_SRC).wat or ""
    finally:
        if saved is None:
            os.environ.pop("VERA_EAGER_GC", None)
        else:
            os.environ["VERA_EAGER_GC"] = saved
    assert re.findall(r'\(import "vera" "([^"]+)"', wat) == ["trap"]
    assert ("VERA_EAGER_GC=1 — force GC" in wat) == eager
    wat = _with_pressure_hook(wat.rstrip())
    assert wat.endswith(")")
    engine = wasmtime.Engine()
    return engine, wasmtime.Module(engine, wat[:-1] + _EXPORTS + ")")


class _Heap:
    """The harness module's allocator, collector and memory.

    ``pressed`` records each pressure point `$alloc` reached (0: the
    collection, 1: its growth by the request) with the request's size and every free
    block whose header fits it, read from the heap at that moment."""

    def __init__(self, eager: bool = False, spare: int = _SPARE_PAGES) -> None:
        engine, module = _harness(eager)
        self.store = wasmtime.Store(engine)
        self.pressed: list[tuple[int, int, list[int]]] = []
        heap = weakref.ref(self)  # a callback that held the store would keep it for good
        linker = wasmtime.Linker(engine)
        linker.define_func(
            "vera", "trap", wasmtime.FuncType([wasmtime.ValType.i32()] * 3, []),
            lambda _code, _ptr, _len: None)
        linker.define_func(
            "dbg", "pressure", wasmtime.FuncType([wasmtime.ValType.i32()] * 2, []),
            lambda size, kind: heap().pressure(size, kind))
        e = linker.instantiate(self.store, module).exports(self.store)
        self.mem = e["vera.memory"]
        self.mem.grow(self.store, spare)
        self._alloc = e["vera.alloc"]
        self._collect = e["dbg_collect"]
        self._free_head = e["dbg_free_head"]
        self._heap_ptr = e["vera.heap_ptr"]
        self._sp = e["vera.gc_sp"]
        self.start = e["dbg_heap_start"].value(self.store)
        self.stack_base = e["dbg_stack_base"].value(self.store)
        self.roots: list[int] = []

    def pressure(self, size: int, kind: int) -> None:
        fits = [node for node in self.free_list() if self.size(node) >= size]
        self.pressed.append((kind, size, fits))

    @property
    def mem_end(self) -> int:
        return self.mem.data_len(self.store)

    def u32(self, addr: int) -> int:
        data = self.mem.read(self.store, addr, addr + 4)
        return int(struct.unpack("<I", data)[0])

    def w32(self, addr: int, value: int) -> None:
        self.mem.write(self.store, struct.pack("<I", value), addr)

    def alloc(self, size: int) -> int:
        ptr = self._alloc(self.store, size)
        assert isinstance(ptr, int)
        return ptr

    def keep(self, *roots: int) -> None:
        """The shadow stack holds exactly *roots*, in its first chunk,
        whose slots start past the chunk's header (#1719)."""
        self.roots = list(roots)
        first = self.stack_base + GC_STACK_CHUNK_HEADER
        assert first + 4 * len(self.roots) <= self.stack_base + GC_STACK_CHUNK
        for i, root in enumerate(self.roots):
            self.w32(first + 4 * i, root)
        self._sp.set_value(self.store, first + 4 * len(self.roots))

    def collect(self) -> None:
        self._collect(self.store)

    @property
    def heap_ptr(self) -> int:
        value = self._heap_ptr.value(self.store)
        assert isinstance(value, int)
        return value

    def size(self, ptr: int) -> int:
        return header_size(self.u32(ptr - 4))

    def end(self, ptr: int) -> int:
        """The address just past the block at *ptr*, by its header."""
        return ptr - 4 + _span(self.size(ptr))

    def chain(self) -> list[int]:
        """Every block's payload address, walked from the heap's start by
        each header's span; the walk ends exactly at `$heap_ptr`."""
        out, at = [], self.start
        while at < self.heap_ptr:
            out.append(at + 4)
            at += _span(header_size(self.u32(at)))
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
def heap() -> _Heap:
    return _Heap()


def test_a_finished_heap_frees_its_memory() -> None:
    """A callback that refers to its own store is never freed: the store
    holds it from outside Python, where the garbage collector cannot see."""
    store = weakref.ref(_Heap().store)
    gc.collect()
    assert store() is None


def test_a_new_harness_has_an_empty_heap(heap: _Heap) -> None:
    """The model's starting state: no block, no free list."""
    assert heap.heap_ptr == heap.start and heap.free_list() == []


def test_an_exact_fit_takes_the_block_whole(heap: _Heap) -> None:
    _, block, _ = _fenced(heap, 24)
    assert heap.alloc(24) == block
    assert heap.size(block) == 24 and heap.free_list() == []


def test_a_rest_shorter_than_a_block_stays_with_the_request(heap: _Heap) -> None:
    """Payload 12 and request 9 both span 16 bytes: nothing to split off.
    The header says 12, 9 rounded up to a word (spec §12.5.2): the mark
    scan loads the words at offsets 0, 4 and 8, as it would for 9, and
    none past them."""
    _, block, right = _fenced(heap, 12)
    assert heap.alloc(9) == block
    assert heap.size(block) == 12 and heap.free_list() == []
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
    assert heap.end(rest) == right - 4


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
    assert heap.end(a) == right - 4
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


# Blocks after a kept fence: True is kept, False freed.  The heap's end is
# where the merge's walk stops, so a run that reaches it, and one that stops
# one live block short of it, are each a cell.
_HEAP_END_SHAPES = {
    "the_last_block": (False,),
    "the_last_two": (False, False),
    "the_last_three": (False, False, False),
    "a_run_one_live_block_short_of_the_end": (False, False, True),
}


@pytest.mark.parametrize("shape", sorted(_HEAP_END_SHAPES))
def test_repro_a_free_run_at_the_heap_end_is_one_block(shape: str, heap: _Heap) -> None:
    """The freed blocks after the fence become exactly one free block, and
    it spans up to the next kept block, or to `$heap_ptr` when none is."""
    fence = heap.alloc(8)
    blocks = [heap.alloc(size) for size in (16, 40, 9)[:len(_HEAP_END_SHAPES[shape])]]
    kept = [b for b, keep in zip(blocks, _HEAP_END_SHAPES[shape]) if keep]
    heap.keep(fence, *kept)
    heap.collect()
    assert heap.free_list() == [blocks[0]]
    assert heap.end(blocks[0]) == (kept[0] - 4 if kept else heap.heap_ptr)
    assert heap.chain() == [fence, blocks[0], *kept]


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


def test_repro_a_block_before_the_walks_start_is_reused_at_a_memory_cap() -> None:
    """A request too large for the one free block leaves the walks starting
    after it; the bump then fills the heap to under 16 bytes of its usable
    end, and the store is capped there.  A request the free block fits is
    given it, with no collection and no growth.  When the walk from where
    the last one stopped finds nothing, `$alloc` looks at the blocks from
    the head to there before it collects: a collection where a block fits
    would walk the whole heap for nothing."""
    heap = _Heap()
    left, block, right = _fenced(heap, 4092)
    big = heap.alloc(12284)
    assert big != block and heap.free_list() == [block]
    room = _usable(heap.start, heap.mem_end) - heap.heap_ptr
    plug = heap.alloc(room - 12)
    assert plug != block and _usable(heap.start, heap.mem_end) - heap.heap_ptr < 16
    heap.keep(left, right, big, plug)
    heap.store.set_limits(memory_size=heap.mem_end)
    assert heap.alloc(100) == block
    assert heap.pressed == []
    assert heap.free_list() == [block + _span(100)]


def test_repro_a_refused_growth_by_the_rule_leaves_growth_by_the_request() -> None:
    """The heap filled to under 16 bytes of its usable end by a block that
    survives, and the store capped a page past the end.  A request of 1000
    bytes collects; the rule then asks for memory past the cap (as much
    again as survived), which the host refuses; the allocation goes on to
    grow by the page its request and the bitmap's room lack, and is given
    the memory there (spec §12.5.4)."""
    heap = _Heap()
    room = _usable(heap.start, heap.mem_end) - heap.heap_ptr
    plug = heap.alloc(room - 12)
    heap.keep(plug)
    end = heap.mem_end
    assert _usable(heap.start, end) - heap.heap_ptr < 16
    heap.store.set_limits(memory_size=end + 0x10000)
    got = heap.alloc(1000)
    assert heap.mem_end == end + 0x10000
    assert _need(heap.start, got - 4 + _span(1000)) <= heap.mem_end
    assert [kind for kind, _, _ in heap.pressed] == [0, 1]  # collected, then grew


# ---------------------------------------------------------------------------
# Every request against every freed block
# ---------------------------------------------------------------------------

def _request_against_freed(freed: int, request: int) -> list[str]:
    """What is wrong when a request of *request* bytes meets the one free
    block, of a freed object of *freed* bytes, between two kept fences."""
    heap = _Heap()
    left, block, right = heap.alloc(8), heap.alloc(freed), heap.alloc(8)
    heap.mem.write(heap.store, b"\xaa" * 8, left)
    heap.mem.write(heap.store, b"\xbb" * 8, right)
    # The freed object's bytes, which a rest's link must not be read from.
    heap.mem.write(heap.store, b"\xcc" * ((freed + 3) & -4), block)
    heap.keep(left, right)
    heap.collect()
    errs: list[str] = []
    if heap.free_list() != [block] or heap.end(block) != right - 4:
        return [f"freed block {heap.free_list()} is not [{block}] up to the fence"]
    if heap.size(block) != _span(freed) - 4:
        errs.append(f"the free header says {heap.size(block)}, "
                    f"not the payload {_span(freed) - 4}")
    top = heap.heap_ptr
    got = heap.alloc(request)
    rest = _span(freed) - _span(request)
    if rest >= 0:
        if got != block:
            errs.append(f"a request spanning {_span(request)} refused a free "
                        f"span of {_span(freed)}: got {got}, not {block}")
        if heap.u32(got - 4) != header_of_size(request):
            errs.append(f"handed-out header {heap.u32(got - 4):#x}")
        want = [block + _span(request)] if rest else []
        if heap.free_list() != want:
            errs.append(f"free list {heap.free_list()} is not {want}")
        if rest:
            node = want[0]
            if heap.u32(node - 4) != header_of_size(rest - 4) or heap.u32(node) != 0:
                errs.append(f"rest header {heap.u32(node - 4):#x}, link {heap.u32(node)}")
        if heap.heap_ptr != top:
            errs.append("the heap grew")
    elif got == block or heap.free_list() != [block]:
        errs.append("a block too small was used")
    if heap.mem.read(heap.store, left, left + 8) != b"\xaa" * 8:
        errs.append("left fence written")
    if heap.mem.read(heap.store, right, right + 8) != b"\xbb" * 8:
        errs.append("right fence written")
    if header_size(heap.u32(right - 4)) != 8:
        errs.append("right fence's header written")
    heap.chain()
    # A collection keeping the fences and the request gives the rest back,
    # alone (the fences and the request bound it) and whole.
    heap.keep(left, right, got)
    heap.collect()
    heap.chain()
    if rest > 0 and got == block:
        after = heap.free_list()
        if after != [block + _span(request)] or heap.end(after[0]) != right - 4:
            errs.append(f"after a collection the free list is {after}")
    return errs


@pytest.mark.parametrize("freed", range(129))
def test_every_request_against_a_freed_block(freed: int) -> None:
    bad = {request: errs for request in range(65)
           if (errs := _request_against_freed(freed, request))}
    assert not bad, bad


@pytest.mark.parametrize("freed, asked", [(9, 12), (1, 4), (17, 20), (97, 100)])
def test_repro_a_request_of_the_freed_span_reuses_it(freed: int, asked: int) -> None:
    """A lone freed block's header states its whole payload, so a request
    longer than the object it held but of the same span fits it."""
    assert _span(freed) == _span(asked)
    assert _request_against_freed(freed, asked) == []


# ---------------------------------------------------------------------------
# A randomised sequence against a model of the allocator
# ---------------------------------------------------------------------------

_SIZES = (0, 1, 4, 5, 8, 9, 12, 16, 17, 20, 24, 40, 64, 100, 256, 800)

#: A word of a block: a pointer to another block, or a value of 0x80000000
#: and up, which no heap address is (the heap is below 2 GiB), so the
#: conservative scan follows exactly the pointers.
_Word = tuple[bool, int]


class _Model:
    """The allocator's behaviour derived from the operations alone.

    ``blocks`` is every allocated block no collection has reclaimed, with
    its size and the words written to it; ``free`` maps each free block to
    its payload; ``top`` is `$heap_ptr`; ``end`` the memory's size;
    ``marked`` the blocks the last collection reached; ``rover`` the free
    block after which the next walk of the free list starts (0: the head),
    ``steps`` the blocks the walks have visited; ``events`` counts the
    paths the allocations took at the end of memory.  Nothing is read from
    the heap except to compare.
    """

    def __init__(self, start: int, end: int) -> None:
        self.start = self.top = start
        self.end = end
        self.blocks: dict[int, tuple[int, list[_Word]]] = {}
        self.free: dict[int, int] = {}
        self.roots: list[int] = []
        self.marked: set[int] = set()
        self.rover = 0
        self.steps = 0
        self.events = dict.fromkeys(
            ("head_find", "collect", "rule_grow", "collect_find", "grow"), 0)

    def reachable(self) -> set[int]:
        seen: set[int] = set()
        todo = list(self.roots)
        while todo:
            block = todo.pop()
            if block in seen:
                continue
            seen.add(block)
            todo.extend(v for is_ptr, v in self.blocks[block][1] if is_ptr)
        return seen

    def _grow_to(self, need: int, event: str) -> None:
        if need > self.end:
            self.events[event] += 1
            self.end += ((need - self.end + 0xFFFF) >> 16) << 16

    def collect(self) -> None:
        """Reclaim what the roots do not reach; every gap between the
        blocks left is one free block, its header its whole payload.  The
        mark bitmap, a bit an 8-byte granule above `$heap_ptr`, always fits
        in the memory there: a collection grows nothing (spec §12.5.4)."""
        assert _need(self.start, self.top) <= self.end, (
            "a collection found no room for its mark bitmap")
        live = self.reachable()
        self.blocks = {b: self.blocks[b] for b in live}
        self.marked = live
        self.free = {}
        self.rover = 0
        at = self.start
        for block in sorted(live):
            if block - 4 > at:
                self.free[at + 4] = block - 4 - at - 4
            at = block - 4 + _span(self.blocks[block][0])
        if self.top > at:
            self.free[at + 4] = self.top - at - 4

    def fitting(self, size: int) -> list[int]:
        return [node for node in sorted(self.free) if self.free[node] >= size]

    def _take(self, node: int, size: int) -> int:
        rest = self.free.pop(node) + 4 - _span(size)
        if rest:
            self.free[node + _span(size)] = rest - 4
        self.rover = max((f for f in self.free if f < node), default=0)
        return node

    def alloc(self, size: int) -> int:
        """The first free block past the rover whose payload fits, split;
        else, the walk having run out, a bump, and the walks start at the
        list's end until the next collection.  When the bump, with the mark
        bitmap's room for the heap it ends, would run past memory: the first
        fitting block from the head up to where the walk started; else a
        collection, the first fitting block of the list it builds; else the
        memory grows by the pages the bump and that room lack.  After that
        collection, before the list is searched, the memory grows until the
        free space from `$gc_heap_start` to the heap's usable end is at
        least `GC_FREE_FRACTION` of the bytes that survived, with the
        bitmap's room past it (spec §12.5.4)."""
        start = self.rover
        for node in sorted(self.free):
            if node > start:
                self.steps += 1
                if self.free[node] >= size:
                    return self._take(node, size)
        self.rover = max(self.free, default=0)
        if _need(self.start, self.top + _span(size)) > self.end:
            for node in sorted(self.free) if start else ():
                if node > start:
                    break
                if self.free[node] >= size:
                    self.events["head_find"] += 1
                    return self._take(node, size)
            assert not self.fitting(size), "the model collects past a fitting block"
            self.events["collect"] += 1
            self.collect()
            live = sum(_span(self.blocks[b][0]) for b in self.marked)
            num, den = GC_FREE_FRACTION
            want = min(self.start + live + -(-live * num // den), HEAP_CEILING)
            self._grow_to(_need(self.start, want), "rule_grow")
            for node in sorted(self.free):
                if self.free[node] >= size:
                    self.events["collect_find"] += 1
                    return self._take(node, size)
            self.rover = max(self.free, default=0)
            self._grow_to(_need(self.start, self.top + _span(size)), "grow")
        self.top += _span(size)
        return self.top - _span(size) + 4


#: The paths an allocation takes at the end of memory, and how often the
#: sequences take each at least (`test_the_sequences_reach_the_end_of_memory`):
#: a fifth of the counts measured when this was written (59 finds by the
#: search from the head, 937 collections, 937 growths by the rule after
#: one, 71 finds after one).  The rule leaves room after every collection,
#: so `$alloc`'s own growth by what a request lacks is reached only when
#: the host refuses the rule's;
#: `test_repro_a_refused_growth_by_the_rule_leaves_growth_by_the_request`
#: takes that path.  A collection grows nothing (spec §12.5.4), and the
#: model asserts at every one that its mark bitmap has room.
_EVENT_FLOORS = {"head_find": 11, "collect": 187, "rule_grow": 187, "collect_find": 14}


def _compare(heap: _Heap, model: _Model) -> None:
    assert heap.heap_ptr == model.top
    assert heap.mem_end == model.end
    assert heap.chain() == sorted([*model.blocks, *model.free])
    free = heap.free_list()
    assert free == sorted(model.free), "the free list is not the model's, in address order"
    for node in free:
        assert heap.u32(node - 4) == header_of_size(model.free[node]), (
            "a free block's header is not its whole payload, unmarked", node)
    for block, (size, words) in model.blocks.items():
        header = heap.u32(block - 4)
        assert header & ~1 == header_of_size(size), (block, header, size)
        assert header & 1 == (block in model.marked), ("mark", block)
        for i, (_, value) in enumerate(words):
            assert heap.u32(block + 4 * i) == value, ("word", block, i)


def _value(rng: random.Random) -> _Word:
    return (False, rng.randrange(0x80000000, 0x100000000))


@kept
def _fresh_heap(spare: int) -> tuple[int, int]:
    """A new harness's heap start and memory size, the model's start."""
    heap = _Heap(spare=spare)
    return heap.start, heap.mem_end


def _spare(seed: int) -> int:
    """The pages a sequence's harness starts with spare: none under
    pressure, so the heap, and the collection's bitmap, stay small."""
    return 0 if seed % 2 else _SPARE_PAGES


def _sequence(seed: int, eager: bool, heap: _Heap | None) -> _Model:
    """Seed *seed*'s sequence, on the model and, when *heap* is given, on
    the heap, compared after every step.  The draws depend on the seed and
    the model alone.  An odd seed's sequence is under pressure: it starts
    with, and before an eighth of its steps adds, a plug, a block kept to
    the end whose words are zeroed (they point at nothing) and which leaves
    little memory above `$heap_ptr`, so its allocations reach the end of
    memory.  There no free block may fit the request at a
    collection or a growth (`_Heap.pressed`), and the heap must match the
    model's search from the head, collection and growth."""
    rng = random.Random(seed)
    start, end = (heap.start, heap.mem_end) if heap else _fresh_heap(_spare(seed))
    model = _Model(start, end)
    plugs: set[int] = set()

    def plug() -> None:
        # Half the plugs leave under 512 bytes below the heap's usable end
        # (the memory's end less the mark bitmap's room), half a few KiB
        # more, so requests both fit what is left and run past it.
        left = rng.randrange(512) + (4096 if rng.random() < 0.5 else 0)
        room = (_usable(model.start, model.end) - model.top - left) & -8
        if room < 16:
            return
        got = alloc(room - 8)
        if heap:
            heap.mem.write(heap.store, bytes(room - 8), got)
        model.blocks[got] = (room - 8, [])
        model.roots.append(got)
        plugs.add(got)

    def alloc(size: int) -> int:
        if eager:
            model.collect()
        want = model.alloc(size)
        if heap is None:
            return want
        got = heap.alloc(size)
        bad = [(kind, asked, fits) for kind, asked, fits in heap.pressed if fits]
        assert not bad, ("a collection (0) or a growth (1) while a free block "
                         "fits the request", bad)
        heap.pressed.clear()
        assert got == want, (size, got, want)
        return got

    if heap:
        _compare(heap, model)
    pressure = seed % 2 == 1
    for step in range(70):
        if heap:
            heap.keep(*model.roots)
        if pressure and (step == 0 or rng.random() < 0.125):
            plug()
            if heap:
                heap.keep(*model.roots)
        op = rng.random()
        if op < 0.55:
            # Under pressure, also a request longer than a plug leaves.
            size = rng.choice(_SIZES + (4000,) if pressure else _SIZES)
            got = alloc(size)
            live = sorted(model.reachable())
            # Pointers go in whole words only; a word the size covers in
            # part, which the scan may or may not read, holds a value.
            words = [(True, rng.choice(live)) if live and i < size // 4
                     and rng.random() < 0.4 else _value(rng)
                     for i in range((size + 3) // 4)]
            for i, (_, value) in enumerate(words):
                if heap:
                    heap.w32(got + 4 * i, value)
            model.blocks[got] = (size, words)
            model.roots.append(got)
        elif op < 0.85 and len(model.roots) > len(plugs):
            droppable = [i for i, r in enumerate(model.roots) if r not in plugs]
            model.roots.pop(droppable[rng.randrange(len(droppable))])
        elif op < 0.92:
            # Rewrite a whole word of a live block: an edge added or dropped.
            live = sorted(model.reachable())
            owners = [b for b in live if model.blocks[b][0] >= 4 and b not in plugs]
            if owners:
                block = rng.choice(owners)
                size, words = model.blocks[block]
                i = rng.randrange(size // 4)
                words[i] = (True, rng.choice(live)) if rng.random() < 0.5 else _value(rng)
                if heap:
                    heap.w32(block + 4 * i, words[i][1])
        else:
            if heap:
                heap.keep(*model.roots)
                heap.collect()
            model.collect()
        if heap:
            heap.keep(*model.roots)
            _compare(heap, model)
    # Every root dropped: the whole heap is one free run, ending at
    # `$heap_ptr`, which the merge's walk must reach.
    model.roots.clear()
    model.collect()
    if heap:
        heap.keep()
        heap.collect()
        _compare(heap, model)
        assert len(model.free) == (heap.heap_ptr > heap.start)
    return model


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("seed", range(300))
def test_a_random_sequence_matches_the_model(seed: int, eager: bool) -> None:
    _sequence(seed, eager, _Heap(eager, _spare(seed)))


def test_the_sequences_reach_the_end_of_memory() -> None:
    """The model alone, over the seeds and both collectors: the sequences
    take every path at the end of memory, so the sequence cells above
    compare each against the heap (`_EVENT_FLOORS`)."""
    events = dict.fromkeys(_Model(0, 0).events, 0)
    for seed in range(300):
        for eager in (False, True):
            for name, count in _sequence(seed, eager, None).events.items():
                events[name] += count
    assert all(events[name] >= floor for name, floor in _EVENT_FLOORS.items()), events


# ---------------------------------------------------------------------------
# The allocator's time: blocks its walks visit, counted in whole programs
# ---------------------------------------------------------------------------

#: Allocation-heavy programs, each `main` returning a value checked below.
#: Appending to the newest version of an array extends it in place
#: (spec §12.5.2), so that program also appends to the version before,
#: which copies it: its sizes are a tenth of the others', and each program
#: still makes as many allocations as its size.
_TIMED = {
    "map_inserts": ("""\
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{{
  let @Map<Int, Int> = map_new();
  let @Map<Int, Int> = array_fold(array_range(0, {n}), @Map<Int, Int>.0, fn(@Map<Int, Int>, @Int -> @Map<Int, Int>) effects(pure) {{ map_insert(@Map<Int, Int>.0, @Int.0, @Int.0) }});
  map_size(@Map<Int, Int>.0)
}}
""", 1, lambda n: n),
    "array_appends": ("""\
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{{
  let @Array<Int> = array_fold(array_range(0, {n}), [0], fn(@Array<Int>, @Int -> @Array<Int>) effects(pure) {{ let @Array<Int> = array_append(@Array<Int>.0, 0 - 1); array_append(@Array<Int>.1, @Int.0) }});
  array_length(@Array<Int>.0)
}}
""", 10, lambda n: n + 1),
    "kept_strings": ("""\
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{{
  let @Array<String> = array_map(array_range(0, {n}), fn(@Int -> @String) effects(pure) {{ int_to_string(@Int.0) }});
  array_length(@Array<String>.0)
}}
""", 1, lambda n: n),
    "mixed_churn": ("""\
private fn len(@Nat -> @Int)
  requires(true) ensures(true) effects(pure)
{{
  string_length(string_repeat("y", @Nat.0))
}}

public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{{
  let @Array<String> = array_map(array_range(0, {n}), fn(@Int -> @String) effects(pure) {{ int_to_string(@Int.0 * 7) }});
  array_fold(array_range(0, {n}), array_length(@Array<String>.0) * 0, fn(@Int, @Int -> @Int) effects(pure) {{ @Int.1 + len(@Int.0 % 300) + string_length(@Array<String>.0[@Int.0]) }})
}}
""", 1, lambda n: sum(i % 300 + len(str(7 * i)) for i in range(n))),
}

_COUNTERS = ("allocs", "walk_steps", "sweep_steps", "collects", "attempts",
             "attempt_lists")


def _counted(source: str) -> tuple[int, dict[str, int]]:
    """Run a pure program's `main` with counters spliced into a copy of
    its allocator and collector: `$alloc`'s calls, the blocks its three
    walks of the free list visit, the blocks the sweep visits, collections,
    collection attempts (an allocation that finds no free block after the
    walk's start and no room to bump), and the free list's length at each
    attempt, counted by a walk of the instrument's own.  Nothing counted
    here is in the compiled module itself."""
    from vera.codegen.api import HOST_BINDERS
    from tests.pipeline import compile as compile_program

    saved = os.environ.pop("VERA_EAGER_GC", None)
    try:
        result = compile_program(source, file="timed.vera").result
    finally:
        if saved is not None:
            os.environ["VERA_EAGER_GC"] = saved
    wat = result.wat

    def bump(name: str) -> str:
        return f"global.get ${name}\ni64.const 1\ni64.add\nglobal.set ${name}\n"

    decls = "".join(f'  (global ${c} (export "{c}") (mut i64) (i64.const 0))\n'
                    for c in _COUNTERS)
    # At an attempt `$node` is dead until the head search sets it.
    attempt = ("global.get $gc_free_head\nlocal.set $node\n"
               "block $cnt_done\nloop $cnt_loop\n"
               "local.get $node\ni32.eqz\nbr_if $cnt_done\n"
               + bump("attempt_lists")
               + "local.get $node\ni32.load\nlocal.set $node\n"
               "br $cnt_loop\nend\nend\n" + bump("attempts"))
    oom = "      ;; OOM.  Before collecting or growing"
    for label, code in (
            ("  (global $gc_free_head", decls + "  (global $gc_free_head"),
            ("    (local $start i32)\n", "    (local $start i32)\n" + bump("allocs")),
            ("loop $fl_loop\n", "loop $fl_loop\n" + bump("walk_steps")),
            ("loop $hd_loop\n", "loop $hd_loop\n" + bump("walk_steps")),
            ("loop $fl2_loop\n", "loop $fl2_loop\n" + bump("walk_steps")),
            (oom, attempt + oom),
            ("loop $sw_loop\n", "loop $sw_loop\n" + bump("sweep_steps")),
            ("    ;; === Phase 3: Sweep", bump("collects") + "    ;; === Phase 3: Sweep")):
        assert wat.count(label) == 1, label
        wat = wat.replace(label, code)
    # A guard against a hang, not a time limit: an allocator that breaks
    # its list can walk it for ever, and the run is ended after a minute.
    config = wasmtime.Config()
    config.epoch_interruption = True
    engine = wasmtime.Engine(config)
    store = wasmtime.Store(engine)
    store.set_epoch_deadline(1)
    linker = wasmtime.Linker(engine)
    module = wasmtime.Module(engine, wat)

    def refuse(*args: int) -> None:
        raise AssertionError(f"the program called a host import: {args}")

    for imported in module.imports:
        if (imported.module, imported.name) == ("vera", "random_bits"):
            continue
        assert isinstance(imported.type, wasmtime.FuncType), imported.name
        linker.define_func(imported.module, imported.name or "", imported.type, refuse)
    HOST_BINDERS["random"](linker, {"random_bits"}, None)  # type: ignore[arg-type]
    exports = linker.instantiate(store, module).exports(store)
    timer = threading.Timer(60, engine.increment_epoch)
    timer.start()
    try:
        value = exports["main"](store)
    finally:
        timer.cancel()
    assert isinstance(value, int)
    counts = {}
    for name in _COUNTERS:
        count = exports[name].value(store)
        assert isinstance(count, int) and count >= 0, (name, count)
        counts[name] = count
    return value, counts


def _assert_the_walks_are_linear(program: str, n: int) -> None:
    """Between two sweeps the walks of the free list start where the last
    one stopped, so each visits a free block once at most, and the one
    that ends each walk is that walk's own: the blocks visited are at most
    the blocks the sweeps visited, which bound every list they built, plus
    one per allocation and one per collection (the walk after it restarts
    at the head).  A collection attempt (no free block after the walk's
    start fits, and the bump would run past memory) adds at most one pass
    of the list: the search from the head up to the walk's start, and,
    when that search takes a block, the walks after it passing again the
    blocks from there to the end.  So the bound adds the list's length at
    each attempt.  A first fit from the head each time is quadratic: on
    the #1676 fold of 100,000 inserts it visited about 4,700 blocks an
    allocation, and `main`'s most-recently-freed-first list 98.  The second
    bound, 16 an allocation, is a measured ceiling with room (at most 14
    on these programs, 4 at 10,000)."""
    source, scale, expected = _TIMED[program]
    size = n // scale
    value, counts = _counted(source.format(n=size))
    assert value == expected(size), (value, expected(size))
    assert counts["allocs"] >= size, counts
    assert counts["attempts"] >= counts["collects"], counts
    assert counts["walk_steps"] <= (
        counts["sweep_steps"] + counts["allocs"] + counts["collects"]
        + counts["attempt_lists"]), counts
    assert counts["walk_steps"] <= 16 * counts["allocs"], counts


@pytest.mark.parametrize("program", sorted(_TIMED))
def test_repro_the_free_list_walks_are_linear(program: str) -> None:
    _assert_the_walks_are_linear(program, 10_000)


@pytest.mark.stress
@pytest.mark.parametrize("program", sorted(_TIMED))
def test_the_free_list_walks_are_linear_at_scale(program: str) -> None:
    _assert_the_walks_are_linear(program, 100_000)
