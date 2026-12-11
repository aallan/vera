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
  payload fits, split, or a bump), the free list in address order with each
  block's whole payload in its header, the free list after a collection
  (exactly the gaps between the reachable blocks, each one block),
  `$heap_ptr`, and which headers carry the mark (exactly the blocks that survived the last collection).
  Comparing the free list after every allocation, not only after a
  collection, sees a split's rest lost from the list at the step it is lost,
  before the next sweep would reclaim it.  Each sequence ends with every
  root dropped and a collection: the heap is then one free run to
  `$heap_ptr`.
"""

from __future__ import annotations

import functools
import os
import random
import re
import struct
import threading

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

#: Pages grown at the start of every harness, so no allocation in a cell
#: reaches the end of memory and runs the collection `$alloc` runs there,
#: which the model does not take.  A sequence allocates at most 70 blocks
#: of at most 808 bytes.
_SPARE_PAGES = 4


def _span(size: int) -> int:
    return (size + 11) & -8


@functools.cache
def _harness(eager: bool) -> tuple[wasmtime.Engine, wasmtime.Module]:
    """The harness module, compiled once per collector mode."""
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
    wat = wat.rstrip()
    assert wat.endswith(")")
    engine = wasmtime.Engine()
    return engine, wasmtime.Module(engine, wat[:-1] + _EXPORTS + ")")


class _Heap:
    """The harness module's allocator, collector and memory."""

    def __init__(self, eager: bool = False) -> None:
        engine, module = _harness(eager)
        self.store = wasmtime.Store(engine)
        e = instantiate_with_trap_signal(self.store, module).exports(self.store)
        self.mem = e["vera.memory"]
        self.mem.grow(self.store, _SPARE_PAGES)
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

    def w32(self, addr: int, value: int) -> None:
        self.mem.write(self.store, struct.pack("<I", value), addr)

    def alloc(self, size: int) -> int:
        ptr = self._alloc(self.store, size)
        assert isinstance(ptr, int)
        return ptr

    def keep(self, *roots: int) -> None:
        """The shadow stack holds exactly *roots*."""
        self.roots = list(roots)
        for i, root in enumerate(self.roots):
            self.w32(self.stack_base + 4 * i, root)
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

    def end(self, ptr: int) -> int:
        """The address just past the block at *ptr*, by its header."""
        return ptr - 4 + _span(self.size(ptr))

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
def heap() -> _Heap:
    return _Heap()


def test_a_new_harness_has_an_empty_heap(heap: _Heap) -> None:
    """The model's starting state: no block, no free list."""
    assert heap.heap_ptr == heap.start and heap.free_list() == []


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
        if heap.u32(got - 4) != request << 1:
            errs.append(f"handed-out header {heap.u32(got - 4):#x}")
        want = [block + _span(request)] if rest else []
        if heap.free_list() != want:
            errs.append(f"free list {heap.free_list()} is not {want}")
        if rest:
            node = want[0]
            if heap.u32(node - 4) != (rest - 4) << 1 or heap.u32(node) != 0:
                errs.append(f"rest header {heap.u32(node - 4):#x}, link {heap.u32(node)}")
        if heap.heap_ptr != top:
            errs.append("the heap grew")
    elif got == block or heap.free_list() != [block]:
        errs.append("a block too small was used")
    if heap.mem.read(heap.store, left, left + 8) != b"\xaa" * 8:
        errs.append("left fence written")
    if heap.mem.read(heap.store, right, right + 8) != b"\xbb" * 8:
        errs.append("right fence written")
    if heap.u32(right - 4) >> 1 != 8:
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
    its payload; ``top`` is `$heap_ptr`; ``marked`` the blocks the last
    collection reached; ``rover`` the free block after which the next walk
    of the free list starts (0: the head), ``steps`` the blocks the walks
    have visited.  Nothing is read from the heap except to compare.
    """

    def __init__(self, start: int) -> None:
        self.start = self.top = start
        self.blocks: dict[int, tuple[int, list[_Word]]] = {}
        self.free: dict[int, int] = {}
        self.roots: list[int] = []
        self.marked: set[int] = set()
        self.rover = 0
        self.steps = 0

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

    def collect(self) -> None:
        """Reclaim what the roots do not reach; every gap between the
        blocks left is one free block, its header its whole payload."""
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

    def alloc(self, size: int) -> int:
        """The first free block past the rover whose payload fits, split;
        else a bump, and the walks start at the list's end until the next
        collection."""
        for node in sorted(self.free):
            if node <= self.rover:
                continue
            self.steps += 1
            if self.free[node] >= size:
                rest = self.free.pop(node) + 4 - _span(size)
                if rest:
                    self.free[node + _span(size)] = rest - 4
                self.rover = max((f for f in self.free if f < node), default=0)
                return node
        self.rover = max(self.free, default=0)
        self.top += _span(size)
        return self.top - _span(size) + 4


def _compare(heap: _Heap, model: _Model) -> None:
    assert heap.heap_ptr == model.top
    assert heap.chain() == sorted([*model.blocks, *model.free])
    free = heap.free_list()
    assert free == sorted(model.free), "the free list is not the model's, in address order"
    for node in free:
        assert heap.u32(node - 4) == model.free[node] << 1, (
            "a free block's header is not its whole payload, unmarked", node)
    for block, (size, words) in model.blocks.items():
        header = heap.u32(block - 4)
        assert header >> 1 == size, (block, header >> 1, size)
        assert header & 1 == (block in model.marked), ("mark", block)
        for i, (_, value) in enumerate(words):
            assert heap.u32(block + 4 * i) == value, ("word", block, i)


def _value(rng: random.Random) -> _Word:
    return (False, rng.randrange(0x80000000, 0x100000000))


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("seed", range(300))
def test_a_random_sequence_matches_the_model(seed: int, eager: bool) -> None:
    rng = random.Random(seed)
    heap = _Heap(eager)
    model = _Model(heap.start)
    _compare(heap, model)
    for _ in range(70):
        op = rng.random()
        if op < 0.55:
            size = rng.choice(_SIZES)
            if eager:
                model.collect()
            want = model.alloc(size)
            got = heap.alloc(size)
            assert got == want, (size, got, want)
            live = sorted(model.reachable())
            # Pointers go in whole words only; a word the size covers in
            # part, which the scan may or may not read, holds a value.
            words = [(True, rng.choice(live)) if live and i < size // 4
                     and rng.random() < 0.4 else _value(rng)
                     for i in range((size + 3) // 4)]
            for i, (_, value) in enumerate(words):
                heap.w32(got + 4 * i, value)
            model.blocks[got] = (size, words)
            model.roots.append(got)
        elif op < 0.85 and model.roots:
            model.roots.pop(rng.randrange(len(model.roots)))
        elif op < 0.92:
            # Rewrite a whole word of a live block: an edge added or dropped.
            live = sorted(model.reachable())
            owners = [b for b in live if model.blocks[b][0] >= 4]
            if owners:
                block = rng.choice(owners)
                size, words = model.blocks[block]
                i = rng.randrange(size // 4)
                words[i] = (True, rng.choice(live)) if rng.random() < 0.5 else _value(rng)
                heap.w32(block + 4 * i, words[i][1])
        else:
            heap.keep(*model.roots)
            heap.collect()
            model.collect()
        heap.keep(*model.roots)
        _compare(heap, model)
    # Every root dropped: the whole heap is one free run, ending at
    # `$heap_ptr`, which the merge's walk must reach.
    model.roots.clear()
    heap.keep()
    heap.collect()
    model.collect()
    _compare(heap, model)
    assert len(model.free) == (heap.heap_ptr > heap.start)


# ---------------------------------------------------------------------------
# The allocator's time: blocks its walks visit, counted in whole programs
# ---------------------------------------------------------------------------

#: Allocation-heavy programs, each `main` returning a value checked below.
#: Appending to an array copies it, so that program's sizes are a tenth of
#: the others'; each still makes as many allocations as its size.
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
  let @Array<Int> = array_fold(array_range(0, {n}), [0], fn(@Array<Int>, @Int -> @Array<Int>) effects(pure) {{ array_append(@Array<Int>.0, @Int.0) }});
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

_COUNTERS = ("allocs", "walk_steps", "sweep_steps", "collects")


def _counted(source: str) -> tuple[int, dict[str, int]]:
    """Run a pure program's `main` with counters spliced into a copy of
    its allocator and collector: `$alloc`'s calls, the blocks its two walks
    of the free list visit, the blocks the sweep visits, and collections.
    Nothing counted here is in the compiled module itself."""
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
    for label, code in (
            ("  (global $gc_free_head", decls + "  (global $gc_free_head"),
            ("    (local $node_size i32)\n", "    (local $node_size i32)\n" + bump("allocs")),
            ("loop $fl_loop\n", "loop $fl_loop\n" + bump("walk_steps")),
            ("loop $fl2_loop\n", "loop $fl2_loop\n" + bump("walk_steps")),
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
        if (imported.module, imported.name) == ("vera", "hash_key"):
            continue
        assert isinstance(imported.type, wasmtime.FuncType), imported.name
        linker.define_func(imported.module, imported.name or "", imported.type, refuse)
    HOST_BINDERS["hash"](linker, {"hash_key"}, None)  # type: ignore[arg-type]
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
    at the head).  A first fit from the head each time is quadratic: on the
    #1676 fold of 100,000 inserts it visited about 4,700 blocks an
    allocation, and `main`'s most-recently-freed-first list 98.  The second
    bound, 16 an allocation, is a measured ceiling with room (at most 7 on
    these programs)."""
    source, scale, expected = _TIMED[program]
    size = n // scale
    value, counts = _counted(source.format(n=size))
    assert value == expected(size), (value, expected(size))
    assert counts["allocs"] >= size, counts
    assert counts["walk_steps"] <= (
        counts["sweep_steps"] + counts["allocs"] + counts["collects"]), counts
    assert counts["walk_steps"] <= 16 * counts["allocs"], counts


@pytest.mark.parametrize("program", sorted(_TIMED))
def test_repro_the_free_list_walks_are_linear(program: str) -> None:
    _assert_the_walks_are_linear(program, 10_000)


@pytest.mark.stress
@pytest.mark.parametrize("program", sorted(_TIMED))
def test_the_free_list_walks_are_linear_at_scale(program: str) -> None:
    _assert_the_walks_are_linear(program, 100_000)
