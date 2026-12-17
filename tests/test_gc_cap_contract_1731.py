"""What a memory cap guarantees, and that a collection allocates no memory
(spec §12.5.4, part of #1731).

The contract, as the spec states it:

1. **A collection allocates no memory.**  The allocator keeps the mark
   bitmap's room above `$heap_ptr` in memory at all times (`$gc_heap_need`
   in `vera/codegen/assembly.py`), so `$gc_collect` never grows memory, and
   `$alloc` raises `heap_exhausted` only after the collection it ran has
   finished, when the growth its request needs is refused.
2. **The bound.**  Memory ends at most at the page that holds the largest
   of its size at the start, the rule's end (`$gc_heap_start` plus twice
   the most bytes a collection kept, at most 2^31) with the bitmap's room,
   and the highest `$heap_ptr` with the bitmap's room.
3. **Under a cap.**  A run completes under any cap at or above the memory
   its uncapped run ends with, and does exactly what that run does.  Below
   that it completes, with the same output, or stops with `heap_exhausted`,
   never from inside a collection; which one is not monotone in the cap.

The instrument asserts the branch's own contract over seeded allocation
sequences (`tests/gc_cap_sequences.py`), some of them extending values by
`$extend` (spec §12.5.2) among the allocations, run on the module's own allocator
under a wasmtime store limit: (a) no `memory.grow` reachable from
`$gc_collect` in the emitted WAT, the harness modules' and every corpus
program's; (b) capped at its uncapped final pages, a sequence does exactly
what it did uncapped: the same blocks, the same output and the same work
counters; (c) its uncapped memory is within the bound, computed here from
the spec's formula, not from the module's; (d) at every cap below that,
down to the first that traps, and at three more below, the run completes
with the same output or traps `heap_exhausted` from an allocation that
collected, outside any collection, with a request that did not fit.  The
same contract is checked for Vera programs on the three hosts: the native
runtime, the WASI 0.2 host and Node.

What it costs, against the allocator before the growth rule, is measured,
not asserted (the pull request's description holds the table);
`test_repro_seed_11_needs_a_page_more_than_before` pins one sequence that
needs a page more, so the cost is written down where the next reader
looks.
"""

from __future__ import annotations

import functools
import json
import os
import random
import re
import subprocess
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from tests.codegen_helpers import _compile_ok
from tests.corpus_helpers import parseable
from tests.gc_cap_sequences import (
    HEAP_EXHAUSTED, PAGE, Harness, Outcome, Sequence, sequence,
)
from tests.node_helpers import harness_command, needs_node
from vera.codegen.assembly import GC_FREE_FRACTION
from vera.heap_layout import HEAP_CEILING

pytestmark = pytest.mark.matrix(decides=["vera/codegen/assembly.py"])

ROOT = Path(__file__).resolve().parent.parent

#: The sequences: seeds 0 to 599 of `tests/gc_cap_sequences.sequence`,
#: and seeds 0 to 199 of its append sequences, which extend values by
#: `$extend` among the allocations and keep older versions beside newer.
SEEDS = range(600)
APPEND_SEEDS = range(200)
CASES = ([pytest.param((seed, False), id=str(seed)) for seed in SEEDS]
         + [pytest.param((seed, True), id=f"appends-{seed}") for seed in APPEND_SEEDS])


def _need(start: int, top: int) -> int:
    """Where memory must end for a heap from *start* to *top*: *top* plus
    the mark bitmap's room, a bit for each 8-byte granule, rounded up to
    a byte (spec §12.5.4, A collection allocates no memory)."""
    return top + (top - start + 63) // 64


def _page(end: int) -> int:
    return -(-end // PAGE) * PAGE


def _compile_counted(source: str) -> str:
    saved = os.environ.get("VERA_WORK_COUNTERS")
    os.environ["VERA_WORK_COUNTERS"] = "1"
    try:
        return _compile_ok(source).wat or ""
    finally:
        if saved is None:
            os.environ.pop("VERA_WORK_COUNTERS", None)
        else:
            os.environ["VERA_WORK_COUNTERS"] = saved


@functools.cache
def _harness() -> Harness:
    return Harness(_compile_counted, _need)


# ---------------------------------------------------------------------------
# (a) No memory.grow reachable from a collection
# ---------------------------------------------------------------------------

_FUNC = re.compile(r"^  \(func \$(\S+)(.*?)(?=^  \(|\Z)", re.S | re.M)
_CALL = re.compile(r"\b(?:return_)?call \$(\S+)")


def _grows_reachable_from_collect(wat: str) -> list[str]:
    """The functions reachable from `$gc_collect` by calls whose bodies
    hold `memory.grow` (comments set aside)."""
    funcs = {m[1]: re.sub(r";;[^\n]*", "", m[2]) for m in _FUNC.finditer(wat)}
    assert "gc_collect" in funcs
    seen: set[str] = set()
    todo = ["gc_collect"]
    while todo:
        name = todo.pop()
        if name in seen or name not in funcs:
            continue
        seen.add(name)
        todo.extend(_CALL.findall(funcs[name]))
    return sorted(name for name in seen if "memory.grow" in funcs[name])


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
def test_no_memory_grow_is_reachable_from_a_collection(eager: bool,
                                                       monkeypatch: pytest.MonkeyPatch) -> None:
    if eager:
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    harness = Harness(_compile_counted, _need)
    for pad in (0, 52000):
        harness.module(pad)
        assert _grows_reachable_from_collect(harness.wats[pad]) == [], pad
        assert "memory.grow" in harness.wats[pad]  # the allocator still grows


def test_no_memory_grow_is_reachable_from_a_collection_in_the_corpus() -> None:
    """Every example and conformance program that compiles with the
    collector, the wrapper table's Phase 2c among them."""
    paths = parseable(sorted((ROOT / "examples").glob("*.vera"))
                      + sorted((ROOT / "tests" / "conformance").glob("*.vera")))
    collecting = 0
    for path in paths:
        compiled = pipeline.compile(path, file=str(path))
        if not compiled.ok or "(func $gc_collect" not in compiled.wat:
            continue
        collecting += 1
        assert _grows_reachable_from_collect(compiled.wat) == [], path.name
    assert collecting >= 100, collecting


# ---------------------------------------------------------------------------
# (b), (c), (d) over the sequences
# ---------------------------------------------------------------------------

@functools.cache
def _uncapped(case: tuple[int, bool]) -> Outcome:
    out = _harness().run(sequence(*case), None)
    assert out.completed and out.output == out.expected, case
    return out


def _bound(out: Outcome) -> int:
    """The spec's bound on where memory ends (spec §12.5.4, the rule
    bounds memory), from what the run reports."""
    num, den = GC_FREE_FRACTION
    start = out.heap_start
    rule = min(start + out.live_max + -(-out.live_max * num // den), HEAP_CEILING)
    return max(out.start_pages * PAGE, _page(_need(start, rule)),
               _page(_need(start, out.heap_ptr)))


@pytest.mark.parametrize("case", CASES)
def test_capped_at_its_uncapped_size_a_run_is_the_same_run(case: tuple[int, bool]) -> None:
    free = _uncapped(case)
    capped = _harness().run(sequence(*case), free.pages)
    assert capped.completed, capped.trap
    assert capped.returned == free.returned
    assert capped.output == free.output == free.expected
    assert capped.work == free.work and capped.pages == free.pages


@pytest.mark.parametrize("case", CASES)
def test_memory_ends_within_the_bound(case: tuple[int, bool]) -> None:
    out = _uncapped(case)
    assert out.pages * PAGE <= _bound(out), (out.pages, _bound(out) // PAGE, out.live_max)


def _check_capped(seq: Sequence, out: Outcome, cap: int) -> None:
    """A capped run either completes with its stamps intact or stops with
    `heap_exhausted` raised by an allocation that collected, outside any
    collection, whose request did not fit under the cap."""
    if out.completed:
        assert out.output == out.expected, (seq.seed, cap)
        return
    trap = out.trap
    if trap is None:  # refused before the sequence began
        assert out.start_pages == 0 or out.pages < out.start_pages, (seq.seed, cap)
        return
    assert trap.code == HEAP_EXHAUSTED, (seq.seed, cap, trap)
    assert not trap.in_collection, (seq.seed, cap, trap)
    assert trap.collections >= 1, (seq.seed, cap, trap)
    assert trap.need > cap * PAGE and trap.memory <= cap * PAGE, (seq.seed, cap, trap)


@pytest.mark.parametrize("case", CASES)
def test_below_its_uncapped_size_a_run_completes_or_runs_out_in_an_allocation(
        case: tuple[int, bool]) -> None:
    seed = case[0]
    seq = sequence(*case)
    top = _uncapped(case).pages
    caps: list[int] = []
    cap = top - 1
    while cap >= 1:
        caps.append(cap)
        out = _harness().run(seq, cap)
        _check_capped(seq, out, cap)
        if not out.completed:
            break
        cap -= 1
    rng = random.Random(seed)
    for cap in sorted({rng.randrange(1, max(2, cap)) for _ in range(3)}):
        _check_capped(seq, _harness().run(seq, cap), cap)
    assert caps, case


# ---------------------------------------------------------------------------
# (e) The review's sequence, and the cost written down
# ---------------------------------------------------------------------------

#: The review's sequence (pull request #2035): a module whose heap starts
#: at 98304 with four pages, a block of 131068 bytes kept, 40000 bytes
#: allocated, the roots cleared, then 8000 bytes sixteen times.
_REVIEW = Sequence(-1, 0, 2, (("alloc", 131068, 1), ("alloc", 40000, 0),
                              ("clear", 0, 0)) + (("alloc", 8000, 0),) * 16)


def test_repro_the_reviews_sequence_completes_at_six_pages() -> None:
    """The growth rule grew this to six pages after the 40000-byte
    request's collection, so the next collection came at a `$heap_ptr` of
    389504, whose mark bitmap needed a seventh page: the collector itself
    trapped `heap_exhausted` though its sweep would have freed what the
    requests needed.  The bitmap's room is now kept in memory, so the
    collection runs and the sixteenth request reuses a freed block."""
    out = _harness().run(_REVIEW, 6)
    assert out.start_pages == 4 and out.heap_start == 98304
    assert out.completed, out.trap


#: The review's sequence as a Vera program: the 131068-byte string kept
#: while the 40000-byte one is built, then sixteen of 8000 with nothing kept.
_REVIEW_PROGRAM = """\
private fn phase1(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @String = string_repeat("a", 131068);
  string_length(string_repeat("b", 40000)) + string_length(@String.0)
}

private fn one(@Nat -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_repeat("c", 8000))
}

private fn phase2(@Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then { 0 } else { one(@Nat.0) + phase2(@Nat.0 - 1) }
}

public fn main(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  phase1(()) + phase2(16)
}
"""
_REVIEW_VALUE = 131068 + 40000 + 16 * 8000


@functools.cache
def _program(source: str):
    compiled = pipeline.compile(source, file="capped.vera")
    assert compiled.ok, compiled
    return compiled.result


def _capped_store(pages: int | None, seen: list[wasmtime.Store]):
    real = wasmtime.Store

    class Capped(real):  # type: ignore[misc, valid-type]
        def __init__(self, *args: object, **kwargs: object) -> None:
            super().__init__(*args, **kwargs)
            if pages is not None:
                self.set_limits(memory_size=pages * PAGE)
            seen.append(self)

    return real, Capped


def _native(result, pages: int | None) -> tuple[object, int]:
    """(the value, or the trap kind's description) and the pages memory
    ended with, on the native runtime under a store limit of *pages*."""
    seen: list[wasmtime.Store] = []
    memories: list[tuple[wasmtime.Store, wasmtime.Memory]] = []
    real_store, capped = _capped_store(pages, seen)
    real_instantiate = wasmtime.Linker.instantiate

    def instantiate(linker, store, module):  # type: ignore[no-untyped-def]
        instance = real_instantiate(linker, store, module)
        memory = instance.exports(store).get("vera.memory")
        if isinstance(memory, wasmtime.Memory):
            memories.append((store, memory))
        return instance

    wasmtime.Store = capped  # type: ignore[misc]
    wasmtime.Linker.instantiate = instantiate  # type: ignore[method-assign]
    try:
        ran = pipeline.run(result, "main")
        value: object = (ran.execution.value if ran.trap is None
                         else str(ran.trap).splitlines()[0])
    except wasmtime.WasmtimeError:  # a cap below the module's own memory
        return "refused", 0
    finally:
        wasmtime.Store = real_store  # type: ignore[misc]
        wasmtime.Linker.instantiate = real_instantiate  # type: ignore[method-assign]
    store, memory = memories[-1]
    return value, memory.data_len(store) // PAGE


def _wasi(result, pages: int) -> object:
    from vera.runtime.traps import WasmTrapError
    from vera.runtime.wasi_host import execute_wasi_p2
    real_store, capped = _capped_store(pages, [])
    wasmtime.Store = capped  # type: ignore[misc]
    try:
        return execute_wasi_p2(result).value  # type: ignore[arg-type]
    except WasmTrapError as trap:
        return str(trap).splitlines()[0]
    except wasmtime.WasmtimeError:  # a cap below the component's memory
        return "refused"
    finally:
        wasmtime.Store = real_store  # type: ignore[misc]


def _node(result, pages: int, tmp_path: Path) -> object:
    wasm = tmp_path / f"capped_{pages}.wasm"
    wasm.write_bytes(result.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm, "--fn", "main",
                        flags=(f"--wasm-max-mem-pages={pages}",)),
        capture_output=True, text=True, encoding="utf-8", timeout=300, check=False)
    assert proc.returncode == 0, proc.stderr[-2000:]
    out = json.loads(proc.stdout)
    return out["value"] if out["error"] is None else out["trapKind"]


def test_repro_the_reviews_program_completes_at_six_pages_natively() -> None:
    assert _native(_program(_REVIEW_PROGRAM), 6)[0] == _REVIEW_VALUE


def test_repro_the_reviews_program_completes_at_seven_pages_under_wasi() -> None:
    assert _wasi(_program(_REVIEW_PROGRAM), 7) == _REVIEW_VALUE


@needs_node
def test_repro_the_reviews_program_completes_at_six_pages_in_node(tmp_path: Path) -> None:
    assert _node(_program(_REVIEW_PROGRAM), 6, tmp_path) == _REVIEW_VALUE


#: Seed 11's sequence, shrunk to the four allocations that show the cost.
_SEED_11 = Sequence(11, 52000, 0, (("alloc", 183970, 1), ("alloc", 65530, 0),
                                   ("alloc", 65525, 1), ("alloc", 296797, 0)))


def test_repro_seed_11_needs_a_page_more_than_before() -> None:
    """The cost of the growth rule, written down.  The heap starts at
    147456.  After the 65530-byte request's collection, the rule grows
    memory to twice what survived, so the 65525-byte request bumps past
    the dead 65530-byte block instead of collecting it and reusing it, as
    the allocator before the rule did.  The 296797-byte request fits no
    hole that leaves, and memory ends a page higher: this run needs 12
    pages where it needed 11.  The collector moves no block, so where
    blocks land decides the pages a run needs (spec §12.5.4).  At 11 pages
    it stops as the contract says: `heap_exhausted` from the allocation,
    after its collection, outside it."""
    harness = _harness()
    assert harness.run(_SEED_11, None).pages == 12
    assert harness.run(_SEED_11, 12).completed
    out = harness.run(_SEED_11, 11)
    assert not out.completed
    _check_capped(_SEED_11, out, 11)


# ---------------------------------------------------------------------------
# The contract on the three hosts, for Vera programs
# ---------------------------------------------------------------------------

#: An array of 32,000 strings by `array_map`, then folded: its uncapped run
#: grows memory by the rule well past what it needs.
_ARRAY_MAP = """\
public fn main(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<String> = array_map(array_range(0, 32000), fn(@Int -> @String) effects(pure) { int_to_string(@Int.0 * 7919) });
  array_fold(@Array<String>.0, 0, fn(@Int, @String -> @Int) effects(pure) { @Int.0 + string_length(@String.0) })
}
"""
_ARRAY_MAP_VALUE = sum(len(str(i * 7919)) for i in range(32000))

_HOST_PROGRAMS = {"array_map": (_ARRAY_MAP, _ARRAY_MAP_VALUE),
                  "review": (_REVIEW_PROGRAM, _REVIEW_VALUE)}


@functools.cache
def _native_pages(name: str) -> int:
    source, value = _HOST_PROGRAMS[name]
    got, pages = _native(_program(source), None)
    assert got == value
    return pages


def _walk_down(run, top: int, value: object, exhausted: str) -> int:
    """Run at caps from *top* down until one does not complete: every run
    before it gives *value*, that one stops with *exhausted*.  The cap it
    stopped at."""
    for cap in range(top, 1, -1):
        got = run(cap)
        if got != value:
            assert got == exhausted, (cap, got)
            return cap
    raise AssertionError(f"no cap from {top} down stops the program")


@pytest.mark.parametrize("name", sorted(_HOST_PROGRAMS))
def test_natively_a_program_completes_at_its_uncapped_size_and_below_completes_or_runs_out(
        name: str) -> None:
    source, value = _HOST_PROGRAMS[name]
    top = _native_pages(name)
    assert _native(_program(source), top) == (value, top)
    _walk_down(lambda cap: _native(_program(source), cap)[0], top - 1, value,
               "Heap exhausted")


@needs_node
@pytest.mark.parametrize("name", sorted(_HOST_PROGRAMS))
def test_in_node_a_program_completes_at_its_uncapped_size_and_below_completes_or_runs_out(
        name: str, tmp_path: Path) -> None:
    """Node runs the same module, and neither host grows memory itself or
    allocates for a `main` that takes and prints nothing, so its uncapped
    size is the native runtime's, and so is the cap it first stops at."""
    source, value = _HOST_PROGRAMS[name]
    top = _native_pages(name)
    stop = _walk_down(lambda cap: _native(_program(source), cap)[0], top, value,
                      "Heap exhausted")
    assert _walk_down(lambda cap: _node(_program(source), cap, tmp_path), top, value,
                      "heap_exhausted") == stop


@pytest.mark.parametrize("name", sorted(_HOST_PROGRAMS))
def test_under_wasi_a_capped_program_completes_or_runs_out(name: str) -> None:
    """The component's memory starts larger by the adapter's arena, and
    the host exposes no memory size, so the walk starts a few pages past
    the native size: it completes there, and below it completes until it
    stops with `heap_exhausted`."""
    source, value = _HOST_PROGRAMS[name]
    top = _native_pages(name) + 4
    assert _wasi(_program(source), top) == value
    _walk_down(lambda cap: _wasi(_program(source), cap), top, value, "Heap exhausted")
