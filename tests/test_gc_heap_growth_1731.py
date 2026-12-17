"""After a collection, the heap has free space in proportion to what
survived it (spec §12.5.4, part of #1731).

`$alloc` (`vera/codegen/assembly.py`, `_emit_alloc`) collects when no free
block fits a request and the bump pointer has reached the end of memory.
Before this it then grew memory by only the pages that one request lacked,
so the bytes a program could allocate before the next collection stayed
about constant while every collection walked the whole heap and marked
everything live: the collector's work was about the heap's size times the
number of collections, quadratic in the size of a value being built.  A
`Map` of 125,000 `String` keys built by inserts and then folded walked and
marked 25 bytes for every byte it allocated, and the ratio grew with the
map.

Now a collection `$alloc` runs is followed by `$gc_grow_heap`: when the
heap's free space (its bytes from `$gc_heap_start` to the end of memory
that no surviving block holds) is less than the bytes that survived,
memory grows until it is not, never past the heap ceiling; a growth the
host refuses leaves the allocation to go on as it did before, growing by
what the request lacks and only then trapping `heap_exhausted`.  The next
collection therefore comes after about as many bytes again as survived
have been allocated (fragmentation aside), and the collector's work per
allocated byte is bounded by a constant.

The instrument counts work, never time.  The module is compiled with the
work counters (`VERA_WORK_COUNTERS`, `WORK_COUNTERS` in
`vera/wasm/helpers.py`), and a probe written here, spliced into `$alloc`
around the collection it runs, walks the heap after the collection and
the growth that follow it and reads, from the mark bits the sweep leaves,
the bytes that survived; it counts collections after which the free space
is short of them, and collections after which memory grew past
what the rule, the collection's own mark bitmap and the memory already
there need.  Every cell runs a program that builds a value the way
programs do without appending to an accumulator, at two sizes eight times
apart, and asserts at the larger size the collector's bytes (walked plus
marked) per allocated byte under `GC_PER_ALLOC`, the allocation's growth
between the sizes under `ALLOC_GROWTH`, and the probe's two counts zero.
The `String` hash's key import is bound to a constant, so every count is a
function of the program alone.

The caps: a program that runs within a memory cap without the rule runs
within it with the rule, on each host that has one (a wasmtime store
limit, under the native and the WASI hosts; Node's page limit; the 2 GiB
heap ceiling), because a growth the cap refuses falls back to what the
request lacks.  Under `VERA_EAGER_GC=1` the collection before every
allocation is not followed by the rule; only the collection `$alloc` runs
when memory runs out is.
"""

from __future__ import annotations

import functools
import json
import os
import subprocess
import threading
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from tests.node_helpers import HARNESS, NODE, needs_node
from vera.runtime import runtime_export
from vera.wasm.helpers import WORK_COUNTERS

pytestmark = pytest.mark.matrix(decides=["vera/codegen/assembly.py"])

#: The two sizes of a cell are FACTOR apart.
FACTOR = 8
#: The collector's bytes, walked plus marked, per allocated byte (a block's
#: span) at a cell's larger size.  Measured with the rule: 1.9 to 4.8 on
#: these cells (the most on `map_join`) and 3.6 on the repro below; with
#: memory grown only by what a request lacks, 6.7 to 16.9 on these cells
#: (the least on `churn`, the most on `deep_list`) and 25 on the repro.
GC_PER_ALLOC = 6.0
#: How much more a cell's larger size may allocate than its smaller:
#: linear is FACTOR, and the persistent map's path copying adds a level of
#: its trie (measured: at most 9.7, on `map_join`).
ALLOC_GROWTH = FACTOR * 1.5

#: The rule's fraction, spec §12.5.4: after a collection `$alloc` runs, the
#: free space is at least NUM / DEN of the bytes that survived it: all of
#: them.
NUM, DEN = 1, 1

_PAGE = 65536

_HEAD = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

#: Each program builds a value of size n and returns a number the test
#: knows; `{n}` is the size.
PROGRAMS: dict[str, tuple[str, object]] = {
    # An array by `array_range` and `array_map`, then read.
    "array_map": ("""\
public fn main(-> @Int)
""" + _HEAD + """\
{{
  let @Array<String> = array_map(array_range(0, {n}), fn(@Int -> @String) effects(pure) {{ int_to_string(@Int.0 * 7919) }});
  array_fold(@Array<String>.0, 0, fn(@Int, @String -> @Int) effects(pure) {{ @Int.0 + string_length(@String.0) }})
}}
""", lambda n: sum(len(str(i * 7919)) for i in range(n))),
    # A persistent map built by inserts of `String` keys, then folded.
    "map_fold": ("""\
public fn main(-> @Int)
""" + _HEAD + """\
{{
  let @Map<String, Int> = map_new();
  let @Map<String, Int> = array_fold(array_range(0, {n}), @Map<String, Int>.0, fn(@Map<String, Int>, @Int -> @Map<String, Int>) effects(pure) {{ map_insert(@Map<String, Int>.0, int_to_string(@Int.0), @Int.0) }});
  array_fold(map_keys(@Map<String, Int>.0), 0, fn(@Int, @String -> @Int) effects(pure) {{
    match map_get(@Map<String, Int>.0, @String.0) {{
      Some(@Int) -> @Int.0 + @Int.1,
      None -> @Int.0
    }}
  }})
}}
""", lambda n: n * (n - 1) // 2),
    # A list built by a recursion as deep as the list is long, each link
    # holding a string of its own.
    "deep_list": ("""\
private data Chain {{
  Link(Int, String, Chain),
  End
}}

private fn build(@Nat -> @Chain)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{{
  if @Nat.0 == 0 then {{ End }} else {{ Link(nat_to_int(@Nat.0), string_repeat("z", 512), build(@Nat.0 - 1)) }}
}}

public fn main(-> @Int)
""" + _HEAD + """\
{{
  match build({n}) {{
    Link(@Int, @String, @Chain) -> @Int.0 + string_length(@String.0),
    End -> 0
  }}
}}
""", lambda n: n + 512),
    # Many short-lived strings beside a large live array of strings.
    "churn": ("""\
private fn len(@Nat -> @Int)
""" + _HEAD + """\
{{
  string_length(string_repeat("y", @Nat.0))
}}

public fn main(-> @Int)
""" + _HEAD + """\
{{
  let @Array<String> = array_map(array_range(0, {n}), fn(@Int -> @String) effects(pure) {{ int_to_string(@Int.0 * 7) }});
  array_fold(array_range(0, {n}), 0, fn(@Int, @Int -> @Int) effects(pure) {{ @Int.1 + len(@Int.0 % 300) + string_length(@Array<String>.0[@Int.0]) }})
}}
""", lambda n: sum(i % 300 + len(str(7 * i)) for i in range(n))),
    # A map of n pieces, joined: the shape of a JSON writer that keeps its
    # pieces in a `Map` and joins them once.
    "map_join": ("""\
public fn main(-> @Int)
""" + _HEAD + """\
{{
  let @Map<Int, String> = map_new();
  let @Map<Int, String> = array_fold(array_range(0, {n}), @Map<Int, String>.0, fn(@Map<Int, String>, @Int -> @Map<Int, String>) effects(pure) {{ map_insert(@Map<Int, String>.0, @Int.0, "abcdefgh") }});
  string_length(string_join(map_values(@Map<Int, String>.0), ""))
}}
""", lambda n: 8 * n),
}

#: A cell's sizes: n and FACTOR * n.
SIZES = {"array_map": 4000, "map_fold": 4000, "deep_list": 250,
         "churn": 4000, "map_join": 4000}

#: The probe: `$probe_pre` before the collection `$alloc` runs records the
#: memory's end; `$probe_post`, after it and the growth that follows, walks
#: the heap's blocks from `$gc_heap_start` to `$heap_ptr` (each spans
#: `align_up(size + 4, 8)` bytes from its header) and sums the spans of the
#: ones whose header carries the mark the collection left, the bytes that
#: survived.  `probe.short` counts collections after which the free space,
#: the memory's end less `$gc_heap_start` less those bytes, is less than
#: NUM / DEN of them; `probe.over` collections after which the memory's end
#: is past the page that holds the largest of: the end before the
#: collection, `$heap_ptr` plus the collection's mark bitmap (a bit an
#: 8-byte granule), and `$gc_heap_start` plus the surviving bytes plus
#: NUM / DEN of them.  `probe.max_live` is the most bytes that survived any
#: collection.
_PROBE = f"""\
  (global $probe_before (mut i32) (i32.const 0))
  (global $probe_checks (export "probe.checks") (mut i32) (i32.const 0))
  (global $probe_short (export "probe.short") (mut i32) (i32.const 0))
  (global $probe_over (export "probe.over") (mut i32) (i32.const 0))
  (global $probe_max_live (export "probe.max_live") (mut i64) (i64.const 0))
  (func $probe_pre
    memory.size
    i32.const 16
    i32.shl
    global.set $probe_before
  )
  (func $probe_post (local $p i32) (local $span i32) (local $live i64)
      (local $end i64) (local $need i64) (local $bitmap i64)
    global.get $gc_heap_start
    local.set $p
    block $done
    loop $walk
      local.get $p
      global.get $heap_ptr
      i32.ge_u
      br_if $done
      local.get $p
      i32.load
      i32.const 1
      i32.shr_u
      i32.const 11
      i32.add
      i32.const -8
      i32.and
      local.set $span
      local.get $p
      i32.load
      i32.const 1
      i32.and
      if
        local.get $live
        local.get $span
        i64.extend_i32_u
        i64.add
        local.set $live
      end
      local.get $p
      local.get $span
      i32.add
      local.set $p
      br $walk
    end
    end
    global.get $probe_checks
    i32.const 1
    i32.add
    global.set $probe_checks
    local.get $live
    global.get $probe_max_live
    i64.gt_u
    if
      local.get $live
      global.set $probe_max_live
    end
    memory.size
    i64.extend_i32_u
    i64.const 16
    i64.shl
    local.set $end
    ;; short: DEN * free < NUM * live
    local.get $end
    global.get $gc_heap_start
    i64.extend_i32_u
    i64.sub
    local.get $live
    i64.sub
    i64.const {DEN}
    i64.mul
    local.get $live
    i64.const {NUM}
    i64.mul
    i64.lt_s
    if
      global.get $probe_short
      i32.const 1
      i32.add
      global.set $probe_short
    end
    ;; need: the largest of the three ends, rounded up to a page
    global.get $probe_before
    i64.extend_i32_u
    local.set $need
    global.get $heap_ptr
    i64.extend_i32_u
    global.get $heap_ptr
    global.get $gc_heap_start
    i32.sub
    i32.const 6
    i32.shr_u
    i32.const 1
    i32.add
    i64.extend_i32_u
    i64.add
    local.tee $bitmap
    local.get $need
    i64.gt_u
    if
      local.get $bitmap
      local.set $need
    end
    global.get $gc_heap_start
    i64.extend_i32_u
    local.get $live
    i64.add
    local.get $live
    i64.const {NUM}
    i64.mul
    i64.const {DEN - 1}
    i64.add
    i64.const {DEN}
    i64.div_u
    i64.add
    local.tee $bitmap
    local.get $need
    i64.gt_u
    if
      local.get $bitmap
      local.set $need
    end
    local.get $end
    local.get $need
    i64.const {_PAGE - 1}
    i64.add
    i64.const -{_PAGE}
    i64.and
    i64.gt_u
    if
      global.get $probe_over
      i32.const 1
      i32.add
      global.set $probe_over
    end
  )
"""

#: Where the probe goes: `$probe_pre` before the collection `$alloc` runs
#: when no free block fits and the bump would pass the end of memory (the
#: eager prefix's collection is indented less), `$probe_post` where the
#: allocation goes on after it.
_COLLECTION = "        call $gc_collect\n"
_AFTER = "      ;; Retry free list after GC\n"


def _with_probe(wat: str) -> str:
    head, rest = wat.split("  (func $alloc_with ", 1)
    alloc, tail = rest.split("\n  )\n", 1)
    assert alloc.count(_COLLECTION) == 1 and alloc.count(_AFTER) == 1
    alloc = alloc.replace(_COLLECTION, "        call $probe_pre\n" + _COLLECTION)
    alloc = alloc.replace(
        _AFTER, "      local.get $collect\n      if\n        call $probe_post\n"
        "      end\n" + _AFTER)
    body = head + "  (func $alloc_with " + alloc + "\n  )\n" + tail
    return body.rstrip()[:-1] + _PROBE + ")"


def _compile(source: str, *, eager: bool = False, counters: bool = True):
    """The program's compile result, with the work counters (and, when
    *eager*, a collection before every allocation)."""
    saved = {k: os.environ.pop(k, None) for k in ("VERA_EAGER_GC", "VERA_WORK_COUNTERS")}
    if eager:
        os.environ["VERA_EAGER_GC"] = "1"
    if counters:
        os.environ["VERA_WORK_COUNTERS"] = "1"
    try:
        compiled = pipeline.compile(source, file="growth.vera")
        assert compiled.ok, compiled
        return compiled.result
    finally:
        for k, v in saved.items():
            os.environ.pop(k, None)
            if v is not None:
                os.environ[k] = v


#: The `String` hash's key, bound to a constant.
_HASH_KEY = 0x5DEECE66D


def _instantiate(wat: str, store: wasmtime.Store, engine: wasmtime.Engine):
    linker = wasmtime.Linker(engine)
    module = wasmtime.Module(engine, wat)

    def refuse(*args: int) -> None:
        raise AssertionError(f"the program called a host import: {args}")

    for imported in module.imports:
        assert isinstance(imported.type, wasmtime.FuncType), imported.name
        if (imported.module, imported.name) == ("vera", "hash_key"):
            linker.define_func("vera", "hash_key", imported.type, lambda: _HASH_KEY)
        else:
            linker.define_func(imported.module, imported.name or "", imported.type, refuse)
    return linker.instantiate(store, module).exports(store)


@functools.cache
def _run(program: str, n: int, eager: bool = False) -> dict[str, int]:
    """Program *program* at size *n*: its work counters, the probe's
    counts, the memory's end and `$gc_heap_start`."""
    source, expected = PROGRAMS[program]
    wat = _with_probe(_compile(source.format(n=n), eager=eager).wat)
    # A guard against a hang, not a time limit: the run is ended after
    # two minutes.
    config = wasmtime.Config()
    config.epoch_interruption = True
    config.wasm_exceptions = True
    engine = wasmtime.Engine(config)
    store = wasmtime.Store(engine)
    store.set_epoch_deadline(1)
    exports = _instantiate(wat + "\n", store, engine)
    timer = threading.Timer(120, engine.increment_epoch)
    timer.start()
    try:
        value = exports["main"](store)
    finally:
        timer.cancel()
    assert value == expected(n), (program, n, value)  # type: ignore[operator]
    out = {name: exports[runtime_export("work." + name)].value(store)
           for name in WORK_COUNTERS}
    for name in ("checks", "short", "over", "max_live"):
        out["probe_" + name] = exports["probe." + name].value(store)
    out["memory"] = exports[runtime_export("memory")].data_len(store)
    out["heap_ptr"] = exports[runtime_export("heap_ptr")].value(store)
    return out


def _collector_per_alloc(counts: dict[str, int]) -> float:
    return (counts["walked_bytes"] + counts["marked_bytes"]) / counts["alloc_bytes"]


@pytest.mark.parametrize("program", sorted(PROGRAMS))
def test_collector_work_is_in_proportion_to_allocation(program: str) -> None:
    small = _run(program, SIZES[program])
    large = _run(program, SIZES[program] * FACTOR)
    assert large["collections"] >= 2, large
    per = _collector_per_alloc(large)
    assert per <= GC_PER_ALLOC, (program, per, large)
    growth = large["alloc_bytes"] / small["alloc_bytes"]
    assert growth <= ALLOC_GROWTH, (program, growth, small, large)


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("program", sorted(PROGRAMS))
def test_after_every_collection_free_space_is_at_least_the_survivors(
        program: str, eager: bool) -> None:
    """The probe's two counts, after every collection `$alloc` runs: no
    free space short of the bytes that survived, and no growth past
    what the rule, the mark bitmap and the memory already there need."""
    n = SIZES[program] * (1 if eager else FACTOR)
    counts = _run(program, n, eager)
    # An eager module can finish inside its first memory, with no
    # collection that ran out of it to check: eager mode collects first.
    assert counts["probe_checks"] >= (0 if eager else 1), counts
    assert counts["probe_short"] == 0, counts
    assert counts["probe_over"] == 0, counts


def test_repro_1731_a_map_of_string_keys_built_and_folded_collects_in_proportion() -> None:
    """A `Map` of 125,000 `String` keys built by inserts and then folded:
    25 collector bytes per allocated byte with the growth that only met
    the request, 3.6 with the rule."""
    counts = _run("map_fold", 125_000)
    assert counts["probe_short"] == 0, counts
    assert _collector_per_alloc(counts) <= GC_PER_ALLOC, counts


def test_eager_mode_collects_before_every_allocation_and_grows_no_more() -> None:
    """`VERA_EAGER_GC=1` collects before every allocation; the rule follows
    only the collection `$alloc` runs when memory runs out, so the eager
    module ends with no more memory than the ordinary one."""
    n = SIZES["churn"]
    eager = _run("churn", n, True)
    ordinary = _run("churn", n)
    assert eager["collections"] >= eager["alloc_calls"], eager
    assert eager["probe_checks"] >= 1 and eager["probe_short"] == 0, eager
    assert eager["memory"] <= ordinary["memory"], (eager, ordinary)


def test_the_counters_are_absent_without_the_switch() -> None:
    """Compiled without `VERA_WORK_COUNTERS`, the module holds no counter;
    with it, every counter is an exported global, and `execute()` returns
    their values."""
    source = PROGRAMS["array_map"][0].format(n=10)  # type: ignore[union-attr]
    plain = _compile(source, counters=False)
    assert "$work_" not in plain.wat and "vera.work." not in plain.wat
    counted = _compile(source)
    from vera.codegen.api import execute
    assert execute(plain, "main").work == {}
    work = execute(counted, "main").work
    assert sorted(work) == sorted(WORK_COUNTERS)
    assert work["alloc_calls"] > 0 and work["alloc_bytes"] >= 16 * work["alloc_calls"]


# ---------------------------------------------------------------------------
# Under a memory cap
# ---------------------------------------------------------------------------

#: The program the cap cells run.  Uncapped, the rule grows its memory past
#: the cap; today's growth, by what each request lacks, fits under it.
_CAPPED = ("array_map", 32_000)


def _fits(wat: str, pages: int) -> bool:
    """Whether *wat*'s `main` returns its value with the memory capped at
    *pages* by the store (a refused growth traps `heap_exhausted`, which
    calls the refused `vera.trap` import)."""
    program, n = _CAPPED
    config = wasmtime.Config()
    config.wasm_exceptions = True
    engine = wasmtime.Engine(config)
    store = wasmtime.Store(engine)
    store.set_limits(memory_size=pages * _PAGE)
    try:
        exports = _instantiate(wat, store, engine)
        return exports["main"](store) == PROGRAMS[program][1](n)  # type: ignore[operator]
    except (AssertionError, wasmtime.WasmtimeError, wasmtime.Trap):
        return False


def _todays_build(counters: bool = False):
    """The capped program compiled with a `$gc_grow_heap` that does
    nothing: memory grows only by what a request lacks, as before the
    rule."""
    import vera.codegen.assembly as assembly
    program, n = _CAPPED
    rule = assembly._gc_grow_heap
    assembly._gc_grow_heap = lambda: "  (func $gc_grow_heap)"
    try:
        return _compile(PROGRAMS[program][0].format(n=n), counters=counters)  # type: ignore[union-attr]
    finally:
        assembly._gc_grow_heap = rule


@functools.cache
def _cap_pages() -> int:
    """The cap: the fewest pages today's build runs in, found by a search."""
    wat = _todays_build().wat
    low, high = 1, 64 * 1024 // 64  # a page fits nothing; 64 MiB fits all
    assert _fits(wat, high)
    while high - low > 1:
        mid = (low + high) // 2
        if _fits(wat, mid):
            high = mid
        else:
            low = mid
    return high


def _wasi_fits(result: object, pages: int) -> bool:
    """Whether the WASI 0.2 host runs *result* to its value with the
    memory capped at *pages*."""
    from vera.runtime.traps import WasmTrapError
    from vera.runtime.wasi_host import execute_wasi_p2
    program, n = _CAPPED
    real = wasmtime.Store

    class Capped(real):  # type: ignore[misc, valid-type]
        def __init__(self, *args: object, **kwargs: object) -> None:
            super().__init__(*args, **kwargs)
            self.set_limits(memory_size=pages * _PAGE)

    wasmtime.Store = Capped  # type: ignore[misc]
    try:
        return execute_wasi_p2(result).value == PROGRAMS[program][1](n)  # type: ignore[arg-type, operator]
    except WasmTrapError as trap:  # a refused growth traps heap_exhausted
        assert "Heap exhausted" in str(trap), trap
        return False
    finally:
        wasmtime.Store = real  # type: ignore[misc]


@functools.cache
def _wasi_cap_pages() -> int:
    """The cap for the WASI host, whose component lays memory out a little
    differently: the fewest pages today's build runs in there, searched
    upwards from the core module's."""
    today = _todays_build()
    for pages in range(_cap_pages(), _cap_pages() + 64):
        if _wasi_fits(today, pages):
            return pages
    raise AssertionError("today's build fits no cap near the core module's")


def test_the_cap_is_below_the_rule_and_above_the_need() -> None:
    """The cap cells' premise: the rule's growth, uncapped, passes the cap
    (so the cap refuses it), and the program fits today's growth under it."""
    program, n = _CAPPED
    assert _run(program, n)["memory"] > _cap_pages() * _PAGE
    assert not _fits(_todays_build().wat, _cap_pages() - 1)


def test_under_a_wasmtime_store_limit_the_program_still_runs(
        monkeypatch: pytest.MonkeyPatch) -> None:
    program, n = _CAPPED
    source, expected = PROGRAMS[program]
    result = _compile(source.format(n=n), counters=False)  # type: ignore[union-attr]
    cap = _cap_pages() * _PAGE
    real = wasmtime.Store

    class Capped(real):  # type: ignore[misc, valid-type]
        def __init__(self, *args: object, **kwargs: object) -> None:
            super().__init__(*args, **kwargs)
            self.set_limits(memory_size=cap)

    monkeypatch.setattr(wasmtime, "Store", Capped)
    from vera.codegen.api import execute
    ran = execute(result, "main")
    assert ran.value == expected(n)  # type: ignore[operator]


def test_under_a_wasmtime_store_limit_the_wasi_component_still_runs() -> None:
    program, n = _CAPPED
    result = _compile(PROGRAMS[program][0].format(n=n), counters=False)  # type: ignore[union-attr]
    assert not _wasi_fits(_todays_build(), _wasi_cap_pages() - 1)
    assert _wasi_fits(result, _wasi_cap_pages())


@needs_node
def test_under_nodes_page_limit_the_program_still_runs(tmp_path: Path) -> None:
    program, n = _CAPPED
    source, expected = PROGRAMS[program]
    result = _compile(source.format(n=n), counters=False)  # type: ignore[union-attr]
    wasm = tmp_path / "capped.wasm"
    wasm.write_bytes(result.wasm_bytes)
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref",
         f"--wasm-max-mem-pages={_cap_pages()}", str(HARNESS), str(wasm),
         "--fn", "main"],
        capture_output=True, text=True, encoding="utf-8", timeout=300, check=False)
    assert proc.returncode == 0, proc.stderr[-2000:]
    out = json.loads(proc.stdout)
    assert out["error"] is None, out
    assert out["value"] == expected(n)  # type: ignore[operator]


def test_the_growth_stops_at_the_heap_ceiling() -> None:
    """With 1.5 GiB surviving, the rule asks for 3 GiB past the heap's
    start; the growth stops at the 2 GiB ceiling (`HEAP_CEILING`), so the
    memory ends there exactly.  Nothing is written to the memory grown."""
    from vera.heap_layout import HEAP_CEILING
    wat = _compile(PROGRAMS["array_map"][0].format(n=10), counters=False).wat  # type: ignore[union-attr]
    wat = (wat.rstrip()[:-1]
           + '  (export "dbg.live" (global $gc_live))\n'
           + '  (export "dbg.grow" (func $gc_grow_heap))\n)')
    config = wasmtime.Config()
    config.wasm_exceptions = True
    engine = wasmtime.Engine(config)
    store = wasmtime.Store(engine)
    exports = _instantiate(wat, store, engine)
    exports["dbg.live"].set_value(store, 3 << 29)
    exports["dbg.grow"](store)
    assert exports[runtime_export("memory")].data_len(store) == HEAP_CEILING
