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
heap's free space (its bytes from `$gc_heap_start` to the heap's usable
end, the end of memory less the mark bitmap's room, that no surviving
block holds) is less than the bytes that survived, memory grows until it
is not, never past the heap ceiling; a growth the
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
is short of them, and collections after which memory grew past what the
rule, with the bitmap's room, and the memory already there need.  Every cell runs a program that builds a value the way
programs do without appending to an accumulator, at two sizes eight times
apart, and asserts at the larger size the collector's bytes (walked plus
marked) per allocated byte under `GC_PER_ALLOC`, the allocation's growth
between the sizes under `ALLOC_GROWTH`, and the probe's two counts zero.
The `String` hash's key import is bound to a constant, so every count is a
function of the program alone.

What a memory cap guarantees, and that a collection allocates no memory,
is `tests/test_gc_cap_contract_1731.py`'s; the 2 GiB heap ceiling is
here.  Under `VERA_EAGER_GC=1` the collection before every
allocation is not followed by the rule; only the collection `$alloc` runs
when memory runs out is.
"""

from __future__ import annotations

import os
import threading

import pytest
import wasmtime

from tests import pipeline
from tests.kept import kept
from vera.codegen.assembly import header_size
from vera.heap_layout import HEAP_CEILING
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
    # A string built by n appends of a piece to the newest version.
    "string_appends": ("""\
public fn main(-> @Int)
""" + _HEAD + """\
{{
  string_length(array_fold(array_range(0, {n}), "", fn(@String, @Int -> @String) effects(pure) {{ string_concat(@String.0, "abcdefgh") }}))
}}
""", lambda n: 8 * n),
    # An `Array<Int>` built by n appends to the newest version, then summed.
    "int_array_appends": ("""\
public fn main(-> @Int)
""" + _HEAD + """\
{{
  let @Array<Int> = array_fold(array_range(0, {n}), array_range(0, 0), fn(@Array<Int>, @Int -> @Array<Int>) effects(pure) {{ array_append(@Array<Int>.0, @Int.0 * 3) }});
  array_fold(@Array<Int>.0, 0, fn(@Int, @Int -> @Int) effects(pure) {{ @Int.0 + @Int.1 }})
}}
""", lambda n: 3 * n * (n - 1) // 2),
    # An `Array<String>` built by n appends to the newest version, each
    # element a string of its own, then measured.
    "string_array_appends": ("""\
public fn main(-> @Int)
""" + _HEAD + """\
{{
  let @Array<String> = array_fold(array_range(0, {n}), array_map(array_range(0, 0), fn(@Int -> @String) effects(pure) {{ "" }}), fn(@Array<String>, @Int -> @Array<String>) effects(pure) {{ array_append(@Array<String>.0, int_to_string(@Int.0 * 7919)) }});
  array_fold(@Array<String>.0, 0, fn(@Int, @String -> @Int) effects(pure) {{ @Int.0 + string_length(@String.0) }})
}}
""", lambda n: sum(len(str(i * 7919)) for i in range(n))),
}

#: A cell's sizes: n and FACTOR * n.
SIZES = {"array_map": 4000, "map_fold": 4000, "deep_list": 250,
         "churn": 4000, "map_join": 4000, "string_appends": 2000,
         "int_array_appends": 2000, "string_array_appends": 2000}

#: The probe: `$probe_pre` before the collection `$alloc` runs records the
#: memory's end; `$probe_post`, after it and the growth that follows, walks
#: the heap's blocks from `$gc_heap_start` to `$heap_ptr` (each spans
#: `align_up(size + 4, 8)` bytes from its header) and sums the spans of the
#: ones whose header carries the mark the collection left, the bytes that
#: survived.  The rule's end is `$gc_heap_start` plus those bytes plus
#: NUM / DEN of them, at most `HEAP_CEILING`, and its memory that end plus
#: the mark bitmap's room for a heap ending there (a bit an 8-byte granule,
#: rounded up to a byte), the formula written here from spec §12.5.4.
#: `probe.short` counts collections after which memory is short of that;
#: `probe.over` collections after which memory is past the page that holds
#: the larger of that and the end before the collection.  `probe.max_live`
#: is the most bytes that survived any collection.  A header's size is
#: read by the module's own reader (`header_size`, spec §12.5.2).
_HEADER_SIZE = header_size("      ")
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
{_HEADER_SIZE}      i32.const 11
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
    ;; want: the heap's usable end the rule asks for, heap_start + live
    ;; + ceil(live * NUM / DEN), at most HEAP_CEILING; need: want plus
    ;; the mark bitmap's room, a bit an 8-byte granule rounded up to a
    ;; byte (spec §12.5.4), written here, not called from the module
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
    local.tee $need
    i64.const {HEAP_CEILING}
    i64.gt_u
    if
      i64.const {HEAP_CEILING}
      local.set $need
    end
    local.get $need
    local.get $need
    global.get $gc_heap_start
    i64.extend_i32_u
    i64.sub
    i64.const 63
    i64.add
    i64.const 6
    i64.shr_u
    i64.add
    local.set $need
    ;; short: the usable end is short of want, so memory of need
    local.get $end
    local.get $need
    i64.lt_u
    if
      global.get $probe_short
      i32.const 1
      i32.add
      global.set $probe_short
    end
    ;; over: memory past the page that holds the larger of need and the
    ;; end before the collection
    global.get $probe_before
    i64.extend_i32_u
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
        if (imported.module, imported.name) == ("vera", "random_bits"):
            linker.define_func("vera", "random_bits", imported.type, lambda: _HASH_KEY)
        else:
            linker.define_func(imported.module, imported.name or "", imported.type, refuse)
    return linker.instantiate(store, module).exports(store)


@kept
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


def test_the_growth_stops_at_the_heap_ceiling() -> None:
    """With 1.5 GiB surviving, the rule asks for a heap 3 GiB past its
    start; it stops at the 2 GiB ceiling (`HEAP_CEILING`), so memory ends
    at the page that holds the ceiling plus the mark bitmap's room for a
    heap ending there.  Nothing is written to the memory grown."""
    wat = _compile(PROGRAMS["array_map"][0].format(n=10), counters=False).wat  # type: ignore[union-attr]
    wat = (wat.rstrip()[:-1]
           + '  (export "dbg.live" (global $gc_live))\n'
           + '  (export "dbg.grow" (func $gc_grow_heap))\n'
           + '  (export "dbg.start" (global $gc_heap_start))\n)')
    config = wasmtime.Config()
    config.wasm_exceptions = True
    engine = wasmtime.Engine(config)
    store = wasmtime.Store(engine)
    exports = _instantiate(wat, store, engine)
    exports["dbg.live"].set_value(store, 3 << 29)
    exports["dbg.grow"](store)
    start = exports["dbg.start"].value(store)
    need = HEAP_CEILING + (HEAP_CEILING - start + 63) // 64
    assert exports[runtime_export("memory")].data_len(store) == -(-need // _PAGE) * _PAGE
