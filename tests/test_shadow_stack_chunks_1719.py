"""#1719: the GC shadow stack is a chain of chunks, and no fixed region bounds
a program.

The shadow stack was a fixed 16 KiB region, 4,096 roots, and a push that
found it full trapped `unreachable`: a list-building recursion returned at
depth 4,094 and stopped at 4,095 on every host, below the depth the call
stack allows and under the generic kind.  The push was written out four
times (the helper, `$register_wrapper`, the WASI adapter) and each host
carried its own push with its own limit check.

The stack is now a chain of chunks of `GC_STACK_CHUNK` bytes, each aligned
to its size (`gc_shadow_push` in `vera/wasm/helpers.py`).  A push that finds
`$gc_sp` at its chunk's end calls `$gc_push_slow`, which links the next
chunk (a heap block) or reuses one already linked; the value it pushes is
held in `$gc_inflight` across that allocation.  Chunks never move, so a
saved `$gc_sp` stays valid.  The collector's seed scans every chunk before
the one `$gc_sp` is in whole and that one up to `$gc_sp`, marks each
chunk's block without scanning it, and marks a root the worklist has no
room for and records it for #1510's rescan.  The module exports the push,
and the hosts and the WASI adapter call it, so there is one push.

A root the collector misses is a use-after-free, so the instrument is a
matrix over everything that writes or reads the stack: recursion shapes
(a list built by `Cons`, a string built by concatenation, an `array_fold`
accumulator with a closure per frame, `show` over a composite, whose
accumulator lives in a reserved slot, a host built-in that pushes from the
host, `IO.args` and `json_parse`, a `throw` caught across chunks, and a tail
loop at the bottom of a recursion) × every depth from 0 to `N - 1` in one
run, so every chunk boundary is crossed at every phase, with chunks of 32
and 64 bytes (the test makes them small; the shipped size is 16 KiB) × the
hosts (native, Node, and `--target wasi-p2` where the shape compiles there)
× ordinary and eager collection.  Each cell asserts the exact checksum the
test computes from the shape's definition.

The `repro` tests are #1719's program at the shipped chunk size: it returns
at 4,095 and at 6,000 natively, and past the call stack it stops with
`stack_exhausted`, natively and in Node, never `unreachable` or
`host_error`.

Counts and values are asserted, never time.
"""

from __future__ import annotations

import json
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path

import pytest

from tests import pipeline
from vera.wasm import helpers

pytestmark = pytest.mark.matrix(decides=[
    "vera/browser/runtime.mjs",
    "vera/codegen/assembly.py",
    "vera/codegen/wasi.py",
    "vera/runtime/heap.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/calls_handlers.py",
    "vera/wasm/hamt.py",
    "vera/wasm/helpers.py",
])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

#: Depths swept in one run: 0 .. D - 1.
D = 16
#: Padding frames under each depth: 0 .. P - 1.  A padding frame leaves one
#: root live across its call, so `p` frames move where the shape's frames
#: meet a chunk's end by `p` slots; P covers every slot of the largest chunk
#: the matrix uses, so every push a frame makes is, in some cell, the one
#: that finds its chunk full and links the next.
P = 14
MOD = 1_000_000_007
#: `IO.args` in every cell, on every host.
ARGS = ("alpha", "beta", "gamma")

#: The checksum over every (padding, depth) pair, in the shape's own
#: function `depth`.
_SWEEP = """
private data PadL {{ PadN, PadC(Nat, PadL) }}

private fn pad_keep(@PadL, @Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  @Nat.0
}}

private fn pad(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects({e})
{{
  if @Nat.0 == 0 then {{ depth(@Nat.1) }} else {{
    let @PadL = PadC(@Nat.0, PadN);
    pad_keep(@PadL.0, pad(@Nat.1, @Nat.0 - 1))
  }}
}}

private fn go(@Nat, @Nat, @Nat -> @Nat)
  requires(@Nat.1 <= @Nat.2) ensures(true) decreases(@Nat.1) effects({e})
{{
  if @Nat.1 == 0 then {{ @Nat.0 }} else {{
    go(@Nat.2, @Nat.1 - 1,
      (@Nat.0 * 31 + pad((@Nat.2 - @Nat.1) % {d}, (@Nat.2 - @Nat.1) / {d})) % 1000000007)
  }}
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects({e})
{{
  go({n}, {n}, 0)
}}
"""

_LIST = """
private data Lst { Nil, Cons(Nat, Lst) }

private fn build(@Nat -> @Lst)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { Nil } else { Cons(@Nat.0, build(@Nat.0 - 1)) }
}

private fn sum(@Lst, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Lst.0) effects(pure)
{
  match @Lst.0 { Nil -> @Nat.0, Cons(@Nat, @Lst) -> sum(@Lst.0, @Nat.1 + @Nat.0) }
}
"""


def _tri(d: int) -> int:
    return d * (d + 1) // 2


#: name -> (source, the checksum's type, effect row, depth -> value, hosts)
SHAPES: dict[str, tuple[str, str, str, Callable[[int], int], tuple[str, ...]]] = {
    # A list built by `Cons(n, build(n - 1))`: the cell is rooted before the
    # recursive argument is evaluated, a root per frame.
    "list": (_LIST + """
private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  sum(build(@Nat.0), 0)
}
""", "Nat", "pure", _tri, ("native", "node", "wasi")),
    # A string built by concatenation: each frame roots the digits it
    # renders across the recursion and the concatenation's allocation.
    "string": ("""
private fn s(@Nat -> @String)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { "x" } else { string_concat(nat_to_string(@Nat.0), s(@Nat.0 - 1)) }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(s(@Nat.0))
}
""", "Nat", "pure", lambda d: 1 + sum(len(str(i)) for i in range(1, d + 1)),
        ("native", "node", "wasi")),
    # An `array_fold` per frame whose accumulator is the deeper frames' list
    # and whose callback is a closure allocating a cell: the accumulator's
    # slot is written through the address its push captured.
    "fold": ("""
private data L { E, C(Int, L) }

private fn f(@Nat -> @L)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { E } else {
    array_fold(array_range(0, 3), f(@Nat.0 - 1),
      fn(@L, @Int -> @L) effects(pure) { C(@Int.0, @L.0) })
  }
}

private fn sm(@L, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@L.0) effects(pure)
{
  match @L.0 { E -> @Nat.0, C(@Int, @L) -> sm(@L.0, @Nat.0 + 1 + (if @Int.0 == 2 then { 10 } else { 0 })) }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  sm(f(@Nat.0), 0)
}
""", "Nat", "pure", lambda d: 13 * d, ("native", "node", "wasi")),
    # `show` of a data value and of an array per frame: each builds its
    # text in an accumulator rooted in a slot reserved for it.
    "show": ("""
private data P { P2(Nat, Nat) }

private fn g(@Nat -> @String)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { "" } else {
    string_concat(show(P2(@Nat.0, @Nat.0 + 1)),
      string_concat(show([@Nat.0, @Nat.0 + 1, @Nat.0 + 2]), g(@Nat.0 - 1)))
  }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(g(@Nat.0))
}
""", "Nat", "pure",
        lambda d: sum(len(f"P2({i}, {i + 1})") + len(f"[{i}, {i + 1}, {i + 2}]")
                      for i in range(1, d + 1)),
        ("native", "node", "wasi")),
    # A host built-in per frame, its result live across the recursion: the
    # host pushes the array and each string it builds through the module's
    # push, in the Python host, the browser runtime and the WASI adapter.
    "args": ("""
private fn tot(@Array<String>, @Nat, @Nat -> @Nat)
  requires(@Nat.0 <= array_length(@Array<String>.0)) ensures(true)
  decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @Nat.1 } else {
    tot(@Array<String>.0, @Nat.1 + string_length(@Array<String>.0[@Nat.0 - 1]), @Nat.0 - 1)
  }
}

private fn a(@Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(<IO>)
{
  if @Nat.0 == 0 then { 0 } else {
    let @Array<String> = IO.args(());
    a(@Nat.0 - 1) + tot(@Array<String>.0, 0, array_length(@Array<String>.0))
  }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(<IO>)
{
  a(@Nat.0)
}
""", "Nat", "<IO>", lambda d: d * sum(len(x) for x in ARGS), ("native", "node", "wasi")),
    # `json_parse` per frame, the tree live across the recursion: the host
    # walker pushes every node it builds, and an object's members go through
    # the module's `map_from_arrays`, whose map is held in a reserved slot.
    "json": ("""
private fn j(@Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { 0 } else {
    let @Result<Json, String> = json_parse("{\\"k\\":[\\"ab\\",\\"cde\\"],\\"m\\":\\"xyz\\"}");
    j(@Nat.0 - 1) + (match @Result<Json, String>.0 {
      Ok(@Json) -> string_length(json_stringify(@Json.0)),
      Err(@String) -> 0
    })
  }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  j(@Nat.0)
}
""", "Nat", "pure",
        lambda d: d * len(json.dumps({"k": ["ab", "cde"], "m": "xyz"},
                                     separators=(",", ":"))),
        ("native", "node")),
    # A `throw` from the bottom of a recursion whose frames root a list,
    # caught at the top: the handler restores `$gc_sp` across chunks, and
    # the stack is built again over the chunks the throw left linked.
    "throw": (_LIST + """
private fn dive(@Nat, @Lst -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(<Exn<Nat>>)
{
  if @Nat.0 == 0 then { throw(sum(@Lst.0, 0)) } else {
    1 + dive(@Nat.0 - 1, Cons(@Nat.0, @Lst.0))
  }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  let @Nat = handle[Exn<Nat>] { throw(@Nat) -> @Nat.0 } in { dive(@Nat.0, Nil) };
  @Nat.0 + sum(build(@Nat.1), 0)
}
""", "Nat", "pure", lambda d: 2 * _tri(d), ("native", "node", "wasi")),
    # A tail loop that allocates every hop, at the bottom of a recursion
    # rooting a list: each hop restores `$gc_sp`, wherever its chunk is.
    "tail": (_LIST + """
private fn tl(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @Nat.1 } else {
    let @Array<Nat> = [@Nat.0, @Nat.1];
    tl(@Nat.1 + array_length(@Array<Nat>.0), @Nat.0 - 1)
  }
}

private fn down(@Nat -> @Lst)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { Cons(tl(0, 50), Nil) } else { Cons(@Nat.0, down(@Nat.0 - 1)) }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  sum(down(@Nat.0), 0)
}
""", "Nat", "pure", lambda d: _tri(d) + 100, ("native", "node", "wasi")),
}

CHUNKS = (32, 64)


def _source(shape: str) -> str:
    body, _, e, _, _ = SHAPES[shape]
    return body + _SWEEP.format(e=e, d=D, n=P * D)


def _expected(shape: str) -> int:
    value_at = SHAPES[shape][3]
    acc = 0
    for i in range(P * D):
        acc = (acc * 31 + value_at(i % D)) % MOD
    return acc


def _compile(src: str, chunk: int, eager: bool,
             monkeypatch: pytest.MonkeyPatch) -> pipeline.Compiled:
    monkeypatch.setattr(helpers, "GC_STACK_CHUNK", chunk)
    if eager:
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    else:
        monkeypatch.delenv("VERA_EAGER_GC", raising=False)
    compiled = pipeline.compile(src, file="chunks.vera")
    assert compiled.ok, [d.description[:200] for d in compiled.errors]
    return compiled


def _run_node(wasm_bytes: bytes, tmp_path: Path, fn: str = "main",
              fn_args: tuple[str, ...] = ()) -> dict[str, object]:
    wasm = tmp_path / "chunks.wasm"
    wasm.write_bytes(wasm_bytes)
    cmd = [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm),
           "--fn", fn, "--args", ",".join(ARGS)]
    if fn_args:
        cmd += ["--", *fn_args]
    proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                          timeout=300, check=False)
    try:
        out: dict[str, object] = json.loads(proc.stdout)
    except json.JSONDecodeError:
        pytest.fail(f"node gave no JSON: {proc.stdout[-500:]} {proc.stderr[-1500:]}")
    return out


def _value(shape: str, host: str, chunk: int, eager: bool,
           monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> object:
    result = _compile(_source(shape), chunk, eager, monkeypatch).result
    if host == "native":
        ran = pipeline.run(result, "main", [], cli_args=list(ARGS))
        assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
        return ran.execution.value
    if host == "node":
        out = _run_node(result.wasm_bytes, tmp_path)
        assert out["error"] is None, out
        return out["value"]
    from vera.runtime.wasi_host import execute_wasi_p2
    return execute_wasi_p2(result, cli_args=list(ARGS)).value


def _cells() -> list[object]:
    cells = []
    for shape in sorted(SHAPES):
        for host in SHAPES[shape][4]:
            for chunk in CHUNKS:
                for eager in (False, True):
                    marks = ([pytest.mark.skipif(NODE is None, reason="node is not installed")]
                             if host == "node" else [])
                    cells.append(pytest.param(
                        shape, host, chunk, eager, marks=marks,
                        id=f"{shape}-{host}-{chunk}-{'eager' if eager else 'ordinary'}"))
    return cells


@pytest.mark.parametrize(("shape", "host", "chunk", "eager"), _cells())
def test_every_depth_returns_its_value(shape: str, host: str, chunk: int, eager: bool,
                                       monkeypatch: pytest.MonkeyPatch,
                                       tmp_path: Path) -> None:
    assert _value(shape, host, chunk, eager, monkeypatch, tmp_path) == _expected(shape)


def _instances(monkeypatch: pytest.MonkeyPatch) -> list[tuple[object, object]]:
    """Every instance the native host makes from here on, with its store, so
    a test reads the module's memory after the run."""
    import wasmtime
    seen: list[tuple[object, object]] = []
    real = wasmtime.Linker.instantiate

    def instantiate(self: wasmtime.Linker, store: wasmtime.Store,
                    module: wasmtime.Module) -> wasmtime.Instance:
        inst = real(self, store, module)
        seen.append((store, inst))
        return inst

    monkeypatch.setattr(wasmtime.Linker, "instantiate", instantiate)
    return seen


def test_the_sweep_crosses_chunks_at_every_phase(monkeypatch: pytest.MonkeyPatch) -> None:
    """The matrix's premise: at its chunk sizes, the deepest frame of the
    list shape's sweep links at least two heap chunks, so a boundary falls
    between two chunks the module allocated, not only at the static one's
    end, and padding moves it through every slot.  The chain is read off the
    module's memory after the run."""
    import wasmtime
    seen = _instances(monkeypatch)
    for chunk in CHUNKS:
        result = _compile(_source("list"), chunk, False, monkeypatch).result
        ran = pipeline.run(result, "main", [])
        assert ran.ok
        store, inst = seen[-1]
        memory = inst.exports(store)["vera.memory"]
        assert isinstance(memory, wasmtime.Memory)
        base_text = result.wat.split("(global $gc_stack_base i32 (i32.const ", 1)[1]
        base = int(base_text.split(")", 1)[0])
        # Count the chunks the chain links: the deepest frame's roots.
        linked, at = 0, base
        while True:
            nxt = int.from_bytes(memory.read(store, at, at + 4), "little")
            if nxt == 0:
                break
            assert nxt % chunk == 0, (chunk, nxt)
            linked, at = linked + 1, nxt
        assert linked >= 2, (chunk, linked)


#: Phase one links chunks with a recursion holding a 16 KB array a frame;
#: phase two, when `both`, then holds as many arrays of the same size at a
#: shallow depth.  A collector that frees phase one's arrays (their slots
#: are above `$gc_sp` now, in chunks that stay linked) and hands their space
#: back lets phase two reuse it.
_REUSE = """
private data Hold {{ HNil, HCons(Array<Int>, Hold) }}

private fn deep(@Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ 0 }} else {{
    let @Array<Int> = array_range(0, 2000);
    let @Nat = deep(@Nat.0 - 1);
    @Nat.0 + array_length(@Array<Int>.0)
  }}
}}

private fn shallow(@Nat, @Hold -> @Hold)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ @Hold.0 }} else {{
    shallow(@Nat.0 - 1, HCons(array_range(0, 2000), @Hold.0))
  }}
}}

private fn count(@Hold, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Hold.0) effects(pure)
{{
  match @Hold.0 {{
    HNil -> @Nat.0,
    HCons(@Array<Int>, @Hold) -> count(@Hold.0, @Nat.0 + array_length(@Array<Int>.0))
  }}
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  let @Nat = deep(40);
  @Nat.0 + {phase_two}
}}
"""


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("chunk", CHUNKS)
def test_linked_chunks_keep_nothing_and_the_heap_reuses_what_they_held(
        chunk: int, eager: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    """Pages after both phases against pages after phase one alone: equal
    within two pages (128 KiB) when phase one's arrays are freed and reused,
    and some 600 KiB more when a linked chunk's dead slots keep them, or
    when the sweep builds no free list once a chunk is linked."""
    import wasmtime
    seen = _instances(monkeypatch)
    pages = []
    for phase_two, value in (("0", 80_000),
                             ("count(shallow(40, HNil), 0)", 160_000)):
        src = _REUSE.format(phase_two=phase_two)
        result = _compile(src, chunk, eager, monkeypatch).result
        ran = pipeline.run(result, "main", [])
        assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
        assert ran.execution.value == value
        store, inst = seen[-1]
        memory = inst.exports(store)["vera.memory"]
        assert isinstance(memory, wasmtime.Memory)
        pages.append(memory.size(store))
    assert pages[1] <= pages[0] + 2, pages


def _stores_through_saved_sp(wat: str) -> tuple[set[str], set[str]]:
    """In each function of *wat*: the locals a slot's address is read into
    after its push (`global.get $gc_sp; i32.const 4; i32.sub; local.set X`),
    and those that saved `$gc_sp` itself (`global.get $gc_sp; local.set X`)
    and are then a store's address (`local.get X; local.get Y; i32.store`)."""
    after, before = set(), set()
    for n, func in enumerate(wat.split("\n  (func ")[1:]):
        lines = [ln.strip() for ln in func.splitlines()]
        saved: set[str] = set()
        for i, ln in enumerate(lines):
            if ln != "global.get $gc_sp" or i + 1 >= len(lines):
                continue
            nxt = lines[i + 1]
            if nxt.startswith("local.set "):
                saved.add(nxt.split()[1])
            elif lines[i + 1:i + 4] == ["i32.const 4", "i32.sub", lines[i + 3]] and \
                    lines[i + 3].startswith("local.set "):
                after.add(f"{n}:{lines[i + 3].split()[1]}")
        for i in range(len(lines) - 2):
            a, b, c = lines[i:i + 3]
            if a.startswith("local.get ") and b.startswith("local.get ") and c == "i32.store" \
                    and a.split()[1] in saved:
                before.add(f"{n}:{a.split()[1]}")
    return after, before


@pytest.mark.parametrize("shape", sorted(SHAPES))
def test_repro_a_reserved_slot_is_addressed_after_its_push(
        shape: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """A slot re-rooted through an address must be the slot the push wrote:
    `$gc_sp - 4` read after the push.  `$gc_sp` read before it names the
    chunk's end when the push opens the next chunk, and the re-root then
    lands outside the stack.  No value shows it while every callee also
    roots its own arguments (each closure's prologue pushes them, as
    `$hamt_insert` and the concatenation's result do), so this is read off
    the module: no local holding a saved `$gc_sp` is a store's address, and
    the shapes that reserve a slot (`fold`, `show`, `json`) address one."""
    wat = _compile(_source(shape), helpers.GC_STACK_CHUNK, False, monkeypatch).result.wat
    after, before = _stores_through_saved_sp(wat)
    assert not before, before
    if shape in ("fold", "show", "json"):
        assert after, shape


# ---------------------------------------------------------------------------
# #1719's own program, at the shipped chunk size
# ---------------------------------------------------------------------------

_ISSUE = """
private data Lst { Nil, Cons(Nat, Lst) }

private fn build(@Nat -> @Lst)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { Nil } else { Cons(@Nat.0, build(@Nat.0 - 1)) }
}

private fn len(@Lst, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Lst.0) effects(pure)
{
  match @Lst.0 { Nil -> @Nat.0, Cons(@Nat, @Lst) -> len(@Lst.0, @Nat.1 + 1) }
}

public fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  len(build(@Nat.0), 0)
}
"""

#: Deeper than any engine's call stack lets the recursion go.
PAST_THE_CALL_STACK = 200_000


@pytest.mark.parametrize("n", [4095, 6000])
def test_repro_1719_returns_past_the_old_bound_natively(n: int) -> None:
    """4,095 trapped `unreachable` on the 16 KiB region, one root past it."""
    ran = pipeline.run(_ISSUE, "depth", [n], file="issue.vera")
    assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
    assert ran.execution.value == n


def test_repro_1719_past_the_call_stack_is_stack_exhausted_natively() -> None:
    ran = pipeline.run(_ISSUE, "depth", [PAST_THE_CALL_STACK], file="issue.vera")
    assert ran.trap is not None
    assert ran.trap.kind == "stack_exhausted", (ran.trap.kind, str(ran.trap)[:300])


@pytest.mark.skipif(NODE is None, reason="node is not installed")
def test_repro_1719_past_the_old_bound_and_the_call_stack_in_node(
        tmp_path: Path) -> None:
    result = pipeline.compile(_ISSUE, file="issue.vera").result
    out = _run_node(result.wasm_bytes, tmp_path, "depth", ("4095",))
    assert out["error"] is None, out
    assert out["value"] == 4095
    out = _run_node(result.wasm_bytes, tmp_path, "depth", (str(PAST_THE_CALL_STACK),))
    assert out["trapKind"] == "stack_exhausted", out


#: No string literal and no contract message: the module has no data, so its
#: regions start at address 0.
_NO_DATA = """
public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  array_length(array_range(0, 10)) + array_length(array_range(0, 20))
}
"""


def test_repro_a_module_with_no_data_collects(monkeypatch: pytest.MonkeyPatch) -> None:
    """With no data the first chunk took address 0, the value that ends the
    chain, and the collector's walk read the stack as ending before the
    chunk `$gc_sp` is in: every collection stopped `unreachable`."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(_NO_DATA, file="nodata.vera")
    assert compiled.ok
    assert "(data " not in compiled.result.wat
    ran = pipeline.run(compiled, "main", [])
    assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
    assert ran.execution.value == 30


_HOST_PAST_THE_OLD_BOUND = _ISSUE.replace("public fn depth", "private fn depth") + """
private fn tot(@Array<String>, @Nat, @Nat -> @Nat)
  requires(@Nat.0 <= array_length(@Array<String>.0)) ensures(true)
  decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @Nat.1 } else {
    tot(@Array<String>.0, @Nat.1 + string_length(@Array<String>.0[@Nat.0 - 1]), @Nat.0 - 1)
  }
}

private fn deep(@Nat, @Lst -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(<IO>)
{
  if @Nat.0 == 0 then {
    let @Array<String> = IO.args(());
    tot(@Array<String>.0, 0, array_length(@Array<String>.0)) + len(@Lst.0, 0)
  } else { deep(@Nat.0 - 1, Cons(@Nat.0, @Lst.0)) + 0 }
}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(<IO>)
{
  deep(5000, Nil)
}
"""


def test_repro_1719_a_host_push_past_the_old_bound_natively() -> None:
    """A host built-in called below 5,000 rooted frames, its pushes past
    the old region, through the module's push."""
    ran = pipeline.run(_HOST_PAST_THE_OLD_BOUND, "main", [], file="host.vera",
                       cli_args=list(ARGS))
    assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
    assert ran.execution.value == sum(len(x) for x in ARGS) + 5000
