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
chunk (a heap block) or reuses one already linked, and the allocation never
collects, so a run of pushes is atomic.  Chunks never move, so a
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
host (`html_parse`), `IO.args`, the library's `json_parse`, a `throw` caught across chunks, and a tail
loop at the bottom of a recursion) × every depth from 0 to `N - 1` in one
run, so every chunk boundary is crossed at every phase, with chunks of 32
and 64 bytes (the test makes them small; the shipped size is 16 KiB) × the
hosts (native, Node, and `--target wasi-p2` where the shape compiles there)
× ordinary and eager collection.  Each cell asserts the exact checksum the
test computes from the shape's definition.  A second family checks that a callee's
prologue keeps every argument, across arities, argument types, the way the
callee is reached and every phase of a chunk crossing.

The `repro` tests are #1719's program.  At the shipped chunk size, natively
and in Node, it returns its value at 4,095 or stops as `stack_exhausted`,
never `unreachable` or `host_error`; it returns at the deepest depth the
host's call stack reaches, which the test measures because it is the
host's (its frame sizes), and stops as `stack_exhausted` one deeper.  At a
32-byte chunk it links dozens of chunks at a depth every host reaches, on
every route, so the proof that the stack grows past its old bound does not
depend on the platform.

Counts and values are asserted, never time.
"""

from __future__ import annotations

import json
import subprocess
from collections.abc import Callable
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import (
    EXNREF_FLAG, HAS_EXNREF, NEEDS_NODE_REASON, dom_parser_flags, harness_command, needs_node,
    node_command,
)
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
    # `json_parse` per frame, the tree live across the recursion: the
    # library's own parser and printer (#1731), compiled into the module,
    # build it and its text on the heap.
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
        ("native", "node", "wasi")),
    # `html_parse` per frame, its tree live across the recursion: the host
    # writes the tree into the module, pushing each element's name, its
    # attribute map and its children's array, and storing each child into
    # the array it has rooted.  #1731: the readers that wrote their matches
    # this way are the library's now, and the parser is the one host writer
    # of a tree left.  In Node the harness has no `DOMParser`, so the Node
    # cells load `DOM_PARSER_STAND_IN`, which reads this shape's markup.  The value
    # is the length of the tree's text, which the native parser's nesting of
    # sibling elements does not change.
    "html": ("""
private fn hq(@Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { 0 } else {
    let @Result<HtmlNode, String> = html_parse(string_concat(
      "<div><p k=\\"v\\">ab</p><p>c</p><b>",
      string_concat(nat_to_string(@Nat.0 % 10), "</b></div>")));
    hq(@Nat.0 - 1) + (match @Result<HtmlNode, String>.0 {
      Ok(@HtmlNode) -> string_length(html_text(@HtmlNode.0)),
      Err(@String) -> 0
    })
  }
}

private fn depth(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  hq(@Nat.0)
}
""", "Nat", "pure", lambda d: 4 * d, ("native", "node")),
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
              fn_args: tuple[str, ...] = (), *,
              dom: bool = False) -> dict[str, object]:
    wasm = tmp_path / "chunks.wasm"
    wasm.write_bytes(wasm_bytes)
    flags = dom_parser_flags(tmp_path) if dom else ()
    cmd = harness_command(wasm, "--fn", fn, "--args", ",".join(ARGS),
                          *(["--", *fn_args] if fn_args else []), flags=flags)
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
        out = _run_node(result.wasm_bytes, tmp_path, dom=shape == "html")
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
                    marks = ([needs_node]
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



@needs_node
def test_repro_the_browser_host_writes_a_trees_children_across_chunks(
        monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """The `html` shape's eager cell in Node, unsampled: the browser runtime's
    `writeHtml` stores each child into an array it has rooted, at every
    phase of a chunk crossing, writing the tree `DOM_PARSER_STAND_IN` reads for
    `html_parse`.  The browser-parity job runs this test with
    `tests/test_browser.py`, so the JavaScript coverage it reports reaches
    the children's loop, which nothing in `tests/test_browser.py` builds."""
    assert _value("html", "node", 32, True, monkeypatch, tmp_path) == _expected("html")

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
            elif i + 3 < len(lines) and lines[i + 1:i + 3] == ["i32.const 4", "i32.sub"] \
                    and lines[i + 3].startswith("local.set "):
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
    the shapes that reserve a slot (`fold`, `show`) address one."""
    wat = _compile(_source(shape), helpers.GC_STACK_CHUNK, False, monkeypatch).result.wat
    after, before = _stores_through_saved_sp(wat)
    assert not before, before
    if shape in ("fold", "show"):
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

#: The depth that trapped `unreachable` on the 16 KiB region, one root past
#: it, and the two after it.
OLD_BOUND = (4095, 4096, 4097)

#: A depth every host's call stack reaches, which at the test's 32-byte
#: chunk (six roots after the header) links dozens of chunks.
MANY_CHUNKS = 300


def _outcome(run_one: Callable[[int], tuple[object, str | None]], n: int) -> tuple[object, str | None]:
    """The value at depth *n*, or the trap's kind; any other trap fails."""
    value, kind = run_one(n)
    assert kind in (None, "stack_exhausted"), (n, kind, value)
    return value, kind


def _call_stack_limit(
        run_one: Callable[[int], tuple[object, str | None]],
) -> tuple[int, dict[int, tuple[object, str | None]]]:
    """The deepest *n* that returns on this host, with every outcome the
    search saw: the engine's call stack ends there, at a depth that is the
    host's (its frame sizes), so it is measured, never written.  Doubles
    from 1,024 to the first `stack_exhausted`, then bisects.  The caller
    reads the outcomes at the limit and one deeper from what the search
    saw, not from a second run: where the stack ends can move by a frame
    from one process to the next (the stack's own start), and a second run
    at the boundary failed once under load."""
    seen: dict[int, tuple[object, str | None]] = {}

    def at(n: int) -> str | None:
        seen[n] = _outcome(run_one, n)
        return seen[n][1]

    lo, hi = 0, 1024
    while at(hi) is None:
        lo, hi = hi, hi * 2
        assert hi <= PAST_THE_CALL_STACK, "the call stack never ended"
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if at(mid) is None:
            lo = mid
        else:
            hi = mid
    return lo, seen


def _native(target: object, fn: str, **kw: object) -> Callable[[int], tuple[object, str | None]]:
    def run_one(n: int) -> tuple[object, str | None]:
        ran = pipeline.run(target, fn, [n], **kw)  # type: ignore[arg-type]
        if ran.trap is not None:
            return str(ran.trap)[:300], ran.trap.kind
        return ran.execution.value, None
    return run_one


def _node(wasm: bytes, tmp_path: Path, fn: str) -> Callable[[int], tuple[object, str | None]]:
    def run_one(n: int) -> tuple[object, str | None]:
        out = _run_node(wasm, tmp_path, fn, (str(n),))
        if out["error"] is not None:
            return out, str(out.get("trapKind"))
        return out["value"], None
    return run_one


def _assert_past_the_old_bound(run_one: Callable[[int], tuple[object, str | None]],
                               expected: Callable[[int], int]) -> None:
    """At the old bound a recursion returns its value, or stops only where
    this host's call stack ends, never `unreachable`; and at the deepest
    depth this host reaches it returns its value, one deeper
    `stack_exhausted`.  A host whose call stack ends below 4,095 for the
    shape shows it by its own measurement."""
    limit, seen = _call_stack_limit(run_one)
    for n in OLD_BOUND:
        value, kind = _outcome(run_one, n)
        if kind is None:
            assert value == expected(n), (n, value)
        else:
            assert n > limit, (n, limit)
    assert seen[limit] == (expected(limit), None)
    assert seen[limit + 1][1] == "stack_exhausted"


def test_repro_1719_returns_past_the_old_bound_natively() -> None:
    """4,095 trapped `unreachable` on the 16 KiB region, one root past it."""
    compiled = pipeline.compile(_ISSUE, file="issue.vera")
    _assert_past_the_old_bound(_native(compiled.result, "depth"), lambda n: n)


def test_repro_1719_past_the_call_stack_is_stack_exhausted_natively() -> None:
    ran = pipeline.run(_ISSUE, "depth", [PAST_THE_CALL_STACK], file="issue.vera")
    assert ran.trap is not None
    assert ran.trap.kind == "stack_exhausted", (ran.trap.kind, str(ran.trap)[:300])


@needs_node
def test_repro_1719_past_the_old_bound_and_the_call_stack_in_node(
        tmp_path: Path) -> None:
    result = pipeline.compile(_ISSUE, file="issue.vera").result
    _assert_past_the_old_bound(_node(result.wasm_bytes, tmp_path, "depth"), lambda n: n)
    out = _run_node(result.wasm_bytes, tmp_path, "depth", (str(PAST_THE_CALL_STACK),))
    assert out["trapKind"] == "stack_exhausted", out


@pytest.mark.parametrize("route", ["native", "node", "wasi"])
def test_repro_1719_links_dozens_of_chunks_on_every_route(
        route: str, monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Past the old bound on every host, at a depth every call stack
    reaches: at a 32-byte chunk the recursion links dozens of chunks, as
    4,095 frames do at the shipped size, so the platform's frame sizes
    decide nothing here."""
    src = _ISSUE.replace("public fn depth(@Nat -> @Nat)", "private fn depth(@Nat -> @Nat)") + f"""
public fn main(@Unit -> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  depth({MANY_CHUNKS})
}}
"""
    result = _compile(src, 32, True, monkeypatch).result
    if route == "native":
        ran = pipeline.run(result, "main", [])
        assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
        value = ran.execution.value
    elif route == "node":
        if not HAS_EXNREF:
            pytest.skip(NEEDS_NODE_REASON)
        out = _run_node(result.wasm_bytes, tmp_path)
        assert out["error"] is None, out
        value = out["value"]
    else:
        from vera.runtime.wasi_host import execute_wasi_p2
        value = execute_wasi_p2(result, cli_args=list(ARGS)).value
    assert value == MANY_CHUNKS


#: No string literal, no contract message and no built-in that declares a
#: domain (whose call interns its clause's message, #1502): the module has no
#: data, so its regions start at address 0.
_NO_DATA = """
public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  array_length([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) + array_length([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20])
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


# ---------------------------------------------------------------------------
# A trap inside a push's chunk allocation, then a second call on the instance
# ---------------------------------------------------------------------------

#: `first` makes 40 MB of garbage, then recurses until the engine's call
#: stack ends, every frame pushing its six `@Pt` parameters (a chunk of 32
#: bytes holds six roots, so every frame links one) and no frame allocating,
#: so the only allocations after the garbage are the chunks pushes link.
#: `second` allocates 32 MB, which fits a 64 MiB memory only once the
#: garbage is collected.  `{padding}` frames under the recursion move where
#: the call stack ends against where a push links a chunk.
_TRAP_THEN_CALL = """
private data Pt {{ P(Nat) }}

private fn pt_nat(@Pt -> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  match @Pt.0 {{ P(@Nat) -> @Nat.0 }}
}}

private fn dive(@Pt, @Pt, @Pt, @Pt, @Pt, @Pt, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ pt_nat(P(0)) }} else {{
    1 + dive(@Pt.0, @Pt.1, @Pt.2, @Pt.3, @Pt.4, @Pt.5, @Nat.0 - 1)
  }}
}}

private fn pad(@Pt, @Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.1) effects(pure)
{{
  if @Nat.1 == 0 then {{ dive(@Pt.0, @Pt.0, @Pt.0, @Pt.0, @Pt.0, @Pt.0, @Nat.0) }} else {{
    1 + pad(@Pt.0, @Nat.1 - 1, @Nat.0)
  }}
}}

private fn burn(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  array_length(array_range(0, @Nat.0))
}}

public fn first(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  let @Pt = P(1);
  burn(5000000) + pad(@Pt.0, {padding}, @Nat.0)
}}

public fn second(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  burn(@Nat.0)
}}
"""

#: Two calls on one instance of the browser runtime, as a page makes them;
#: the first call's engine error stack is kept, to name the function the
#: call stack ended in.
_TWO_CALLS = r"""
import { readFileSync } from 'fs';
const [, , runtimeUrl, wasmPath] = process.argv;
let firstStack = null;
const instantiate = WebAssembly.instantiate;
WebAssembly.instantiate = async (...xs) => {
  const inst = await instantiate(...xs);
  const exports = {};
  for (const [k, v] of Object.entries(inst.exports)) {
    exports[k] = typeof v !== 'function' ? v : (...args) => {
      try { return v(...args); } catch (e) {
        if (firstStack === null) firstStack = String(e && e.stack);
        throw e;
      }
    };
  }
  return { exports };
};
Error.stackTraceLimit = 8;
const rt = await import(runtimeUrl);
await rt.initFromBytes(readFileSync(wasmPath));
const out = {};
for (const [fn, arg] of [['first', 1000000n], ['second', 4000000n]]) {
  try {
    out[fn] = { value: String(rt.call(fn, arg)), kind: null };
  } catch (e) {
    out[fn] = { value: null, kind: e.kind || String(e) };
  }
}
out.frames = (firstStack || '').split('\n').slice(1)
  .map(line => line.trim().split(' ')[1]);
process.stdout.write(JSON.stringify(out));
"""

#: Paddings swept: where the call stack ends moves by one frame each.
TRAP_PADDINGS = 24


@needs_node
def test_repro_a_trap_inside_a_pushs_allocation_leaves_the_collector_on(
        monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """The browser runtime calls into the same instance after a trap.  While
    a push linked a chunk it set a global that turned the collector off and
    cleared it after the allocation, so a call whose stack ended inside that
    allocation left the collector off, and the next call stopped
    `heap_exhausted` with 40 MB of garbage in the heap.  The push now asks
    the allocator not to collect by an argument, which no trap can leave
    behind.  Each padding is a fresh instance; in some of them the call
    stack ends inside the chunk's allocation, which the engine's stack shows
    (the premise), and in every one the second call returns."""
    from tests.node_helpers import ROOT
    script = tmp_path / "two_calls.mjs"
    script.write_text(_TWO_CALLS, encoding="utf-8")
    runtime = (ROOT / "vera" / "browser" / "runtime.mjs").as_uri()
    inside = []
    for padding in range(TRAP_PADDINGS):
        result = _compile(_TRAP_THEN_CALL.format(padding=padding), 32, True,
                          monkeypatch).result
        wasm = tmp_path / f"trap{padding}.wasm"
        wasm.write_bytes(result.wasm_bytes)
        proc = subprocess.run(
            node_command(script, runtime, str(wasm),
                         flags=(EXNREF_FLAG, "--wasm-max-mem-pages=1024")),
            capture_output=True, text=True, encoding="utf-8", timeout=300, check=False)
        out = json.loads(proc.stdout)
        assert out["first"]["kind"] == "stack_exhausted", (padding, out["first"])
        assert out["second"] == {"value": "4000000", "kind": None}, (padding, out)
        frames = out["frames"]
        # The call stack ended in a function `$gc_push_slow` called.
        if "gc_push_slow" in frames[1:]:
            inside.append(padding)
    assert inside, "no padding ended the call stack inside a chunk's allocation"


_HOST_PAST_THE_OLD_BOUND =_ISSUE.replace("public fn depth", "private fn depth") + """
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

public fn main(@Nat -> @Nat)
  requires(true) ensures(true) effects(<IO>)
{
  deep(@Nat.0, Nil)
}
"""


def test_repro_1719_a_host_push_past_the_old_bound_natively() -> None:
    """A host built-in called below thousands of rooted frames, its pushes
    past the old region, through the module's push: at the old bound and at
    the deepest depth this host's call stack reaches, measured."""
    compiled = pipeline.compile(_HOST_PAST_THE_OLD_BOUND, file="host.vera")
    _assert_past_the_old_bound(
        _native(compiled.result, "main", cli_args=list(ARGS)),
        lambda n: sum(len(x) for x in ARGS) + n)


def test_repro_1719_a_host_push_across_dozens_of_chunks(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The same host push below a depth every call stack reaches, at a
    32-byte chunk: dozens of chunks linked before the host pushes."""
    result = _compile(_HOST_PAST_THE_OLD_BOUND, 32, True, monkeypatch).result
    ran = pipeline.run(result, "main", [MANY_CHUNKS], cli_args=list(ARGS))
    assert ran.trap is None, (ran.trap.kind, str(ran.trap)[:300])
    assert ran.execution.value == sum(len(x) for x in ARGS) + MANY_CHUNKS


# ---------------------------------------------------------------------------
# A callee's arguments across its prologue's pushes
# ---------------------------------------------------------------------------
#
# A prologue pushes its pointer parameters one after another, and a push at a
# chunk's end may link the next chunk.  While it does, the parameters it has
# not pushed yet are held only in WebAssembly locals.  At an ordinary call
# the caller's frame still roots them, but at a `return_call` the caller has
# restored `$gc_sp` first, and the callee's pushes overwrite the slots that
# held them.  An argument read out of an array (`@Array<T>.0[i]`) is not
# pushed by the caller, so a callee tail-called with array elements has, at
# its k-th push, nothing rooting its later arguments but the array's slot it
# has already overwritten.  While a push that linked a chunk could collect,
# the six-argument array cells under a tail call returned the junk the
# callee allocated where an argument had been; a push no longer collects
# (`gc_shadow_push`), and every cell holds.  The family crosses the callee's arity and
# parameter types with where its arguments come from (built fresh in the
# argument list, or read out of an array the tail chain built) and how it is
# reached (an ordinary call, a tail call, `apply_fn` of a closure, which
# compiles to `call_indirect` in tail position as elsewhere: the compiler
# emits no `return_call_indirect`, a call inside a handler's body, and a
# host built-in taking several strings), at every padding below `entry`, so
# each of the callee's pushes is, in some run, the one that links a chunk.
# Each run starts a fresh instance, so no earlier run has linked the chunk.
# The callee first allocates a block like each argument's, then digests
# every argument: a freed argument is overwritten and its digest changes.

_TY = {"S": "String", "A": "Array<Nat>", "P": "Pt", "F": "Fn1"}

_ARGS_PRELUDE = """
private data Pt { P2(Nat, Nat) }

type Fn1 = fn(Nat -> Nat) effects(pure);
"""


def _arg(t: str, tag: int, nat: str) -> str:
    """A fresh value of type *t*: one allocation, from the `Nat` *nat*."""
    if t == "S":
        return f"nat_to_string(({nat}) * 10 + {tag})"
    if t == "A":
        return f"[{nat}, {nat} + {tag}, {nat} + {2 * tag}]"
    if t == "P":
        return f"P2({nat}, {tag})"
    # Inside the closure its own parameter is `@Nat.0`.
    return f"fn(@Nat -> @Nat) effects(pure) {{ @Nat.0 + ({nat.replace('@Nat.0', '@Nat.1')}) * {tag} }}"


def _arg_digest(t: str, tag: int, n: int) -> str:
    """What the callee's digest of `_arg(t, tag, n)` prints."""
    if t == "S":
        return str(n * 10 + tag)
    if t == "A":
        return str(n + 10 * (n + tag) + 100 * (n + 2 * tag))
    if t == "P":
        return str(n * 1000 + tag)
    return str(5 + n * tag)


def _digest(t: str, ref: str) -> str:
    if t == "S":
        return ref
    if t == "A":
        return f"nat_to_string({ref}[0] + 10 * {ref}[1] + 100 * {ref}[2])"
    if t == "P":
        return f"(match {ref} {{ P2(@Nat, @Nat) -> nat_to_string(@Nat.1 * 1000 + @Nat.0) }})"
    return f"nat_to_string(apply_fn({ref}, 5))"


def _refs(order: str) -> list[str]:
    """The slot reference of each parameter of a signature *order*."""
    return [f"@{_TY[t]}.{order[i + 1:].count(t)}" for i, t in enumerate(order)]


#: The callee's own allocations before it reads its arguments, one like each
#: argument kind; their value is 10.
_JUNK = ("string_length(nat_to_string(1234)) + array_length([1, 2, 3]) + "
         "(match P2(1, 2) { P2(@Nat, @Nat) -> @Nat.0 }) + "
         "apply_fn(fn(@Nat -> @Nat) effects(pure) { @Nat.0 + 1 }, 0)")

#: How the callee is reached, from `f`, whose body this is.
_CALLS = {
    "ordinary": 'string_concat(g({args}), "")',
    "tail": "g({args})",
    "closure": "apply_fn(gv(), {args})",
    "handler": 'handle[Exn<Nat>] {{ throw(@Nat) -> {{ "caught" }} }} in {{ g({args}) }}',
}


def _args_program(order: str, source: str, call: str) -> str:
    """`main(n, p)`: `p` frames, each rooting one value, then `entry`, which
    reaches `g` through `f`; `g` returns the digest of its arguments."""
    n_args = len(order)
    params = ", ".join(f"@{_TY[t]}" for t in order)
    body = '"."'
    for t, r in reversed(list(zip(order, _refs(order), strict=True))):
        body = f'string_concat({_digest(t, r)}, string_concat("|", {body}))'
    src = _ARGS_PRELUDE + f"""
private fn g({params} -> @String)
  requires(true) ensures(true) effects(pure)
{{
  let @Nat = {_JUNK};
  string_concat(nat_to_string(@Nat.0), {body})
}}
"""
    if source == "fresh":
        args = ", ".join(_arg(t, i + 1, "@Nat.0") for i, t in enumerate(order))
        seed_ty, seed, f_param = "Pt", "P2(0, 0)", "@Nat"
        entry = "f(@Nat.0)"
    else:
        # The tail chain builds the array: `entry` roots it only in a slot
        # `f`'s `return_call` gives up.
        el = _TY[order[0]]
        seed_ty, seed, f_param = f"Array<{el}>", f"[{_arg(order[0], 0, '0')}]", f"@Array<{el}>"
        args = ", ".join(f"@Array<{el}>.0[{i + 1}]" for i in range(n_args))
        entry = f"let @Nat = array_length([@Nat.0]);\n  f(build({n_args}, @{seed_ty}.0))"
        src += f"""
private fn build(@Nat, @{seed_ty} -> @{seed_ty})
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ @{seed_ty}.0 }} else {{
    build(@Nat.0 - 1, array_append(@{seed_ty}.0, {_arg(order[0], 1, "@Nat.0 + 100")}))
  }}
}}
"""
    if call == "closure":
        src += f"""
type GFn = fn({", ".join(_TY[t] for t in order)} -> String) effects(pure);

private fn gv(-> @GFn)
  requires(true) ensures(true) effects(pure)
{{
  fn({params} -> @String) effects(pure) {{ g({", ".join(_refs(order))}) }}
}}
"""
    return src + f"""
private fn f({f_param} -> @String)
  requires(true) ensures(true) effects(pure)
{{
  {_CALLS[call].format(args=args)}
}}

private fn entry(@Nat, @{seed_ty} -> @String)
  requires(true) ensures(true) effects(pure)
{{
  {entry}
}}

private fn pad(@Nat, @Nat, @{seed_ty} -> @String)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ entry(@Nat.1, @{seed_ty}.0) }} else {{
    string_concat(pad(@Nat.1, @Nat.0 - 1, @{seed_ty}.0), "")
  }}
}}

public fn main(@Nat, @Nat -> @String)
  requires(true) ensures(true) effects(pure)
{{
  pad(@Nat.1, @Nat.0, {seed})
}}
"""


def _args_expected(order: str, source: str, n: int) -> str:
    if source == "fresh":
        vals = [_arg_digest(t, i + 1, n) for i, t in enumerate(order)]
    else:
        # `build` appended tag 1 at 100 + k, for k from the arity down to 1.
        vals = [_arg_digest(t, 1, 100 + len(order) - i) for i, t in enumerate(order)]
    return "10" + "".join(f"{v}|" for v in vals) + "."


#: A host built-in that takes several strings, each built in its argument
#: list: (program body of `f`, the value `main(n, p)` returns).
_HOST_ARGS = {
    "regex_find_all": (
        "match regex_find_all(nat_to_string(@Nat.0 * 100 + 12), nat_to_string(@Nat.0 - 6)) {\n"
        "    Ok(@Array<String>) -> string_concat(nat_to_string(array_length(@Array<String>.0)),"
        " @Array<String>.0[0]),\n"
        "    Err(@String) -> @String.0\n  }",
        lambda n: f"1{n - 6}"),
    "regex_replace": (
        "match regex_replace(nat_to_string(@Nat.0 * 100 + 12), nat_to_string(@Nat.0 - 6),"
        " nat_to_string(@Nat.0 + 2)) {\n"
        "    Ok(@String) -> @String.0,\n    Err(@String) -> @String.0\n  }",
        lambda n: str(n * 100 + 12).replace(str(n - 6), str(n + 2))),
}

#: `main`'s `n`; the arguments' digests depend on it.
_ARGS_N = 7
#: Paddings 0 .. P - 1, one run each: every slot of the 64-byte chunk.
_ARGS_P = 14


def _args_cells() -> list[object]:
    cells = []
    shapes: list[tuple[str, str, str]] = [
        (order, "fresh", call) for order in ("SA", "PSF", "SAPFS") for call in _CALLS]
    # An array is of one type, so the read-out arguments are too.  Six is
    # the least arity whose prologue reaches the chain's end: `build` and
    # `entry` have pushed four slots above the callee's frame, and the
    # pushes that land in them link nothing.
    shapes += [(t * k, "array", call) for t in "SAPF" for k in (2, 3, 5, 6) for call in _CALLS]
    shapes += [(host, "fresh", "host") for host in _HOST_ARGS]
    for order, source, call in shapes:
        for chunk in CHUNKS:
            cells.append(pytest.param(order, source, call, chunk,
                                      id=f"{order}-{source}-{call}-{chunk}"))
    return cells


@pytest.mark.parametrize(("order", "source", "call", "chunk"), _args_cells())
def test_every_argument_survives_its_callees_prologue(
        order: str, source: str, call: str, chunk: int,
        monkeypatch: pytest.MonkeyPatch) -> None:
    if call == "host":
        body, value = _HOST_ARGS[order]
        src = _args_program("SA", "fresh", "tail").replace(
            "  g(nat_to_string((@Nat.0) * 10 + 1), "
            "[@Nat.0, @Nat.0 + 2, @Nat.0 + 4])", "  " + body, 1)
        assert body in src
        expected = value(_ARGS_N)
    else:
        src = _args_program(order, source, call)
        expected = _args_expected(order, source, _ARGS_N)
    compiled = _compile(src, chunk, True, monkeypatch)
    wrong = {}
    for p in range(_ARGS_P):
        ran = pipeline.run(compiled, "main", [_ARGS_N, p])
        got = (ran.trap.kind if ran.trap is not None else ran.execution.value)
        if got != expected:
            wrong[p] = got
    assert not wrong, (expected, wrong)
