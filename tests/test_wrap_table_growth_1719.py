"""#1719: the wrapper table grows with the heap.

The table that holds every live host-backed value (`Decimal` values and the
pending futures of a fused `async(Http.get(...))`) was a fixed region of
4,096 entries.  `$register_wrapper` collected once when it was full, and
trapped `unreachable` when the collection freed nothing, so a correct
program holding 4,097 live values died where 4,096 completed.

The table now starts in that region and, when a collection it starts leaves
it more than half full, moves to a heap block twice its size
(`_emit_register_wrapper` in `vera/codegen/assembly.py`).  The collector's
Phase 2c marks a heap block holding the table, without scanning it, so the
sweep keeps it, and an entry holds the wrapper's header address and its
handle with bit 31 set, so no word of the table is a payload address the
mark phase would take for a pointer.  When memory runs out, the growth's
`$alloc` reports `heap_exhausted`, as every allocation does.

The cells:

- the width matrix: 4,095, 4,096, 4,097 and 10,000 live values of each
  host-backed kind, under ordinary and eager collection, natively and in
  the browser runtime, with the table's capacity asserted (the region up to
  4,096, then a doubling per fill), every live value read back, and no word
  of the table a payload address;
- WASI: `--target wasi-p2` hosts neither kind, and refuses the program
  (E908) before any table exists, as it did before;
- churn: values registered and dropped for many rounds, with the table in
  its region and with a table already grown, keeps the table's capacity
  where it was and the host store small;
- a memory cap: past it the program reports `heap_exhausted`.

Counts and bytes are asserted, never time.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from vera.codegen.assembly import GC_WRAPTABLE_ENTRY_SIZE, GC_WRAPTABLE_SIZE

pytestmark = pytest.mark.matrix(decides=["vera/codegen/assembly.py"])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

#: The region's entries: the table's first capacity.
REGION_ENTRIES = GC_WRAPTABLE_SIZE // GC_WRAPTABLE_ENTRY_SIZE

WIDTHS = (REGION_ENTRIES - 1, REGION_ENTRIES, REGION_ENTRIES + 1, 10_000)

#: Live `Decimal` values: every element is read back by the sum of its text
#: lengths, so a value whose handle was released reads wrong or traps.
_DECIMAL = """
private fn total(@Array<Decimal>, @Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ @Nat.1 }} else {{
    total(@Array<Decimal>.0,
      @Nat.1 + string_length(decimal_to_string(@Array<Decimal>.0[@Nat.0 - 1])),
      @Nat.0 - 1)
  }}
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  let @Array<Decimal> = array_map(array_range(0, {n}),
    fn(@Int -> @Decimal) effects(pure) {{ decimal_from_int(@Int.0) }});
  total(@Array<Decimal>.0, 0, array_length(@Array<Decimal>.0))
}}
"""

#: Live futures: each is a fused request to a scheme the host refuses at
#: once, so every await is an `Err` and no test touches the network.
_FUTURE = """
private fn build(@Array<Future<Result<String, String>>>, @Nat -> @Array<Future<Result<String, String>>>)
  requires(true) ensures(true) decreases(@Nat.0) effects(<Http, Async>)
{{
  if @Nat.0 == 0 then {{ @Array<Future<Result<String, String>>>.0 }} else {{
    build(array_append(@Array<Future<Result<String, String>>>.0,
      async(Http.get("ftp://wide.invalid/x"))), @Nat.0 - 1)
  }}
}}

private fn errs(@Array<Future<Result<String, String>>>, @Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(<Http, Async>)
{{
  if @Nat.0 == 0 then {{ @Nat.1 }} else {{
    let @Result<String, String> = await(@Array<Future<Result<String, String>>>.0[@Nat.0 - 1]);
    let @Nat = match @Result<String, String>.0 {{
      Ok(@String) -> 0,
      Err(@String) -> 1
    }};
    errs(@Array<Future<Result<String, String>>>.0, @Nat.2 + @Nat.0, @Nat.1 - 1)
  }}
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(<Http, Async>)
{{
  let @Array<Future<Result<String, String>>> = build([], {n});
  errs(@Array<Future<Result<String, String>>>.0, 0,
    array_length(@Array<Future<Result<String, String>>>.0))
}}
"""

KINDS = {"decimal": _DECIMAL, "future": _FUTURE}


def _decimal_text_total(n: int) -> int:
    """What `_DECIMAL` prints for *n*: the digits of 0 .. n - 1."""
    return sum(len(str(i)) for i in range(n))


def _expected(kind: str, n: int) -> int:
    return _decimal_text_total(n) if kind == "decimal" else n


def _capacity(n: int) -> int:
    """The table's entries once *n* wrappers have been live at once: the
    region, doubled at each fill whose collection leaves it more than half
    full."""
    entries = REGION_ENTRIES
    while n > entries:
        entries *= 2
    return entries


def _churn_capacity(keep: int) -> int:
    """The table's entries under churn beside *keep* live values: every fill
    collects, and grows the table while the survivors fill more than half
    of it."""
    entries = REGION_ENTRIES
    while 2 * keep > entries:
        entries *= 2
    return entries


_EXPORTED = ("gc_wrap_base", "gc_wrap_ptr", "gc_wrap_end", "gc_heap_start")


def _export_table(wat: str) -> str:
    """The module with the table's globals and the heap's start exported,
    so a cell reads them after the run."""
    for name in _EXPORTED:
        wat, n = re.subn(rf"\(global \${name} ", f'(global ${name} (export "t.{name}") ', wat)
        assert n == 1, name
    return wat


@dataclass
class Table:
    value: object
    trap_kind: str | None
    base: int
    used: int
    end: int
    heap_start: int
    heap_ptr: int
    words: list[int]
    stores: dict[str, int]

    @property
    def capacity(self) -> int:
        return (self.end - self.base) // GC_WRAPTABLE_ENTRY_SIZE

    @property
    def in_region(self) -> bool:
        return self.base < self.heap_start


@pytest.fixture
def captured(monkeypatch: pytest.MonkeyPatch) -> Iterator[list[tuple[wasmtime.Store, wasmtime.Instance]]]:
    seen: list[tuple[wasmtime.Store, wasmtime.Instance]] = []
    real = wasmtime.Linker.instantiate

    def instantiate(self: wasmtime.Linker, store: wasmtime.Store, module: wasmtime.Module) -> wasmtime.Instance:
        inst = real(self, store, module)
        seen.append((store, inst))
        return inst

    monkeypatch.setattr(wasmtime.Linker, "instantiate", instantiate)
    yield seen


def _compile(src: str, eager: bool, monkeypatch: pytest.MonkeyPatch) -> pipeline.Compiled:
    if eager:
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    else:
        monkeypatch.delenv("VERA_EAGER_GC", raising=False)
    compiled = pipeline.compile(src, file="wrap.vera")
    assert compiled.ok, [d.description[:160] for d in compiled.errors]
    return compiled


def _run_native(src: str, eager: bool, monkeypatch: pytest.MonkeyPatch,
                captured: list[tuple[wasmtime.Store, wasmtime.Instance]]) -> Table:
    compiled = _compile(src, eager, monkeypatch)
    result = compiled.result
    object.__setattr__(result, "wat", _export_table(result.wat))
    ran = pipeline.run(result, "main", [])
    store, inst = captured[-1]
    ex = inst.exports(store)

    def g(name: str) -> int:
        return int(ex[f"t.{name}"].value(store))

    base, ptr, end = g("gc_wrap_base"), g("gc_wrap_ptr"), g("gc_wrap_end")
    memory = ex["vera.memory"]
    raw = memory.read(store, base, end)
    words = [int.from_bytes(raw[i:i + 4], "little") for i in range(0, len(raw), 4)]
    return Table(
        value=ran.execution.value if ran.ok else None,
        trap_kind=ran.trap.kind if ran.trap is not None else None,
        base=base, used=(ptr - base) // GC_WRAPTABLE_ENTRY_SIZE, end=end,
        heap_start=g("gc_heap_start"),
        heap_ptr=int(ex["vera.heap_ptr"].value(store)),
        words=words,
        stores=dict(ran.execution.host_store_sizes) if ran.ok else {},
    )


def _assert_no_word_is_a_payload_address(table: Table) -> None:
    """No word of the table, its unused tail included, is an address the
    mark phase would take for an object's payload: in the heap and 4 past
    an 8-aligned offset from its start."""
    for i, w in enumerate(table.words):
        assert not (table.heap_start + 4 <= w < table.heap_ptr
                    and (w - table.heap_start) & 7 == 4), (i, w)


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("n", WIDTHS)
@pytest.mark.parametrize("kind", sorted(KINDS))
def test_native_width(kind: str, n: int, eager: bool, monkeypatch: pytest.MonkeyPatch,
                      captured: list[tuple[wasmtime.Store, wasmtime.Instance]]) -> None:
    table = _run_native(KINDS[kind].format(n=n), eager, monkeypatch, captured)
    assert table.trap_kind is None
    assert table.value == _expected(kind, n)
    assert table.capacity == _capacity(n), (table.capacity, n)
    assert table.in_region == (n <= REGION_ENTRIES)
    # Every value is live at the end: its entry is in the table, and its
    # host-side value in the store.
    assert table.used >= n
    assert table.stores.get(kind, 0) >= n
    _assert_no_word_is_a_payload_address(table)


@pytest.mark.skipif(NODE is None, reason="node is not installed")
@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("n", WIDTHS)
@pytest.mark.parametrize("kind", sorted(KINDS))
def test_browser_width(kind: str, n: int, eager: bool, monkeypatch: pytest.MonkeyPatch,
                       tmp_path: Path) -> None:
    compiled = _compile(KINDS[kind].format(n=n), eager, monkeypatch)
    wasm = tmp_path / "wrap.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm),
         "--fn", "main"],
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out["error"] is None, out
    assert out["value"] == _expected(kind, n)


@pytest.mark.parametrize("kind", sorted(KINDS))
def test_wasi_refuses_both_kinds(kind: str, tmp_path: Path) -> None:
    """`--target wasi-p2` hosts no `Decimal` and no `Async`, so the program
    is refused before any table exists, at every width: one cell a kind."""
    src = tmp_path / "wrap.vera"
    src.write_text(KINDS[kind].format(n=WIDTHS[-1]), encoding="utf-8")
    out = pipeline.cli("compile", "--target", "wasi-p2", src.as_posix(),
                       "-o", (tmp_path / "wrap.wasm").as_posix())
    assert out.returncode != 0
    assert "E908" in out.stdout + out.stderr


#: `rounds` registrations of a `Decimal` that dies at once, beside `keep`
#: values held live throughout; each kept value is read back at the end.
_CHURN = """
private fn spin(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ @Nat.1 }} else {{
    let @Decimal = decimal_from_int(nat_to_int(@Nat.0));
    spin(@Nat.1 + string_length(decimal_to_string(@Decimal.0)), @Nat.0 - 1)
  }}
}}

private fn total(@Array<Decimal>, @Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ @Nat.1 }} else {{
    total(@Array<Decimal>.0,
      @Nat.1 + string_length(decimal_to_string(@Array<Decimal>.0[@Nat.0 - 1])),
      @Nat.0 - 1)
  }}
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(pure)
{{
  let @Array<Decimal> = array_map(array_range(0, {keep}),
    fn(@Int -> @Decimal) effects(pure) {{ decimal_from_int(@Int.0) }});
  let @Nat = spin(0, {rounds});
  @Nat.0 + total(@Array<Decimal>.0, 0, array_length(@Array<Decimal>.0))
}}
"""


@pytest.mark.parametrize(("keep", "rounds", "eager"), [
    (0, 100_000, False),
    (0, 20_000, True),
    (10_000, 50_000, False),
    (10_000, 20_000, True),
], ids=["region-ordinary", "region-eager", "grown-ordinary", "grown-eager"])
def test_churn_does_not_grow_the_table(keep: int, rounds: int, eager: bool,
                                       monkeypatch: pytest.MonkeyPatch,
                                       captured: list[tuple[wasmtime.Store, wasmtime.Instance]]) -> None:
    """Values that die are dropped from the table at the next collection, so
    many rounds of register and drop leave its capacity where the live
    values put it: the region with none kept, and the grown block with
    10,000 kept, which survives each collection and holds the kept values
    intact."""
    table = _run_native(_CHURN.format(keep=keep, rounds=rounds), eager, monkeypatch, captured)
    assert table.trap_kind is None
    assert table.value == _decimal_text_total(keep) + sum(
        len(str(i)) for i in range(1, rounds + 1))
    # Eager collection releases each dead value at the next allocation, so
    # the table fills only with the kept values; ordinary collection lets it
    # fill with dead ones too, and a fill the kept values hold more than
    # half of grows it once more.
    assert table.capacity == (_capacity(keep) if eager else _churn_capacity(keep))
    assert table.in_region == (keep == 0)
    # The dead values' host entries were released: the store holds one value
    # for each entry, the kept values and the registrations since the last
    # collection.
    assert table.stores.get("decimal", 0) == table.used
    assert keep <= table.used <= table.capacity
    _assert_no_word_is_a_payload_address(table)


def test_a_memory_cap_reports_heap_exhausted(monkeypatch: pytest.MonkeyPatch,
                                             captured: list[tuple[wasmtime.Store, wasmtime.Instance]]) -> None:
    """Past the memory the host allows, holding more values reports the
    allocator's own kind, `heap_exhausted`, not `unreachable`."""
    real = wasmtime.Store

    class Capped(real):  # type: ignore[misc, valid-type]
        def __init__(self, engine: wasmtime.Engine) -> None:
            super().__init__(engine)
            self.set_limits(memory_size=2 * 1024 * 1024)

    monkeypatch.setattr(wasmtime, "Store", Capped)
    table = _run_native(_DECIMAL.format(n=200_000), False, monkeypatch, captured)
    assert table.trap_kind == "heap_exhausted"


def test_repro_1719_the_issue_program_holds_4097_decimals() -> None:
    """The issue's program: 4,097 live `Decimal` values, red at `main`."""
    src = """
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Array<Decimal> = array_map(array_range(0, 4097), fn(@Int -> @Decimal) effects(pure) { decimal_from_int(@Int.0) });
  array_length(@Array<Decimal>.0)
}
"""
    compiled = pipeline.compile(src, file="repro.vera")
    assert compiled.ok
    ran = pipeline.run(compiled.result, "main", [])
    assert ran.ok, repr(ran.trap)
    assert ran.execution.value == 4097
