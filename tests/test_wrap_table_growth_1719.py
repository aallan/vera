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
- interleaved survivors: of each kind, with the table in its region and
  grown, under ordinary and eager collection, natively and in the browser
  runtime, every second, every third or a seeded subset of the values kept
  live, collected, a third of the survivors dropped, collected again and
  fresh values registered.  Phase 2c moves each survivor's entry down over
  the dead entries before it, so the cells assert each survivor's exact
  value and, natively, that every entry holds its wrapper's own handle, that
  the host store holds exactly the table's handles, and that a collection
  after the run releases them all;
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


#: Interleaved survivors (the review of #2026): Phase 2c compacts the table
#: in place, copying each survivor's entry down over the entries of the dead
#: ones before it, so a survivor's entry moves whenever a dead entry precedes
#: it.  `first` builds `{n}` values, keeps an interleaved subset of them
#: (`kept`'s `{mode}`), and returns; `second` forces a collection by
#: registering values that die at once, prints the survivors, and keeps two
#: of every three of them (mode 3); `main` forces another collection,
#: registers fresh values, and prints the survivors and the fresh values.
#: Every value is distinct, so an entry naming another value's handle prints
#: a wrong number.
_INTERLEAVED_KEPT = """
private fn kept(@Nat, @Int -> @Bool)
  requires(true) ensures(true) effects(pure)
{{
  if @Nat.0 == 0 then {{ @Int.0 % 2 == 1 }} else {{
    if @Nat.0 == 1 then {{ @Int.0 % 3 == 0 }} else {{
      if @Nat.0 == 2 then {{ ((@Int.0 * 1103515245 + 12345) % 2147483648) % 5 < 2 }} else {{
        @Int.0 % 3 != 1
      }}
    }}
  }}
}}

private fn spin(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{{
  if @Nat.0 == 0 then {{ @Nat.1 }} else {{
    let @Decimal = decimal_from_int(nat_to_int(@Nat.0));
    spin(@Nat.1 + string_length(decimal_to_string(@Decimal.0)), @Nat.0 - 1)
  }}
}}
"""

_INTERLEAVED_DECIMAL = _INTERLEAVED_KEPT + """
private fn pick(@Array<Decimal>, @Nat -> @Array<Decimal>)
  requires(true) ensures(true) effects(pure)
{{
  array_map(
    array_filter(array_range(0, array_length(@Array<Decimal>.0)),
      fn(@Int -> @Bool) effects(pure) {{ kept(@Nat.0, @Int.0) }}),
    fn(@Int -> @Decimal) effects(pure) {{ @Array<Decimal>.0[@Int.0] }})
}}

private fn show(@Array<Decimal> -> @String)
  requires(true) ensures(true) effects(pure)
{{
  string_join(array_map(@Array<Decimal>.0,
    fn(@Decimal -> @String) effects(pure) {{ decimal_to_string(@Decimal.0) }}), ",")
}}

private fn first(-> @Array<Decimal>)
  requires(true) ensures(true) effects(pure)
{{
  pick(array_map(array_range(0, {n}),
    fn(@Int -> @Decimal) effects(pure) {{ decimal_from_int(@Int.0 * 7919 + 13) }}), {mode})
}}

private fn second(-> @Array<Decimal>)
  requires(true) ensures(true) effects(<IO>)
{{
  let @Array<Decimal> = first();
  let @Nat = spin(0, {rounds});
  IO.print(string_concat(show(@Array<Decimal>.0), "\\n"));
  pick(@Array<Decimal>.0, 3)
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(<IO>)
{{
  let @Array<Decimal> = second();
  let @Nat = spin(0, {rounds});
  let @Array<Decimal> = array_map(array_range(0, {fresh}),
    fn(@Int -> @Decimal) effects(pure) {{ decimal_from_int(0 - (@Int.0 * 104729 + 7)) }});
  IO.print(string_concat(show(@Array<Decimal>.1), "\\n"));
  IO.print(string_concat(show(@Array<Decimal>.0), "\\n"));
  @Nat.0
}}
"""

#: The same for futures.  Every future's outcome is the same `Err` (the
#: native host refuses the scheme, and node has no synchronous HTTP), so a
#: future's value cannot name it: `show` prints how many of the futures
#: await to an `Err` other than the host's "await: future was ..." for a
#: released handle, and how many there are.  The native cells also read
#: each entry's handle against its wrapper's own.
_INTERLEAVED_FUTURE = _INTERLEAVED_KEPT + """
private fn build(@Array<Future<Result<String, String>>>, @Nat -> @Array<Future<Result<String, String>>>)
  requires(true) ensures(true) decreases(@Nat.0) effects(<Http, Async>)
{{
  if @Nat.0 == 0 then {{ @Array<Future<Result<String, String>>>.0 }} else {{
    build(array_append(@Array<Future<Result<String, String>>>.0,
      async(Http.get("ftp://wide.invalid/x"))), @Nat.0 - 1)
  }}
}}

private fn pick(@Array<Future<Result<String, String>>>, @Nat -> @Array<Future<Result<String, String>>>)
  requires(true) ensures(true) effects(pure)
{{
  array_map(
    array_filter(array_range(0, array_length(@Array<Future<Result<String, String>>>.0)),
      fn(@Int -> @Bool) effects(pure) {{ kept(@Nat.0, @Int.0) }}),
    fn(@Int -> @Future<Result<String, String>>) effects(pure) {{
      @Array<Future<Result<String, String>>>.0[@Int.0]
    }})
}}

private fn good(@Array<Future<Result<String, String>>>, @Nat, @Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(<Http, Async>)
{{
  if @Nat.0 == 0 then {{ @Nat.1 }} else {{
    let @Result<String, String> = await(@Array<Future<Result<String, String>>>.0[@Nat.0 - 1]);
    let @Nat = match @Result<String, String>.0 {{
      Ok(@String) -> 0,
      Err(@String) -> if string_starts_with(@String.0, "await: future was") then {{ 0 }} else {{ 1 }}
    }};
    good(@Array<Future<Result<String, String>>>.0, @Nat.2 + @Nat.0, @Nat.1 - 1)
  }}
}}

private fn show(@Array<Future<Result<String, String>>> -> @String)
  requires(true) ensures(true) effects(<Http, Async>)
{{
  string_concat(
    string_concat(
      nat_to_string(good(@Array<Future<Result<String, String>>>.0, 0,
        array_length(@Array<Future<Result<String, String>>>.0))),
      "/"),
    nat_to_string(array_length(@Array<Future<Result<String, String>>>.0)))
}}

private fn first(-> @Array<Future<Result<String, String>>>)
  requires(true) ensures(true) effects(<Http, Async>)
{{
  pick(build([], {n}), {mode})
}}

private fn second(-> @Array<Future<Result<String, String>>>)
  requires(true) ensures(true) effects(<IO, Http, Async>)
{{
  let @Array<Future<Result<String, String>>> = first();
  let @Nat = spin(0, {rounds});
  IO.print(string_concat(show(@Array<Future<Result<String, String>>>.0), "\\n"));
  pick(@Array<Future<Result<String, String>>>.0, 3)
}}

public fn main(-> @Nat)
  requires(true) ensures(true) effects(<IO, Http, Async>)
{{
  let @Array<Future<Result<String, String>>> = second();
  let @Nat = spin(0, {rounds});
  let @Array<Future<Result<String, String>>> = build([], {fresh});
  IO.print(string_concat(show(@Array<Future<Result<String, String>>>.1), "\\n"));
  IO.print(string_concat(show(@Array<Future<Result<String, String>>>.0), "\\n"));
  @Nat.0
}}
"""

INTERLEAVED = {"decimal": _INTERLEAVED_DECIMAL, "future": _INTERLEAVED_FUTURE}

#: `kept`'s modes for the first selection, by name.
MODES = {"second": 0, "third": 1, "seeded": 2}

#: The table in its region (3,000 values: the collections `second` and
#: `main` force compact it where it is) and grown (10,000 values put it in a
#: heap block of 16,384 entries, and the collections compact it there).
PLACEMENTS = {"region": 3_000, "grown": 10_000}

FRESH = 500


def _kept(mode: int, i: int) -> bool:
    """`kept` in Python."""
    if mode == 0:
        return i % 2 == 1
    if mode == 1:
        return i % 3 == 0
    if mode == 2:
        return ((i * 1103515245 + 12345) % 2147483648) % 5 < 2
    return i % 3 != 1


def _rounds(n: int, eager: bool) -> int:
    """Registrations that force a collection: eager collection collects at
    every allocation; ordinary collection fills the table, whose capacity
    after *n* live values is `_capacity(n)`, at least once."""
    return 64 if eager else 2 * _capacity(n)


def _interleaved_stdout(kind: str, n: int, mode: int) -> str:
    first = [i for i in range(n) if _kept(mode, i)]
    second = [first[j] for j in range(len(first)) if _kept(3, j)]
    if kind == "decimal":
        lines = [
            ",".join(str(i * 7919 + 13) for i in first),
            ",".join(str(i * 7919 + 13) for i in second),
            ",".join(str(-(j * 104729 + 7)) for j in range(FRESH)),
        ]
    else:
        lines = [f"{len(first)}/{len(first)}", f"{len(second)}/{len(second)}",
                 f"{FRESH}/{FRESH}"]
    return "".join(line + "\n" for line in lines)


@pytest.fixture
def host_stores(monkeypatch: pytest.MonkeyPatch) -> list[dict[str, dict[int, object]]]:
    """The host stores of each run, by kind: the dict `execute()` hands the
    Decimal and fused-async binders, read here by wrapping the binders."""
    import vera.codegen.api as api

    seen: list[dict[str, dict[int, object]]] = []
    for name in ("register_decimal", "register_async"):
        real = getattr(api, name)

        def wrapped(*args: object, _real: object = real) -> object:
            refs = args[3]
            assert isinstance(refs, dict)
            if not seen or seen[-1] is not refs:
                seen.append(refs)
            return _real(*args)  # type: ignore[operator]

        monkeypatch.setattr(api, name, wrapped)
    return seen


#: Wrap-table entry kinds, as `$register_wrapper` is passed them.
_ENTRY_KIND = {3: "decimal", 4: "future"}


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("mode", sorted(MODES))
@pytest.mark.parametrize("placement", sorted(PLACEMENTS))
@pytest.mark.parametrize("kind", sorted(INTERLEAVED))
def test_native_interleaved_survivors(
        kind: str, placement: str, mode: str, eager: bool,
        monkeypatch: pytest.MonkeyPatch,
        captured: list[tuple[wasmtime.Store, wasmtime.Instance]],
        host_stores: list[dict[str, dict[int, object]]]) -> None:
    """Survivors interleaved with dead values move down the table at each
    collection.  Each survivor prints its own value; each entry holds the
    handle its wrapper holds; the host store holds exactly the handles the
    table holds; and a collection after the run, with nothing left live,
    releases every one of them."""
    n = PLACEMENTS[placement]
    src = INTERLEAVED[kind].format(n=n, mode=MODES[mode], rounds=_rounds(n, eager),
                                   fresh=FRESH)
    compiled = _compile(src, eager, monkeypatch)
    result = compiled.result
    wat = _export_table(result.wat)
    wat, k = re.subn(r"\(func \$gc_collect\b", '(func $gc_collect (export "t.gc_collect")', wat)
    assert k == 1
    object.__setattr__(result, "wat", wat)
    ran = pipeline.run(result, "main", [])
    assert ran.ok, repr(ran.trap)
    assert ran.execution.stdout == _interleaved_stdout(kind, n, MODES[mode])

    store, inst = captured[-1]
    ex = inst.exports(store)
    memory = ex["vera.memory"]

    def g(name: str) -> int:
        return int(ex[f"t.{name}"].value(store))

    def word(addr: int) -> int:
        return int.from_bytes(memory.read(store, addr, addr + 4), "little")

    base, ptr = g("gc_wrap_base"), g("gc_wrap_ptr")
    assert (base < g("gc_heap_start")) == (placement == "region")
    handles: dict[str, list[int]] = {"decimal": [], "future": []}
    for entry in range(base, ptr, GC_WRAPTABLE_ENTRY_SIZE):
        header, entry_kind, handle = word(entry), word(entry + 4), word(entry + 8)
        # The entry's handle is its wrapper's: the wrapper's body is the
        # header's next word, and holds the handle, bit 31 set, at +4.
        assert handle == word(header + 8), (entry, header, handle)
        assert handle & 0x80000000
        handles[_ENTRY_KIND[entry_kind]].append(handle & 0x7FFFFFFF)
    refs = host_stores[-1]
    for name, held in handles.items():
        assert len(held) == len(set(held)), name
        # Every handle the store holds is in the table and every one the
        # table holds is in the store: none released early, none leaked.
        assert set(held) == set(refs.get(name, {})), name
    # The survivors and the fresh values are live at the end, so their
    # entries at least are in the table.
    first = len([i for i in range(n) if _kept(MODES[mode], i)])
    assert len(handles[kind]) >= FRESH + len([j for j in range(first) if _kept(3, j)])

    # Nothing is live once `main` has returned: one more collection releases
    # every handle and empties the table.
    collect = ex["t.gc_collect"]
    assert isinstance(collect, wasmtime.Func)
    collect(store)
    assert g("gc_wrap_ptr") == g("gc_wrap_base")
    assert {name: len(v) for name, v in refs.items()} == {name: 0 for name in refs}


@pytest.mark.skipif(NODE is None, reason="node is not installed")
@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("mode", sorted(MODES))
@pytest.mark.parametrize("placement", sorted(PLACEMENTS))
@pytest.mark.parametrize("kind", sorted(INTERLEAVED))
def test_browser_interleaved_survivors(kind: str, placement: str, mode: str, eager: bool,
                                       monkeypatch: pytest.MonkeyPatch,
                                       tmp_path: Path) -> None:
    """The same programs in the browser runtime, which exposes neither the
    table nor its stores: each survivor prints its own value."""
    n = PLACEMENTS[placement]
    src = INTERLEAVED[kind].format(n=n, mode=MODES[mode], rounds=_rounds(n, eager),
                                   fresh=FRESH)
    compiled = _compile(src, eager, monkeypatch)
    wasm = tmp_path / "wrap.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm),
         "--fn", "main"],
        capture_output=True, text=True, encoding="utf-8", timeout=300, check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out["error"] is None, out
    assert out["stdout"] == _interleaved_stdout(kind, n, MODES[mode])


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
    table = _run_native(_DECIMAL.format(n=50_000), False, monkeypatch, captured)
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
