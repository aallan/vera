"""The class instrument for #2008: a module declares the memory its layout fills.

A module's memory was declared one page, a constant (`(memory (export
"vera.memory") 1)` in `AssemblyMixin._assemble_module`), whatever the layout
placed in it.  The string pool lays every string literal and every
contract-failure message into data segments from address 0, and with the
allocator the shadow stack, the worklist and (for a host-handle program) the
wrap table follow, the heap above them.  A module whose data passed 65,536
bytes had a data segment outside its own memory and failed at instantiation;
one whose data stopped just short of it trapped at the first pointer a
function rooted on the shadow stack, before the allocator had grown memory
past the first page.  Every static stage accepted both.

The class is every place the layout's size reaches the module as a
constant.  The layout is computed once, in `_assemble_module`; the data
segments, `$heap_ptr`, `$gc_sp`, `$gc_stack_base`, `$gc_worklist_base`,
`$gc_heap_start`, `$gc_worklist_end` and the wrap table's three globals are
all derived from it, and the memory declaration was the one that was not.
It is now `initial_pages(layout_end)`: the pages that hold everything below
the heap, at least one.  `--target wasi-p2` reads that declaration and
raises it to cover the adapter's arena (`vera/codegen/wasi.py`, already a
derivation), and the browser bundle instantiates the module as compiled, so
each host is a dimension below rather than a second place to fix.

The matrix: data sizes either side of each of the first three page
boundaries (boundary - 1, boundary, boundary + 1, boundary + 64), crossed
with how the data arises (one long literal; many short literals;
contract-failure messages alone; a mix), the host (native, browser under
Node, `--target wasi-p2` under the built-in host) and the collector (as
compiled, and `VERA_EAGER_GC=1`).  Each program roots its last literal on
the shadow stack before it first allocates, reads the last byte of that
literal (the highest address the data holds, so a wrong offset is a wrong
byte, not only a missing trap), and builds an `Array` at run time.  A second
matrix puts the layout's own end, data plus the GC regions, either side of
the same boundaries, where the derived page count steps.
"""

from __future__ import annotations

import functools
import json
import re
import subprocess
from pathlib import Path

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import HAS_EXNREF, NEEDS_NODE_REASON, harness_command
from vera.runtime.wasi_host import execute_wasi_p2

pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/assembly.py",
    "vera/codegen/wasi.py",
])

PAGE = 65536

_C = "  requires(true)\n  ensures(true)\n  effects(pure)\n"
#: One element of the many-literals shape, and the padding of a checked
#: function's name: each makes one unit of data a few hundred bytes long.
UNIT_LITERAL = 240
NAME_PAD = 160
#: The shortest tail literal a calibrated program holds.
TAIL_MIN = 64
#: The last byte of the tail literal, which every program prints.
MARK = "Q"

SHAPES = ("one_literal", "many_literals", "messages", "mix")
HOSTS = ("native", "browser", "wasi")
COLLECTORS = ("as_compiled", "eager")
BOUNDARIES = (1, 2, 3)
OFFSETS = (-1, 0, 1, 64)


def _checked_name(i: int) -> str:
    return "m0" if i == 0 else f"m{i:05d}_" + "x" * NAME_PAD


def source(shape: str, units: int, long_len: int, tail_len: int) -> str:
    """A program whose data is a long literal of *long_len* bytes, *units*
    units of the shape's kind (array elements, checked functions or both)
    and a tail literal of *tail_len* bytes, interned last."""
    messages = shape in ("messages", "mix")
    literals = shape in ("many_literals", "mix")
    decls: list[str] = []
    if messages:
        # A chain of checked functions: each precondition's failure message
        # names its function, so each adds its own message to the data.
        decls.append("private fn m0(@Int -> @Int)\n" + _C + "{\n  @Int.0\n}\n")
        decls.extend(
            f"private fn {_checked_name(i)}(@Int -> @Int)\n"
            "  requires(@Int.0 > 0)\n  ensures(true)\n  effects(pure)\n"
            f"{{\n  {_checked_name(i - 1)}(@Int.0)\n}}\n"
            for i in range(1, units + 1))
    # The bulk literals sit in functions declared before `main`, so they
    # are interned before the tail literal, which `main` holds.
    decls.append(
        "private fn long_literal(@Unit -> @Nat)\n" + _C
        + f'{{\n  string_length("{"a" * long_len}")\n}}\n')
    if literals:
        elements = ", ".join(f'"{i:06d}{"e" * (UNIT_LITERAL - 6)}"'
                             for i in range(units))
        decls.append(
            "private fn many_literals(@Unit -> @Nat)\n" + _C
            + f"{{\n  array_length([{elements}])\n}}\n")
    # Called with the tail literal twice before anything else allocates:
    # pointers into the data are rooted on the shadow stack, which the
    # layout places directly above the data, before the program's first
    # allocation has grown memory.
    decls.append(
        "private fn touch(@String, @String -> @Nat)\n" + _C
        + "{\n  string_length(string_concat(@String.1, @String.0))\n}\n")
    # Its bounds-check message, and the separator, are interned here,
    # before the tail.
    decls.append(
        "private fn space(@Unit -> @String)\n" + _C + '{\n  " "\n}\n')
    decls.append(
        "private fn last_byte(@String -> @Nat)\n" + _C
        + "{\n  string_char_code(@String.0, "
        "nat_to_int(string_length(@String.0)) - 1)\n}\n")
    # The run-time array, built by a function declared here: the range's
    # precondition check interns a message (#1502), which is then interned
    # before the tail, and `main` calls it only after `touch`, so nothing
    # allocates before the tail's pointers are rooted.
    decls.append(
        "private fn two_thousand(@Unit -> @Array<Int>)\n" + _C
        + "{\n  array_range(0, 2000)\n}\n")
    body = [f'  let @String = "{"t" * (tail_len - 1)}{MARK}";',
            "  let @Nat = touch(@String.0, @String.0);",
            "  IO.print(int_to_string(nat_to_int(long_literal(()))));",
            '  IO.print(space(()));']
    if literals:
        body += ["  IO.print(int_to_string(nat_to_int(many_literals(()))));",
                 '  IO.print(space(()));']
    if messages:
        body += [f"  IO.print(int_to_string({_checked_name(units)}(1)));",
                 '  IO.print(space(()));']
    body += ["  IO.print(int_to_string(nat_to_int(@Nat.0)));",
             '  IO.print(space(()));',
             "  IO.print(int_to_string(nat_to_int(last_byte(@String.0))));",
             '  IO.print(space(()));',
             "  let @Array<Int> = two_thousand(());",
             "  IO.print(int_to_string(nat_to_int(array_length(@Array<Int>.0))))"]
    decls.append("public fn main(@Unit -> @Unit)\n  requires(true)\n"
                 "  ensures(true)\n  effects(<IO>)\n{\n"
                 + "\n".join(body) + "\n}\n")
    return "\n".join(decls)


def expected_stdout(shape: str, units: int, long_len: int, tail_len: int) -> str:
    fields = [str(long_len)]
    if shape in ("many_literals", "mix"):
        fields.append(str(units))
    if shape in ("messages", "mix"):
        fields.append("1")
    fields += [str(2 * tail_len), str(ord(MARK)), "2000"]
    return " ".join(fields)


def _data_end(src: str) -> int:
    compiled = pipeline.compile(src, file="pages.vera")
    assert compiled.ok, [d.description[:120] for d in compiled.errors]
    assert compiled.generator is not None
    return compiled.generator.string_pool.heap_offset


@kept
def _rates(shape: str) -> tuple[int, int]:
    """The data a shape's program holds with no units, a 1-byte long literal
    and a 1-byte tail, and the bytes one unit adds: measured, not assumed."""
    if shape == "one_literal":
        return _data_end(source(shape, 0, 1, 1)), 0
    one = _data_end(source(shape, 1, 1, 1))
    two = _data_end(source(shape, 2, 1, 1))
    return 2 * one - two, two - one


@kept
def calibrated(shape: str, data_end: int) -> tuple[str, str]:
    """The source of a *shape* program whose data ends at *data_end*
    exactly, and what it prints."""
    base, unit = _rates(shape)
    room = data_end - base  # bytes beyond the 1-byte long and tail
    if shape == "one_literal":
        units, long_len = 0, room - TAIL_MIN + 1
    elif shape == "mix":
        long_len = room // 2
        units = (room - long_len - TAIL_MIN) // unit
    else:
        long_len, units = 1, (room - TAIL_MIN) // unit
    tail_len = data_end - base - units * unit - (long_len - 1) + 1
    # A message names its line, so a unit can add a digit to a message
    # below it: measured once more, the tail takes up the difference (it
    # is written after every declaration, and moves no line).
    tail_len += data_end - _data_end(source(shape, units, long_len, tail_len))
    assert tail_len >= TAIL_MIN
    src = source(shape, units, long_len, tail_len)
    return src, expected_stdout(shape, units, long_len, tail_len)


def _compile(src: str, collector: str, monkeypatch: pytest.MonkeyPatch) -> pipeline.Compiled:
    if collector == "eager":
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    else:
        monkeypatch.delenv("VERA_EAGER_GC", raising=False)
    compiled = pipeline.compile(src, file="pages.vera")
    assert compiled.ok, [d.description[:120] for d in compiled.errors]
    return compiled


def _global(wat: str, name: str) -> int | None:
    m = re.search(rf"\(global \${name} [^\n]*\(i32\.const (\d+)\)\)", wat)
    return int(m.group(1)) if m else None


def assert_memory_holds_the_layout(compiled: pipeline.Compiled) -> int:
    """The declared pages hold every region the module's own globals and
    data segments place below the heap, and no page more.  Read from the
    module text, not from the function that computed it."""
    wat = compiled.wat
    declared = re.search(r'\(memory \(export "vera\.memory"\) (\d+)\)', wat)
    assert declared, "the module declares no memory"
    pages = int(declared.group(1))
    ends = [compiled.generator.string_pool.heap_offset]  # type: ignore[union-attr]
    for name in ("gc_heap_start", "gc_worklist_base", "gc_worklist_end",
                 "gc_wrap_end"):
        value = _global(wat, name)
        if value is not None:
            ends.append(value)
    layout_end = max(ends)
    assert pages * PAGE >= layout_end, (pages, layout_end)
    assert pages == 1 or (pages - 1) * PAGE < layout_end, (pages, layout_end)
    return layout_end


def run_on(host: str, compiled: pipeline.Compiled, tmp_path: Path) -> str:
    """What the module prints on *host*; a trap fails the cell."""
    if host == "native":
        ran = pipeline.run(compiled.result, "main", [])
        assert ran.ok, repr(ran.trap)
        return ran.execution.stdout
    if host == "wasi":
        return execute_wasi_p2(compiled.result).stdout
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
    wasm = tmp_path / "pages.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm),
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert proc.returncode == 0, proc.stderr
    result = json.loads(proc.stdout)
    assert not result.get("error"), result.get("error")
    return str(result["stdout"])


def _cell(shape: str, data_end: int, host: str, collector: str,
          monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> pipeline.Compiled:
    src, want = calibrated(shape, data_end)
    compiled = _compile(src, collector, monkeypatch)
    pool = compiled.generator.string_pool  # type: ignore[union-attr]
    # The instrument's own premises: the data ends where the cell says, and
    # the literal whose last byte is printed is the last thing it holds.
    assert pool.heap_offset == data_end
    value, offset, length = pool.entries()[-1]
    assert value.endswith(MARK) and offset + length == data_end
    assert run_on(host, compiled, tmp_path) == want
    assert_memory_holds_the_layout(compiled)
    return compiled


# =====================================================================
# The matrix: the data's end either side of a page boundary
# =====================================================================

@pytest.mark.parametrize("collector", COLLECTORS)
@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("shape", SHAPES)
@pytest.mark.parametrize("offset", OFFSETS)
@pytest.mark.parametrize("boundary", BOUNDARIES)
def test_data_either_side_of_a_page_boundary_runs(
    boundary: int, offset: int, shape: str, host: str, collector: str,
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    _cell(shape, boundary * PAGE + offset, host, collector,
          monkeypatch, tmp_path)


# =====================================================================
# The matrix: the layout's end (data and GC regions) either side of one
# =====================================================================

@functools.cache
def _gc_regions() -> int:
    """The bytes the allocator's fixed regions add above the stack's base,
    read from a compiled module's own globals.  The base is the data's end
    rounded up to the shadow stack's chunk (#1719), which divides a page:
    a layout either side of a boundary is data either side of a base whose
    regions end on it, and the cells below place it there."""
    src, _ = calibrated("one_literal", 1000)
    compiled = pipeline.compile(src, file="pages.vera")
    start = _global(compiled.wat, "gc_heap_start")
    base = _global(compiled.wat, "gc_stack_base")
    assert start is not None and base is not None and PAGE % base == 0
    return start - base


@pytest.mark.parametrize("collector", COLLECTORS)
@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("offset", OFFSETS)
@pytest.mark.parametrize("boundary", (2, 3, 4))
def test_layout_either_side_of_a_page_boundary_runs(
    boundary: int, offset: int, host: str, collector: str,
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    data_end = boundary * PAGE + offset - _gc_regions()
    compiled = _cell("one_literal", data_end, host, collector,
                     monkeypatch, tmp_path)
    pages = int(re.search(r'\(memory \(export "vera\.memory"\) (\d+)\)',
                          compiled.wat).group(1))  # type: ignore[union-attr]
    assert pages == (boundary if offset <= 0 else boundary + 1)


# =====================================================================
# The reported instance and the edges, unparametrised
# =====================================================================

ISSUE_PROGRAM = (
    "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
    "  effects(<IO>)\n{{\n"
    '  IO.print(int_to_string(nat_to_int(string_length("{lit}"))))\n}}\n'
)


def test_repro_2008_the_reported_instance_runs() -> None:
    """The issue's program: a 65,600-character literal.  It trapped at
    instantiation with an out-of-bounds access; it prints its length."""
    compiled = pipeline.compile(ISSUE_PROGRAM.format(lit="a" * 65600),
                                file="big.vera")
    assert compiled.ok
    ran = pipeline.run(compiled.result, "main", [])
    assert ran.ok, repr(ran.trap)
    assert ran.execution.stdout == "65600"
    assert_memory_holds_the_layout(compiled)


def test_repro_2008_data_ending_on_the_first_page_boundary_runs(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    """Data ending at 65,536 exactly fits one page, and the shadow stack
    above it does not: the roots pushed around `touch`'s first allocation
    were written past the end of the declared memory before anything had
    grown it."""
    _cell("one_literal", PAGE, "native", "as_compiled", monkeypatch, tmp_path)


def test_repro_2008_data_inside_the_first_page_with_its_stack_outside_runs(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    """Data that ends 8 bytes short of the first page: every data segment
    fits the one page declared, and the shadow stack directly above it does
    not, so a root pushed before the first allocation lands past it.  Not
    the issue's instance, the same mechanism: the declaration did not hold
    the layout's GC regions either."""
    _cell("one_literal", PAGE - 8, "native", "as_compiled",
          monkeypatch, tmp_path)


def test_repro_2008_data_past_two_pages_runs(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    """Data that ends one byte into the third page, from messages alone."""
    _cell("messages", 2 * PAGE + 1, "native", "as_compiled",
          monkeypatch, tmp_path)


def test_repro_2008_a_module_with_no_allocator_declares_its_data() -> None:
    """A module that holds data and no allocator: the declaration holds the
    data alone, and the module instantiates."""
    src = ("public fn f(-> @Nat)\n" + _C
           + '{\n  string_length("' + "a" * (PAGE + 10) + '")\n}\n')
    compiled = pipeline.compile(src, file="noalloc.vera")
    assert compiled.ok
    assert _global(compiled.wat, "gc_heap_start") is None
    ran = pipeline.run(compiled.result, "f", [])
    assert ran.ok, repr(ran.trap)
    assert ran.execution.value == PAGE + 10
    assert assert_memory_holds_the_layout(compiled) == PAGE + 10


def test_repro_2008_the_wrap_table_is_inside_the_declared_memory() -> None:
    """A program that may hold a host handle places the 64 KiB wrap table between
    the worklist and the heap; the declaration holds it too."""
    src = ("private fn body(@String -> @String)\n  requires(true)\n  ensures(true)\n"
           "  effects(<Http, Async>)\n{\n"
           "  let @Future<Result<String, String>> = async(Http.get(@String.0));\n"
           '  result_unwrap_or(await(@Future<Result<String, String>>.0), "")\n}\n\n'
           "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
           "  effects(<IO, Http, Async>)\n{\n"
           '  let @String = "' + "a" * 60000 + '";\n'
           '  IO.print(if string_length(@String.0) == 1 then { body(@String.0) } else { "7" })\n}\n')
    compiled = pipeline.compile(src, file="wrap.vera")
    assert compiled.ok, [d.description[:120] for d in compiled.errors]
    wrap_end = _global(compiled.wat, "gc_wrap_end")
    assert wrap_end is not None
    ran = pipeline.run(compiled.result, "main", [])
    assert ran.ok, repr(ran.trap)
    assert ran.execution.stdout == "7"
    assert assert_memory_holds_the_layout(compiled) == wrap_end
