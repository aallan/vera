"""A compiled module defines one function table, whatever it holds (#1739).

The class is a host refusing a component for how its tables are laid out.
A lifted closure is called through the module's function table, and so is
every host operation of a `--target wasi-p2` component, which its adapter
module writes there.  They used to be two tables, and `wasmtime serve`'s
pooling allocator admits one defined table per module, so a `--world
server` component whose handler held a closure did not load.
`vera/codegen/function_table.py` now lays out one table for both: the
closures first, the host operations after them.

A wrong layout has two outcomes, and the instrument sees both.  A second
table is refused by the pooling allocator, which the cells load every
component under, with its default limits.  An index that is off by any
amount calls another function, which traps on its type or answers with
another function's value, so every cell also runs the program and compares
its text with one written here by hand.

The instrument crosses:

- **the shape that makes the compiler emit an indirect call**: a lambda
  handed to each family of array built-in and to a prelude combinator, a
  closure with captures, a closure stored in a data type, a closure
  returned from a function, a closure built inside a closure, a generic
  function instantiated at a function type, closures chosen by the request,
  a closure beside an effect handler, and no closure at all;
- **the host operations beside it**: only the ones every program needs, and
  one performed inside a closure, so an indirect call runs within another;
- **how many closures**: from none to more than either world has host
  operations, so that every operation's index moves past every index it
  had when the two were apart;
- **the host**: the native host, the WASI command world under the built-in
  host, the server world loaded under the pooling allocator, and the server
  world answering a request under the stock `wasmtime serve` where that
  program is installed.
"""

from __future__ import annotations

import functools
import re
import shutil
from dataclasses import dataclass
from pathlib import Path

import pytest
import wasmtime
from wasmtime import _bindings as ffi
from wasmtime.component import Component

from tests import pipeline
from tests.kept import kept
from vera.codegen import CompileResult
from vera.codegen.wasi import emit_wasi_component
from vera.runtime.wasi_host import execute_wasi_p2

# A class instrument (tests/matrix_sample.py): a pull request runs a sample
# of its cells, and all of them when it changes this file or a module that
# decides which index of the function table a call goes through.
pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/assembly.py",
    "vera/codegen/closures.py",
    "vera/codegen/core.py",
    "vera/codegen/function_table.py",
    "vera/codegen/wasi.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/closures.py",
])

_needs_wasmtime_cli = pytest.mark.skipif(
    shutil.which("wasmtime") is None,
    reason="the stock wasmtime CLI (wasmtime serve) is not installed")


@functools.cache
def _pooling_engine() -> wasmtime.Engine:
    """An engine with the pooling allocator `wasmtime serve` uses, each limit
    on one module or component at wasmtime's default.  The totals, how many
    instances may be alive at once, are lowered: they reserve address space
    and refuse no component.  Exceptions are on, as in `vera run`'s engine
    (`vera/codegen/api.py`)."""
    config = wasmtime.Config()
    config.wasm_exceptions = True
    pool = ffi.wasmtime_pooling_allocation_config_new()
    ffi.wasmtime_pooling_allocation_config_total_component_instances_set(pool, 2)
    ffi.wasmtime_pooling_allocation_config_total_core_instances_set(pool, 4)
    ffi.wasmtime_pooling_allocation_config_total_memories_set(pool, 2)
    ffi.wasmtime_pooling_allocation_config_total_tables_set(pool, 2)
    ffi.wasmtime_pooling_allocation_strategy_set(config.ptr(), pool)
    ffi.wasmtime_pooling_allocation_config_delete(pool)
    return wasmtime.Engine(config)


# =====================================================================
# The programs
# =====================================================================

_PURE = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

#: What every program ends with: the same `text` printed by `main` and
#: answered by `handle`, so one expected string serves every host.
_ENTRIES = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  IO.print(text("/x"))
}}

public fn handle(@Request -> @Response)
  requires(true)
  ensures(true)
  effects({handle})
{{
  match @Request.0 {{
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_new(), text(@String.1))
  }}
}}
"""


@dataclass(frozen=True)
class Shape:
    """A body for `text(@String -> @String)`, the declarations it needs, and
    what it answers for the path `/x`."""

    body: str
    expected: str
    decls: str = ""
    io: bool = False
    #: Options the stock `wasmtime serve` needs for a reason of its own.
    flags: tuple[str, ...] = ()

    def source(self) -> str:
        row = "<IO>" if self.io else "pure"
        return (
            f"{self.decls}\n"
            "private fn text(@String -> @String)\n"
            f"  requires(true)\n  ensures(true)\n  effects({row})\n"
            f"{{\n  {self.body}\n}}\n"
            + _ENTRIES.format(handle="<HttpServer, IO>" if self.io else "<HttpServer>"))


_INT_FN = "type IntToInt = fn(Int -> Int) effects(pure);\n"
_ADDER = (
    f"{_INT_FN}\nprivate fn adder(@Int -> @IntToInt)\n{_PURE}"
    "{\n  fn(@Int -> @Int) effects(pure) { @Int.0 - @Int.1 }\n}\n")

SHAPES: dict[str, Shape] = {
    "no_closure": Shape('string_concat("at ", @String.0)', "at /x"),
    "array_map": Shape(
        'string_join(array_map(["a", "b"], fn(@String -> @String) effects(pure)'
        ' { string_concat(@String.0, "!") }), " ")', "a! b!"),
    "array_filter": Shape(
        "int_to_string(array_length(array_filter([1, 5, 9], fn(@Int -> @Bool)"
        " effects(pure) { @Int.0 > 4 })))", "2"),
    "array_fold": Shape(
        "int_to_string(array_fold([1, 2, 3], 100, fn(@Int, @Int -> @Int)"
        " effects(pure) { @Int.1 - @Int.0 }))", "94"),
    "array_sort_by": Shape(
        "string_join(array_map(array_sort_by([2, 3, 1], fn(@Int, @Int -> @Ordering)"
        " effects(pure) { compare(@Int.0, @Int.1) }),"
        " fn(@Int -> @String) effects(pure) { int_to_string(@Int.0) }), \",\")", "3,2,1"),
    "option_map": Shape(
        "int_to_string(option_unwrap_or(option_map(Some(5), fn(@Int -> @Int)"
        " effects(pure) { @Int.0 * 3 }), 0))", "15"),
    "captures": Shape(
        'string_join(array_map(["a", "b"], fn(@String -> @String) effects(pure)'
        ' { string_concat(@String.1, @String.0) }), " ")', "/xa /xb"),
    "stored_in_data": Shape(
        "match Rule(fn(@Int -> @Int) effects(pure) { @Int.0 + 40 }, 2) {\n"
        "    Rule(@IntToInt, @Int) -> int_to_string(apply_fn(@IntToInt.0, @Int.0))\n  }",
        "42", f"{_INT_FN}\nprivate data Rule {{ Rule(IntToInt, Int) }}\n"),
    "returned": Shape(
        "let @IntToInt = adder(3);\n  int_to_string(apply_fn(@IntToInt.0, 10))",
        "7", _ADDER),
    "nested": Shape(
        "int_to_string(array_fold(array_map([1, 2], fn(@Int -> @Int) effects(pure)"
        " { array_fold([10, 20], @Int.0, fn(@Int, @Int -> @Int) effects(pure)"
        " { @Int.1 + @Int.0 }) }), 0, fn(@Int, @Int -> @Int) effects(pure)"
        " { @Int.1 * 2 + @Int.0 }))", "94"),
    "generic_at_function_type": Shape(
        "int_to_string(apply_fn(keep(adder(1)), 9))", "8",
        f"{_ADDER}\nprivate forall<T> fn keep(@T -> @T)\n{_PURE}{{\n  @T.0\n}}\n"),
    "chosen_by_the_request": Shape(
        "let @IntToInt = if @String.0 == \"/x\" then { fn(@Int -> @Int) effects(pure)"
        " { @Int.0 + 1 } } else { fn(@Int -> @Int) effects(pure) { @Int.0 + 2 } };\n"
        "  int_to_string(apply_fn(@IntToInt.0, 1))", "2", _INT_FN),
    "beside_a_handler": Shape(
        "int_to_string(array_fold(array_map([4, 0], fn(@Int -> @Int) effects(pure)"
        " { positive(@Int.0) }), 0, fn(@Int, @Int -> @Int) effects(pure)"
        " { @Int.1 * 10 + @Int.0 }))", "47",
        "private fn positive(@Int -> @Int)\n" + _PURE + "{\n"
        "  handle[Exn<Int>] {\n    throw(@Int) -> { @Int.0 }\n  } in {\n"
        "    if @Int.0 > 0 then { @Int.0 } else { throw(7) }\n  }\n}\n",
        # An `Exn` handler is the WebAssembly exceptions proposal, which
        # that host leaves off.
        flags=("-W", "exceptions=y")),
    "operation_inside": Shape(
        "let @Loud = fn(@String -> @String) effects(<IO>)"
        " { IO.stderr(\"seen\");\n    string_concat(@String.0, \"?\") };\n"
        "  apply_fn(@Loud.0, @String.0)",
        "/x?", "type Loud = fn(String -> String) effects(<IO>);\n", io=True),
}


def _many(count: int) -> Shape:
    """*count* distinct closures, each called once: closure `k` answers
    `k * k` more than it is given.  The answers are printed in call order,
    so two closures that change places change the text."""
    if count == 0:
        return SHAPES["no_closure"]
    calls = ", ".join(
        f"int_to_string(apply_fn(fn(@Int -> @Int) effects(pure) {{ @Int.0 + {k * k} }}, {k}))"
        for k in range(count))
    return Shape(f"string_join([{calls}], \",\")", ",".join(str(k * k + k) for k in range(count)))


#: None, one, and either side of each world's host operations.
COUNTS = (0, 1, 2, 27, 28, 29, 31, 32, 33, 70)

CELLS = {**SHAPES, **{f"closures_{n}": _many(n) for n in COUNTS}}


@kept
def _compiled(source: str) -> CompileResult:
    result = pipeline.compile(source, file="one_table.vera").result
    assert result.ok, result.diagnostics
    return result


# =====================================================================
# What a component's text says of its tables
# =====================================================================

_TABLE_RE = re.compile(r"^\s*\(table (?:\$\S+ )?(?:\(export \"[^\"]+\"\) )?(\d+)(?: \d+)? funcref\)$", re.M)
_ANY_TABLE_RE = re.compile(r"^\s*\(table\b", re.M)
_ELEM_RE = re.compile(r"^\s*\(elem \(i32\.const (\d+)\) func ([^)]*)\)$", re.M)


def _assert_one_table(wat: str) -> None:
    """*wat* defines one table, and its element segments fill distinct
    indices inside it."""
    sizes = _TABLE_RE.findall(wat)
    assert len(_ANY_TABLE_RE.findall(wat)) == len(sizes) == 1, sizes
    filled = [int(start) + i for start, names in _ELEM_RE.findall(wat)
              for i in range(len(names.split()))]
    assert filled, "no segment read"
    assert len(set(filled)) == len(filled), sorted(filled)
    assert max(filled) < int(sizes[0]), (max(filled), sizes[0])


def _served(shape: Shape, tmp_path: Path) -> tuple[int, str]:
    """What the stock `wasmtime serve`, with its default allocator, answers
    `GET /x`."""
    from tests.test_wasi_target import _serve_request, _WasmtimeServe

    component = emit_wasi_component(_compiled(shape.source()), world="server")
    with _WasmtimeServe(component, tmp_path, flags=shape.flags) as server:
        status, _, body = _serve_request(server.port, "GET", "/x", [], "")
    return status, body


# =====================================================================
# The reported instance
# =====================================================================

_REPRO_LINE = '    "hello from vera"\n'
_REPRO_WITH = (
    '    string_join(array_map(["hello", "from", "vera"],'
    ' fn(@String -> @String) effects(pure) { @String.0 }), " ")\n')


def _repro_source() -> str:
    example = Path(__file__).parent.parent / "examples" / "http_server.vera"
    text = example.read_text(encoding="utf-8")
    assert text.count(_REPRO_LINE) == 1
    return text.replace(_REPRO_LINE, _REPRO_WITH)


def test_repro_1739_loads_under_the_pooling_allocator() -> None:
    """`examples/http_server.vera` with its greeting built by `array_map`:
    refused as `defined tables count of 2 exceeds the per-instance limit of
    1`."""
    wat = emit_wasi_component(_compiled(_repro_source()), world="server")
    Component(_pooling_engine(), wat)
    _assert_one_table(wat)


@_needs_wasmtime_cli
def test_repro_1739_is_served(tmp_path: Path) -> None:
    from tests.test_wasi_target import _serve_request, _WasmtimeServe

    wat = emit_wasi_component(_compiled(_repro_source()), world="server")
    with _WasmtimeServe(wat, tmp_path) as server:
        status, _, body = _serve_request(server.port, "GET", "/", [], "")
    assert (status, body) == (200, "hello from vera")


def test_repro_the_engine_applies_the_limit() -> None:
    """The engine the cells load under refuses two tables, so a cell that
    loads says something."""
    two = "(component (core module (table 1 funcref) (table 1 funcref)))"
    with pytest.raises(wasmtime.WasmtimeError, match="defined tables count of 2"):
        Component(_pooling_engine(), two)


# =====================================================================
# The matrix
# =====================================================================

@pytest.mark.parametrize("name", CELLS)
@pytest.mark.parametrize("world", ("cli", "server"))
def test_the_component_defines_one_table(name: str, world: str) -> None:
    wat = emit_wasi_component(_compiled(CELLS[name].source()), world=world)
    Component(_pooling_engine(), wat)
    _assert_one_table(wat)


@pytest.mark.parametrize("name", CELLS)
@pytest.mark.parametrize("host", ("native", "wasi"))
def test_every_index_calls_its_function(name: str, host: str) -> None:
    shape = CELLS[name]
    result = _compiled(shape.source())
    if host == "wasi":
        assert execute_wasi_p2(result).stdout == shape.expected
        return
    ran = pipeline.run(result, "main")
    assert ran.trap is None, ran.trap
    assert ran.execution.stdout == shape.expected


@_needs_wasmtime_cli
@pytest.mark.parametrize("name", CELLS)
def test_the_stock_server_answers(name: str, tmp_path: Path) -> None:
    assert _served(CELLS[name], tmp_path) == (200, CELLS[name].expected)


@pytest.mark.parametrize("name", CELLS)
def test_the_core_module_holds_its_closures_alone(name: str) -> None:
    """The module the native host and the browser load has no host-operation
    index, and no table when it has no closure."""
    wat = _compiled(CELLS[name].source()).wat
    lifted = len(re.findall(r"^\s*\(func \$anon_", wat, re.M))
    assert _TABLE_RE.findall(wat) == ([str(lifted)] if lifted else [])
