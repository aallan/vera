"""Class instrument for #2112: no `State<T>` cell has a default, for any `T`,
so a handler in the program writes a cell's first value (spec §7.5.1), and
nothing outside the program runs a function that leaves a cell unhandled
(spec §12.3.3).

The matrix crosses three dimensions:

- the cell's type (`TYPES`, the ones `test_state_cell_rooting_2105.py`
  enumerates, which `test_every_cell_type_is_placed` holds to the compiler's
  own classes of type);
- how a function is run from outside (`FRONTS`): each command, the Python
  API, the browser runtime and the WASI host;
- whether a handler wrote the cell.

A cell no handler wrote is refused everywhere with E914, and a handler that
gives no first value is refused by the checker with E343, so no run reads the
module's placeholder.  A handled cell shows what its handler wrote, which is
no default of its type.

On 59be5c2b every front end ran the unhandled function: a cell of a pointer
type read address zero as its value.
"""

from __future__ import annotations

import inspect
import json
import shutil
import subprocess
import textwrap
import threading
import urllib.request
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.codegen_helpers import skip_map_inserts  # noqa: F401  (the fixture)
from tests.node_helpers import (
    EXNREF_FLAG, needs_node, node_command, run_harness)
from tests.test_state_cell_rooting_2105 import _CHURN, TYPES, Value
from tests.test_wasi_target import _serve_request, _WasmtimeServe
from vera import types
from vera.codegen import execute
from vera.codegen.assembly import calls_function, names_in_code
from vera.codegen.wasi import emit_wasi_component
from vera.lowering import state_cell_type_lowerable
from vera.runtime.server import make_server

pytestmark = pytest.mark.matrix(decides=[
    "vera/browser/runtime.mjs",
    "vera/checker/control.py",
    "vera/cli.py",
    "vera/codegen/api.py",
    "vera/codegen/assembly.py",
    "vera/codegen/core.py",
    "vera/codegen/wasi.py",
    "vera/command_errors.py",
    "vera/runtime/server.py",
    "vera/tester.py",
    "vera/wasm/calls_handlers.py",
])

ROOT = Path(__file__).resolve().parent.parent


# =====================================================================
# The programs
# =====================================================================

def _public(sig: str, row: str, body: str, ensures: str = "true") -> str:
    return (f"public fn {sig}\n  requires(true)\n  ensures({ensures})\n"
            f"  effects({row})\n{{\n  {body}\n}}\n")


def _reader(v: Value) -> str:
    """The cell type's declarations and `show`, which prints its value."""
    return (v.decls + _CHURN.replace("SIZE", "10").replace("BLOCKS", "0")
            + f"private fn show(@{v.type} -> @String)\n  requires(true)\n"
              f"  ensures(true)\n  effects(pure)\n{{\n  {v.show}\n}}\n\n")


def _handled(v: Value, body: str, first: str) -> str:
    """*body* under a handler of the cell, with *first* as its first value."""
    return (f"handle[State<{v.type}>](@{v.type} = {first}) {{ "
            f"get(@Unit) -> {{ resume(@{v.type}.0) }}, "
            f"put(@{v.type}) -> {{ resume(()) }} }} in {{ {body} }}")


#: What a run of each program does with the cell: `main` prints it, `handle`
#: answers it, and `agrees` says whether it is what the handler wrote.
def _main(v: Value, handled: bool) -> str:
    body = "IO.print(show(get(())))"
    row = "<IO>" if handled else f"<IO, State<{v.type}>>"
    return _reader(v) + _public(
        "main(@Unit -> @Unit)", row,
        _handled(v, body, v.first) if handled else body)


def _handle(v: Value, handled: bool) -> str:
    body = "Response(200, map_new(), show(get(())))"
    row = "<HttpServer>" if handled else f"<HttpServer, State<{v.type}>>"
    return _reader(v) + _public(
        "handle(@Request -> @Response)", row,
        _handled(v, body, v.first) if handled else body)


def _agrees(v: Value, handled: bool) -> str:
    body = f'show(get(())) == "{v.shows_first}"'
    row = "pure" if handled else f"<State<{v.type}>>"
    return _reader(v) + _public(
        "agrees(@Int -> @Bool)", row,
        _handled(v, body, v.first) if handled else body,
        "@Bool.result" if handled else "@Bool.result == @Bool.result")


# =====================================================================
# The front ends: each runs a program and gives what the cell shows, or the
# text of the refusal
# =====================================================================

def _written(source: str, tmp_path: Path) -> Path:
    path = tmp_path / "cell.vera"
    path.write_text(source, encoding="utf-8")
    return path


def _compiled(source: str) -> pipeline.Compiled:
    compiled = pipeline.compile(source)
    assert compiled.ok, compiled.diagnostics
    return compiled


def _by_run(v: Value, handled: bool, tmp_path: Path, *flags: str) -> str:
    ran = pipeline.cli("run", *flags, _written(_main(v, handled), tmp_path))
    assert ran.returncode == (0 if handled else 1), ran
    return ran.stdout.removesuffix("\n") if handled else ran.stderr


def _by_wasi(v: Value, handled: bool, tmp_path: Path) -> str:
    ran = _by_run(v, handled, tmp_path, "--target", "wasi-p2")
    if handled:
        return ran
    # The command refuses before it writes a component, and so does the
    # writer, which any caller of the Python API reaches.
    with pytest.raises(ValueError) as refused:
        emit_wasi_component(_compiled(_main(v, handled)).result)
    assert "[E914]" in ran
    return str(refused.value)


def _by_test(v: Value, handled: bool, tmp_path: Path) -> str:
    ran = pipeline.cli("test", "--distrust", "--trials", "3", "--json",
                       _written(_agrees(v, handled), tmp_path))
    report = json.loads(ran.stdout)
    [agrees] = [f for f in report["functions"] if f["name"] == "agrees"]
    if handled:
        assert ran.returncode == 0, report
        assert agrees["trials_passed"] == agrees["trials_run"] > 0, report
        return v.shows_first
    assert agrees["trials_run"] == 0, report
    return "\n".join(f"[{d['error_code']}] {d['description']}\n{d['fix']}"
                     for d in report["diagnostics"])


def _by_execute(v: Value, handled: bool, tmp_path: Path) -> str:
    compiled = _compiled(_main(v, handled))
    if handled:
        return pipeline.run(compiled).stdout
    with pytest.raises(RuntimeError) as refused:
        pipeline.run(compiled)
    return str(refused.value)


def _by_serve(v: Value, handled: bool, tmp_path: Path) -> str:
    result = _compiled(_handle(v, handled)).result
    if not handled:
        with pytest.raises(ValueError) as refused:
            make_server(result, port=0).server_close()
        return str(refused.value)
    httpd = make_server(result, port=0)
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    try:
        url = f"http://127.0.0.1:{httpd.server_address[1]}/"
        with urllib.request.urlopen(url, timeout=30) as answer:
            return str(answer.read().decode("utf-8"))
    finally:
        httpd.shutdown()
        httpd.server_close()


def _in_browser(source: str, tmp_path: Path, *args: str) -> dict[str, Any]:
    wasm = tmp_path / "cell.wasm"
    wasm.write_bytes(_compiled(source).result.wasm_bytes)
    done = run_harness(wasm, *args)
    assert done.returncode == 0, done.stderr
    report: dict[str, Any] = json.loads(done.stdout)
    return report


def _by_browser(v: Value, handled: bool, tmp_path: Path) -> str:
    report = _in_browser(_main(v, handled), tmp_path)
    if handled:
        assert report["error"] is None, report
        return str(report["stdout"])
    return str(report["error"])


FRONTS: dict[str, Callable[[Value, bool, Path], str]] = {
    "run": _by_run, "wasi": _by_wasi, "test": _by_test,
    "execute": _by_execute, "serve": _by_serve, "browser": _by_browser,
}
_FRONT_PARAMS = [
    pytest.param(name, marks=needs_node if name == "browser" else ())
    for name in FRONTS]


@pytest.mark.parametrize("ty", TYPES)
@pytest.mark.parametrize("front", _FRONT_PARAMS)
def test_an_unhandled_cell_is_refused(
        front: str, ty: str, tmp_path: Path) -> None:
    v = TYPES[ty]
    refusal = FRONTS[front](v, False, tmp_path)
    assert "[E914]" in refusal
    assert f"leaves `State<{v.type}>` unhandled" in refusal
    assert f"handle[State<{v.type}>](@{v.type} = " in refusal


@pytest.mark.parametrize("ty", TYPES)
@pytest.mark.parametrize("front", _FRONT_PARAMS)
def test_a_handled_cell_holds_what_its_handler_wrote(
        front: str, ty: str, tmp_path: Path) -> None:
    v = TYPES[ty]
    assert FRONTS[front](v, True, tmp_path) == v.shows_first


@pytest.mark.parametrize("ty", TYPES)
def test_a_handler_with_no_first_value_is_refused(ty: str) -> None:
    v = TYPES[ty]
    source = _reader(v) + _public(
        "main(@Unit -> @Unit)", "<IO>",
        f"handle[State<{v.type}>] {{ get(@Unit) -> {{ resume({v.first}) }}, "
        f"put(@{v.type}) -> {{ resume(()) }} }} "
        "in { IO.print(show(get(()))) }")
    [refused] = pipeline.check(source).errors
    assert refused.error_code == "E343"
    assert f"handle[State<{v.type}>](@{v.type} = " in refused.fix


def _generic_with_no_first_value(v: Value, clauses: str) -> str:
    """A generic function whose handler gives no first value, called at
    *v*'s type: the refusal is of the function, whatever calls it."""
    return (_reader(v) + "private forall<T> fn held(@T -> @T)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
            f"  handle[State<T>] {{ {clauses} }} in {{ get(()) }}\n}}\n\n"
            + _public("main(@Unit -> @Unit)", "pure",
                      f"let @{v.type} = held({v.first});\n  ()"))


@pytest.mark.parametrize("ty", TYPES)
def test_a_generic_handler_with_no_first_value_is_refused(ty: str) -> None:
    [refused] = pipeline.check(_generic_with_no_first_value(
        TYPES[ty], "put(@T) -> { resume(()) }")).errors
    assert refused.error_code == "E343"
    assert "handle[State<T>](@T = <its first value>)" in refused.fix


# =====================================================================
# The dimensions are the compiler's
# =====================================================================

#: Each class of type, and the cell of `TYPES` that stands for it, or why no
#: cell is of it once a program is compiled.
_PLACED: dict[type[types.Type], str] = {
    types.PrimitiveType: "int",
    types.AdtType: "data",
    types.FunctionType: "function",
    types.RefinedType: "refined",
}
_NO_CELL: dict[type[types.Type], str] = {
    types.UnresolvedAdtType: "a name the checker refused",
    types.TypeVar: "a clone's cell is of the type its instance gives",
    types.UnknownType: "the checker's error recovery",
}


def test_every_cell_type_is_placed() -> None:
    def below(cls: type[types.Type]) -> set[type[types.Type]]:
        direct = set(cls.__subclasses__())
        return direct.union(*map(below, direct))

    assert below(types.Type) == {*_PLACED, *_NO_CELL}
    assert set(_PLACED.values()) <= set(TYPES)
    cells = {name for name, ty in types.PRIMITIVES.items()
             if state_cell_type_lowerable(ty)}
    assert cells == {v.type for v in TYPES.values()} & set(types.PRIMITIVES)


# =====================================================================
# The reported programs
# =====================================================================

_BOX = """\
private data Box {
  MkBox(Int)
}

"""
_PEEK = """\
match get(()) {
    MkBox(@Int) -> @Int.0 + string_length("ABCDEFGHIJKLMNOP") - 16
  }"""
_PEEKS = _BOX + _public("peek(@Unit -> @Int)", "<State<Box>>", _PEEK)
_OPTION_MAIN = _public(
    "main(@Unit -> @Int)", "<State<Option<Int>>>",
    "match get(()) {\n    Some(@Int) -> @Int.0,\n    None -> 0 - 1\n  }")
_COUNTS = _public(
    "handle(@Request -> @Response)", "<HttpServer, State<Int>>",
    "put(get(()) + 1);\n  Response(200, map_new(), int_to_string(get(())))")


def test_repro_2112_a_box_no_handler_wrote_is_not_read(
        tmp_path: Path) -> None:
    """59be5c2b prints 5786930140093827657, the bytes at address zero."""
    ran = pipeline.cli("run", _written(_PEEKS, tmp_path), "--fn", "peek")
    assert (ran.returncode, ran.stdout) == (1, "")
    assert ran.stderr.startswith("[E914] Error at ")
    assert "handle[State<Box>](@Box = <its first value>) {" in ran.stderr


@pytest.mark.parametrize("flags", [(), ("--target", "wasi-p2")])
def test_repro_2112_an_option_no_handler_wrote_is_not_read(
        flags: tuple[str, ...], tmp_path: Path) -> None:
    """59be5c2b prints -1, as if the cell held `None`."""
    ran = pipeline.cli("run", *flags, _written(_OPTION_MAIN, tmp_path))
    assert (ran.returncode, ran.stdout) == (1, "")
    assert "[E914]" in ran.stderr


@needs_node
def test_repro_2112_the_browser_refuses_the_option(tmp_path: Path) -> None:
    report = _in_browser(_OPTION_MAIN, tmp_path)
    assert report["value"] is None
    assert report["error"].startswith("[E914] Function 'main' leaves ")


def test_repro_2112_serve_refuses_a_handler_that_counts(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """59be5c2b serves it, and answers `1` to every request."""
    def serves(*_: object, **__: object) -> None:
        raise ValueError("it serves")

    monkeypatch.setattr("vera.runtime.server.make_server", serves)
    ran = pipeline.cli("serve", _written(_COUNTS, tmp_path))
    assert ran.returncode == 1
    assert ran.stderr.startswith("[E914] Error at ")


def test_repro_2112_distrust_runs_no_function_with_an_unhandled_cell(
        tmp_path: Path) -> None:
    """59be5c2b runs it 100 times, each from a cell at zero."""
    source = _public(
        "bump(@Int -> @Int)", "<State<Int>>",
        'put(string_length("abc") + get(()));\n  get(())',
        "@Int.result * @Int.result * @Int.0 >= "
        "@Int.0 * @Int.result * @Int.result")
    ran = pipeline.cli(
        "test", "--distrust", "--json", _written(source, tmp_path))
    report = json.loads(ran.stdout)
    [bump] = report["functions"]
    assert bump["trials_run"] == 0
    assert "unhandled" in bump["reason"]
    assert [d["error_code"] for d in report["diagnostics"]] == ["E914"]


@pytest.mark.parametrize("clauses, body", [
    ("get(@Unit) -> { resume(MkBox(3)) }, put(@Box) -> { resume(()) }",
     "peek(())"),
    ("put(@Box) -> { resume(()) }", "peek(())"),
])
def test_repro_2112_a_handler_gives_the_first_value(
        clauses: str, body: str) -> None:
    """59be5c2b compiles both, and `main` prints 5786930140093827657: a
    clause's answer does not reach a call (spec §7.5.2)."""
    source = _PEEKS + _public(
        "main(@Unit -> @Int)", "pure",
        f"handle[State<Box>] {{ {clauses} }} in {{ {body} }}")
    [refused] = pipeline.check(source).errors
    assert refused.error_code == "E343"
    assert "handle[State<Box>](@Box = <its first value>)" in refused.fix


def test_repro_2112_an_int_cell_starts_at_nothing_either() -> None:
    """59be5c2b gives 0."""
    source = _public(
        "noget(@Unit -> @Int)", "pure",
        "handle[State<Int>] { put(@Int) -> { resume(()) } } in { get(()) }")
    [refused] = pipeline.check(source).errors
    assert refused.error_code == "E343"
    assert "handle[State<Int>](@Int = 0)" in refused.fix


def test_repro_2112_a_generic_handler_gives_the_first_value() -> None:
    """59be5c2b compiles it.  With this `get` clause `wi(41, 7)` is 7, the
    clause's own answer; with the `put` clause alone, as in the matrix, both
    instances read a cell nobody wrote.  A check that skips the handler of a
    generic function is caught here."""
    source = _BOX + (
        "private forall<T> fn wi(@T, @T -> @T)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  handle[State<T>] {\n"
        "    get(@Unit) -> { resume(@T.0) },\n"
        "    put(@T) -> { resume(()) }\n  } in { get(()) }\n}\n\n") + _public(
            "main(@Unit -> @Int)", "pure",
            "let @Box = wi(MkBox(41), MkBox(7));\n  wi(41, 7)")
    [refused] = pipeline.check(source).errors
    assert refused.error_code == "E343"
    assert "handle[State<T>](@T = <its first value>)" in refused.fix


# =====================================================================
# The refusal
# =====================================================================

def _run(source: str, tmp_path: Path, *args: str) -> pipeline.CliResult:
    return pipeline.cli("run", _written(source, tmp_path), *args)


def _fix_applied(source: str, name: str, refusal: str, **first: str) -> str:
    """*source* with *name* as E914's fix in *refusal* writes it: the row
    and the body the fix shows, around the body the function had.  *first*
    gives a cell type the value its placeholder stands for."""
    shown = textwrap.dedent(refusal.split("Fix:")[1].split("  See:")[0])
    assert f"  public fn {name}(...)\n" in shown, "it changes another function"
    code = shown.split(f"  public fn {name}(...)\n    ...\n")[1]
    code = textwrap.dedent(code.split("\n  }\n")[0])
    for ty, value in first.items():
        code = code.replace(f"(@{ty} = <its first value>)", f"(@{ty} = {value})")
    before, after = source.split(f"public fn {name}(")
    head, rest = after.split("  effects(", 1)
    _, rest = rest.split("\n{\n", 1)
    body, rest = rest.split("\n}\n", 1)
    assert code.count("<the body as it is>") == 1, code
    return (f"{before}public fn {name}({head}"
            + code.replace("<the body as it is>", body.strip())
            + "\n}\n" + rest)


_BUMP = _public(
    "bump(@Int -> @Int)", "<IO, State<Int>>",
    "let @Int = get(());\n  put(@Int.0 + @Int.1);\n"
    '  IO.print("b");\n  get(())')


def test_repro_2112_the_fix_runs_for_a_function_under_fn(
        tmp_path: Path) -> None:
    """The body keeps its slots, and the row its other effects."""
    refused = _run(_BUMP, tmp_path, "--fn", "bump", "--", "7").stderr
    fixed = _fix_applied(_BUMP, "bump", refused)
    assert "effects(<IO>)" in fixed
    ran = _run(fixed, tmp_path, "--fn", "bump", "--", "7")
    assert (ran.returncode, ran.stdout) == (0, "b\n"), (fixed, ran.stderr)
    assert pipeline.run(_compiled(fixed), "bump", [7]).execution.value == 7


def test_repro_2112_the_fix_runs_for_two_cells(tmp_path: Path) -> None:
    """A bare operation is the first cell's in the row, and is still."""
    source = _PEEKS + "\n" + _public(
        "pair(@Unit -> @Int)", "<State<Int>, State<Box>>",
        "put(4);\n  get(()) + peek(())")
    refused = _run(source, tmp_path, "--fn", "pair").stderr
    assert "leaves `State<Int>` and `State<Box>` unhandled" in refused
    assert (refused.index("handle[State<Box>](@Box = <its first value>)")
            < refused.index("handle[State<Int>](@Int = 0)"))
    fixed = _fix_applied(source, "pair", refused, Box="MkBox(3)")
    ran = _run(fixed, tmp_path, "--fn", "pair")
    assert (ran.returncode, ran.stdout) == (0, "7\n"), (fixed, ran.stderr)


def test_repro_2112_the_fix_runs_for_a_cell_typed_in_place(
        tmp_path: Path) -> None:
    """A handler keys its cell by a type name (E340), so the fix names the
    refinement the row writes in place."""
    source = _public("small(@Unit -> @Int)",
                     "<State<{ @Int | @Int.0 > 0 }>>", "get(()) + 1")
    refused = _run(source, tmp_path, "--fn", "small").stderr
    alias = "type Cell = { @Int | @Int.0 > 0 };"
    assert alias in refused
    fixed = alias + "\n\n" + _fix_applied(source, "small", refused, Cell="8")
    ran = _run(fixed, tmp_path, "--fn", "small")
    assert (ran.returncode, ran.stdout) == (0, "9\n"), (fixed, ran.stderr)


def test_repro_2112_the_fix_says_when_a_contract_loses_its_cell(
        tmp_path: Path) -> None:
    source = _public("up(@Unit -> @Unit)", "<State<Int>>", "put(get(()) + 1)",
                     "new(State<Int>) == old(State<Int>) + 1")
    said = "reads the cell with `old` or `new`"
    refused = _run(source, tmp_path, "--fn", "up").stderr
    assert said in refused
    fixed = _fix_applied(source, "up", refused)
    assert {d.error_code for d in pipeline.check(fixed).errors} == {"E177"}
    fixed = fixed.replace("new(State<Int>) == old(State<Int>) + 1", "true")
    assert _run(fixed, tmp_path, "--fn", "up").returncode == 0
    assert said not in _run(_BUMP, tmp_path, "--fn", "bump").stderr


_COUNTING_MAIN = _public(
    "main(@Unit -> @Unit)", "<IO, State<Int>>",
    "put(get(()) + 41);\n  IO.print(int_to_string(get(()) + 1))")


@pytest.mark.parametrize("front", [
    "run", "wasi", pytest.param("browser", marks=needs_node)])
def test_repro_2112_the_fix_runs_for_main(front: str, tmp_path: Path) -> None:
    """A page and a component call `main` alone, so advice to run another
    function is no fix there."""
    flags = {"run": (), "wasi": ("--target", "wasi-p2")}
    refused = _run(_COUNTING_MAIN, tmp_path).stderr
    if front == "browser":
        refused = str(_in_browser(_COUNTING_MAIN, tmp_path)["error"]) + "\n"
    fixed = _fix_applied(_COUNTING_MAIN, "main", refused)
    assert "another function" not in refused
    if front == "browser":
        report = _in_browser(fixed, tmp_path)
        assert (report["error"], report["stdout"]) == (None, "42")
        page = pipeline.cli("compile", "--target", "browser",
                            _written(fixed, tmp_path), "-o", tmp_path / "page")
        assert page.returncode == 0, page.stderr
        return
    ran = _run(fixed, tmp_path, *flags[front])
    assert (ran.returncode, ran.stdout) == (0, "42\n"), (fixed, ran.stderr)


def test_repro_2112_the_fix_runs_for_a_served_handle(tmp_path: Path) -> None:
    """`handle` is a keyword, so no function of the program can call it."""
    refused = pipeline.cli("serve", _written(_COUNTS, tmp_path)).stderr
    fixed = _compiled(_fix_applied(_COUNTS, "handle", refused)).result
    httpd = make_server(fixed, port=0)
    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{httpd.server_address[1]}/"
        for _ in range(2):
            with urllib.request.urlopen(url, timeout=30) as answer:
                assert answer.read() == b"1"
    finally:
        httpd.shutdown()
        httpd.server_close()


def test_repro_2112_the_fix_runs_for_a_server_component(
        tmp_path: Path) -> None:
    """The component builds, and answers where the `wasmtime` command is
    there to serve it."""
    flags = ("--target", "wasi-p2", "--world", "server")
    refused = pipeline.cli("compile", *flags, _written(_COUNTS, tmp_path),
                           "-o", tmp_path / "out").stderr
    fixed = _fix_applied(_COUNTS, "handle", refused)
    built = pipeline.cli("compile", *flags, _written(fixed, tmp_path),
                         "-o", tmp_path / "out")
    assert built.returncode == 0, built.stderr
    if shutil.which("wasmtime") is None:
        return
    component = emit_wasi_component(_compiled(fixed).result, world="server")
    with _WasmtimeServe(component, tmp_path,
                        flags=("-W", "exceptions=y")) as served:
        for _ in range(2):
            status, _headers, body = _serve_request(
                served.port, "GET", "/", [], "")
            assert (status, body) == (200, "1")


def test_repro_2112_the_fix_for_an_instance_runs(tmp_path: Path) -> None:
    """A generic function has no first value of `T` to write in its body:
    the fix for an instance is a function that calls it."""
    source = ("public forall<T> fn swap(@T -> @T)\n  requires(true)\n"
              "  ensures(true)\n  effects(<State<T>>)\n{\n"
              "  let @T = get(());\n  put(@T.1);\n  @T.0\n}\n\n")
    using = source + _public("main(@Unit -> @Int)", "pure",
                             _handled(TYPES["int"], "swap(4)", "9"))
    with pytest.raises(RuntimeError) as refused:
        execute(_compiled(using).result, "swap$Int", [4])
    handler = textwrap.dedent(
        str(refused.value).split("run that function:")[1].split("  See:")[0])
    assert "swap(...)" in handler
    fixed = source + _public("main(@Unit -> @Int)", "pure",
                             handler.strip().replace("...", "4"))
    assert _run(fixed, tmp_path).stdout == "0\n"


def test_repro_2112_a_library_of_state_functions_compiles(
        tmp_path: Path) -> None:
    """It exports nothing and is no failed compile: its importers handle
    the cell."""
    lib = "module lib;\n\n" + _public(
        "bump(@Unit -> @Int)", "<State<Int>>", "put(get(()) + 1);\n  get(())")
    main = "import lib(bump);\n\n" + _public(
        "main(@Unit -> @Int)", "pure", _handled(TYPES["int"], "bump(())", "4"))
    entry = pipeline.write_tree(tmp_path, {"main.vera": main, "lib.vera": lib})
    out = tmp_path / "lib.wasm"
    built = pipeline.cli("compile", tmp_path / "lib.vera", "-o", out)
    assert built.returncode == 0, built.stderr
    assert out.exists()
    assert pipeline.cli("run", entry).stdout == "5\n"


def test_repro_2112_a_target_that_calls_the_function_is_refused(
        tmp_path: Path) -> None:
    """A component's or a page's entry is its host's to call."""
    for source, *flags in (
            (_OPTION_MAIN, "--target", "browser"),
            (_OPTION_MAIN, "--target", "wasi-p2"),
            (_COUNTS, "--target", "wasi-p2", "--world", "server")):
        out = tmp_path / "out"
        built = pipeline.cli("compile", *flags, _written(source, tmp_path),
                             "-o", out)
        assert (built.returncode, out.exists()) == (1, False), flags
        assert built.stderr.startswith("[E914] Error at "), flags
    for source, world in ((_OPTION_MAIN, "cli"), (_COUNTS, "server")):
        with pytest.raises(ValueError, match=r"\[E914\]"):
            emit_wasi_component(_compiled(source).result, world=world)


def test_repro_2112_an_instance_of_a_generic_is_refused(
        tmp_path: Path) -> None:
    source = ("public forall<T> fn swap(@T -> @T)\n  requires(true)\n"
              "  ensures(true)\n  effects(<State<T>>)\n{\n"
              "  let @T = get(());\n  put(@T.1);\n  @T.0\n}\n\n"
              + _public("main(@Unit -> @Int)", "pure",
                        _handled(TYPES["int"], "swap(4)", "9")))
    assert _run(source, tmp_path).stdout == "9\n"
    with pytest.raises(RuntimeError, match=r"\[E914\]") as refused:
        execute(_compiled(source).result, "swap$Int", [4])
    assert "leaves `State<Int>` unhandled" in str(refused.value)


def test_repro_2112_a_program_with_another_export_still_runs(
        tmp_path: Path) -> None:
    """With no `main`, the first function a host can run is run."""
    source = _PEEKS + "\n" + _public("zero(@Unit -> @Int)", "pure", "8")
    ran = _run(source, tmp_path)
    assert (ran.returncode, ran.stdout.strip()) == (0, "8")
    with pytest.raises(RuntimeError, match=r"\[E914\]"):
        execute(_compiled(source).result, "peek")


_PRIVATE_MAIN = (
    _public("bump(@Unit -> @Int)", "<State<Int>>", "put(get(()) + 1);\n  get(())")
    + "\n" + _public("main(@Unit -> @Int)", "pure",
                     _handled(TYPES["int"], "bump(())", "4"))
    .replace("public fn main", "private fn main"))


def test_repro_2112_a_private_main_is_named(tmp_path: Path) -> None:
    """Nothing here can be run from outside, `main` because it is private:
    the refusal says that, and of each function why."""
    ran = _run(_PRIVATE_MAIN, tmp_path)
    assert ran.returncode == 1
    assert "[E905]" in ran.stderr
    assert "'main' is declared private" in ran.stderr
    assert "public fn bump: leaves a `State<T>` cell unhandled (E914)" in (
        ran.stderr)
    assert "private fn main: only the program can call it" in ran.stderr
    with pytest.raises(RuntimeError, match="'main' is declared private"):
        execute(_compiled(_PRIVATE_MAIN).result)


def test_repro_2112_a_private_function_asked_for_is_named(
        tmp_path: Path) -> None:
    """A module that exports nothing answers `--fn` as any other does."""
    ran = _run(_PRIVATE_MAIN, tmp_path, "--fn", "main")
    assert "[E906]" in ran.stderr
    assert "Function 'main' is declared private" in ran.stderr
    assert "[E914]" in _run(_PRIVATE_MAIN, tmp_path, "--fn", "bump").stderr
    missing = _run(_PRIVATE_MAIN, tmp_path, "--fn", "nope").stderr
    assert "Function 'nope' not found in exports. Available: (none)" in missing
    result = _compiled(_PRIVATE_MAIN).result
    with pytest.raises(RuntimeError, match="'main' is declared private"):
        execute(result, "main")
    with pytest.raises(RuntimeError, match=r"\[E914\]"):
        execute(result, "bump")


@pytest.mark.usefixtures("skip_map_inserts")
def test_repro_2112_the_list_says_why_of_each_function(
        tmp_path: Path) -> None:
    source = (_DROPPED + "\npublic forall<T> fn same(@T -> @T)\n"
              "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
              "  @T.0\n}\n\n" + _PRIVATE_MAIN)
    said = _run(source, tmp_path).stderr
    listed = [line.strip() for line in said.split(
        "Declared functions:\n")[1].split("\n  \n")[0].splitlines()]
    assert listed == [
        "private fn stop: only the program can call it",
        "public fn uses: dropped by code generation (E620)",
        "public fn same: generic, and no instance of it is exported",
        "public fn bump: leaves a `State<T>` cell unhandled (E914)",
        "private fn main: only the program can call it"]


def test_repro_2112_the_fallback_runs_an_export_only(tmp_path: Path) -> None:
    """`bump` comes first and is not exported, `main` is private: the first
    export is run, and the note says what `main` is."""
    source = _PRIVATE_MAIN + "\n" + _public("zero(@Unit -> @Int)", "pure", "8")
    ran = _run(source, tmp_path)
    assert (ran.returncode, ran.stdout) == (0, "8\n")
    assert ("no 'main' declared public — running public function 'zero'"
            in ran.stderr)
    assert pipeline.run(_compiled(source)).execution.value == 8


def test_repro_2112_a_target_names_the_private_entry(tmp_path: Path) -> None:
    private_handle = _public(
        "handle(@Request -> @Response)", "<HttpServer>",
        'Response(200, map_new(), "x")').replace("public fn", "private fn")
    path = _written(_PRIVATE_MAIN, tmp_path)
    for flags in (("--target", "browser"), ("--target", "wasi-p2")):
        built = pipeline.cli("compile", *flags, path, "-o", tmp_path / "out")
        assert built.returncode == 1
        assert "'main' is declared private" in built.stderr, flags
    with pytest.raises(ValueError, match="'handle' is declared private"):
        make_server(_compiled(private_handle).result, port=0).server_close()


@needs_node
def test_repro_2112_the_browser_names_the_entry(tmp_path: Path) -> None:
    """`call()` looks nothing up but the function it is given."""
    private = _in_browser(_PRIVATE_MAIN, tmp_path)
    assert private["error"] == "No exported function 'main'"
    asked = _in_browser(_PRIVATE_MAIN, tmp_path, "--fn", "bump")
    assert asked["error"].startswith("[E914] Function 'bump' leaves ")


#: A `decreases` on a function that calls itself nowhere is Tier 3.
_PROVED, _TIER3 = "@Int.result == @Int.0", "true)\n  decreases(0"


@pytest.mark.parametrize("ensures, distrust, refused", [
    pytest.param(_PROVED, False, False, id="proved"),
    pytest.param("true", False, False, id="trivial"),
    pytest.param(_TIER3, False, True, id="tier3"),
    pytest.param(_PROVED, True, True, id="proved-distrusted"),
    pytest.param("true", True, False, id="trivial-distrusted"),
    pytest.param(_TIER3, True, True, id="tier3-distrusted"),
])
def test_repro_2112_vera_test_refuses_what_it_would_run(
        ensures: str, distrust: bool, refused: bool, tmp_path: Path) -> None:
    """Spec §12.3.3: a function `vera test` does not have to run, one the
    verifier proved, has no E914; `--distrust` runs it, and it has."""
    source = _public("bump(@Int -> @Int)", "<State<Int>>",
                     "put(3);\n  @Int.0", ensures)
    flags = ("--distrust",) if distrust else ()
    ran = pipeline.cli("test", "--json", *flags, _written(source, tmp_path))
    report = json.loads(ran.stdout)
    [bump] = report["functions"]
    assert bump["trials_run"] == 0
    codes = [d["error_code"] for d in report["diagnostics"]]
    assert codes == (["E914"] if refused else []), report


# =====================================================================
# One place each
# =====================================================================

def _custom_sections(wasm: bytes) -> dict[str, bytes]:
    """The custom sections of a core module, by name, read from the binary
    format itself."""
    def number(at: int) -> tuple[int, int]:
        value = shift = 0
        while True:
            byte = wasm[at]
            value |= (byte & 0x7F) << shift
            at, shift = at + 1, shift + 7
            if byte < 0x80:
                return value, at

    assert wasm[:8] == b"\0asm\1\0\0\0"
    found: dict[str, bytes] = {}
    at = 8
    while at < len(wasm):
        kind = wasm[at]
        size, start = number(at + 1)
        at = start + size
        if kind == 0:
            length, name_at = number(start)
            name = wasm[name_at:name_at + length].decode("utf-8")
            assert name not in found, name
            found[name] = wasm[name_at + length:at]
    return found


def _unexported(source: str) -> dict[str, str]:
    """The module's own record of what it does not export."""
    record = json.loads(
        _custom_sections(_compiled(source).result.wasm_bytes)["vera.unexported"])
    assert isinstance(record, dict)
    return record


#: `uses` calls `stop`, which code generation drops: the skip is injected
#: (`skip_map_inserts`), so each test that reads this asks for that fixture.
_DROPPED = (
    "private fn stop(@Unit -> @Int)\n  requires(true)\n"
    "  ensures(true)\n  effects(<Exn<Int>>)\n{\n"
    "  map_size(map_insert(map_new(), 1, 2))\n}\n\n"
    + _public("uses(@Unit -> @Int)", "<Exn<Int>>", "stop(()) + 1"))


@pytest.mark.usefixtures("skip_map_inserts")
def test_repro_2112_the_record_is_of_public_functions(tmp_path: Path) -> None:
    """Spec §12.3.3: each public function the module does not export, and
    why.  `stop` is private, so it is in neither copy, and `--fn stop` is
    refused for that."""
    source = (_DROPPED + "\n" + _public("ok(@Unit -> @Int)", "pure", "8")
              + "\n" + _PEEKS)
    result = _compiled(source).result
    record = _unexported(source)
    assert set(record) == set(result.dropped_fns) == {"uses", "peek"}
    assert record["uses"].startswith("[E620] Function 'uses' calls ")
    assert result.exports == ["ok"]
    ran = _run(source, tmp_path, "--fn", "stop")
    assert "[E906]" in ran.stderr
    assert "Function 'stop' is declared private" in ran.stderr


@pytest.mark.usefixtures("skip_map_inserts")
def test_repro_2112_a_reason_with_no_fix_has_no_fix_heading() -> None:
    """E620 is a warning with no fix of its own."""
    source = _DROPPED + "\n" + _PEEKS
    record = _unexported(source)
    for name, refusal in _compiled(source).result.dropped_fns.items():
        assert refusal is not None
        assert ("Fix:" in record[name]) == bool(refusal.fix), record[name]
        assert record[name] == record[name].strip()
    assert "Fix:" not in record["uses"]
    assert "Fix:" in record["peek"]


@pytest.mark.usefixtures("skip_map_inserts")
def test_repro_2112_a_dropped_instance_is_in_the_record() -> None:
    """An instance of a public generic is a function of the module too."""
    source = (_DROPPED + "\npublic forall<T> fn twice(@T -> @T)\n"
              "  requires(true)\n  ensures(true)\n  effects(<Exn<Int>>)\n{\n"
              "  let @Int = uses(());\n  @T.0\n}\n\n"
              + _public("calls(@Unit -> @Int)", "<Exn<Int>>", "twice(3)")
              + "\n" + _public("ok(@Unit -> @Int)", "pure", "8"))
    assert set(_unexported(source)) == {"uses", "twice$Int", "calls"}


def test_repro_2112_the_module_and_python_hold_one_record() -> None:
    """The browser reads the module's section and every Python host reads
    `dropped_fns`: the same functions, for the same reasons."""
    source = _PEEKS + "\n" + _OPTION_MAIN
    result = _compiled(source).result
    record = _unexported(source)
    assert result.exports == []
    assert set(record) == set(result.dropped_fns) == {"peek", "main"}
    for name, refusal in result.dropped_fns.items():
        assert refusal is not None
        assert refusal.description in record[name]
        assert refusal.fix in record[name]


def test_repro_2112_a_module_that_exports_every_function_has_no_record(
) -> None:
    source = _public("main(@Unit -> @Int)", "pure", "3")
    wasm = _compiled(source).result.wasm_bytes
    assert "vera.unexported" not in _custom_sections(wasm)


def test_repro_2112_no_host_writes_a_cell() -> None:
    assert "initial_state" not in inspect.signature(execute).parameters
    runtime = (ROOT / "vera/browser/runtime.mjs").read_text(encoding="utf-8")
    assert "resetState" not in runtime


@needs_node
def test_repro_2112_a_reset_leaves_a_handled_program_running(
        tmp_path: Path) -> None:
    """`reset()` clears what a run captured, and the next run's handler
    writes the cell again."""
    wasm = tmp_path / "cell.wasm"
    source = _main(TYPES["int"], True)
    wasm.write_bytes(_compiled(source).result.wasm_bytes)
    script = tmp_path / "twice.mjs"
    runtime = (ROOT / "vera/browser/runtime.mjs").as_uri()
    script.write_text(
        "import { readFileSync } from 'node:fs';\n"
        f"import {{ initFromBytes, call, reset, getStdout }} from '{runtime}';\n"
        "await initFromBytes(readFileSync(process.argv[2]));\n"
        "call('main'); reset(); call('main');\n"
        "process.stdout.write(getStdout());\n", encoding="utf-8")
    done = subprocess.run(
        node_command(script, str(wasm), flags=(EXNREF_FLAG,)),
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert (done.returncode, done.stdout) == (0, "42"), done.stderr


# =====================================================================
# Text in the module is not its code
# =====================================================================

def _quotes(text: str, where: str) -> str:
    """A program that allocates nothing, copies nothing and holds *text*
    as a string of the module: in the record of a function it does not
    export, in a cell's export name, or as data."""
    cell = f'{{ @Int | string_length("{text}") > 0 }}'
    if where == "record":
        return (_public("f(@Unit -> @Int)", f"<State<{cell}>>", "get(())")
                + "\n" + _public("main(@Unit -> @Unit)", "<IO>",
                                 'IO.print("7")'))
    if where == "export":
        return (f"type Cell = {cell};\n\n" + _public(
            "main(@Unit -> @Unit)", "<IO>",
            "handle[State<Cell>](@Cell = 7) { "
            "get(@Unit) -> { resume(@Cell.0) }, "
            'put(@Cell) -> { resume(()) } } in { IO.print("7") }'))
    return _public("main(@Unit -> @Unit)", "<IO>", f'IO.print("{text}")')


_PLACES = ("record", "export", "data")


@pytest.mark.parametrize("where", _PLACES)
@pytest.mark.parametrize("helper", ["extend", "copy"])
def test_repro_2112_a_helper_a_string_names_is_not_called(
        helper: str, where: str, tmp_path: Path) -> None:
    """84994749 reads the module's strings as code.  `call $extend` in one
    adds `$extend` with no allocator beneath it, and the module does not
    assemble; `call $copy` adds a function nothing calls."""
    text = f"call ${helper}"
    source = _quotes(text, where)
    compiled = _compiled(source)
    assert text in compiled.wat, "the module does not hold the text"
    assert f"(func ${helper} " not in compiled.wat
    assert _run(source, tmp_path).stdout.strip() == (
        text if where == "data" else "7")


@pytest.mark.parametrize("where", _PLACES)
def test_repro_2112_a_component_reads_no_string_as_its_wrap_table(
        where: str, tmp_path: Path) -> None:
    """84994749 ends in a RuntimeError: the component's writer looks for the
    global of a table it does not place, and finds the text."""
    text = "global.get $gc_wrap_base"
    ran = _run(_quotes(text, where), tmp_path, "--target", "wasi-p2")
    assert (ran.returncode, ran.stdout.strip()) == (
        0, text if where == "data" else "7"), ran.stderr


def test_repro_2112_a_name_is_read_from_code_alone() -> None:
    for text in ('(data "global.get $copy")', "nop ;; $copy",
                 "call $f$copy", "call $copy$f"):
        assert not names_in_code(text, "copy"), text
    for text in ("global.get $copy", "(global $copy i32)"):
        assert names_in_code(text, "copy"), text
    for text in ('(data (i32.const 0) "call $copy")',
                 r'(data (i32.const 0) "\22call $copy")',
                 "nop ;; call $copy", "nop (; call $copy ;)",
                 "call $copy_all", "call $f$copy"):
        assert not calls_function(text, "copy"), text
    for text in ("call $copy", "(call $copy)", "return_call $copy",
                 '(data "call $copy") call $copy', "nop ;; x\ncall $copy"):
        assert calls_function(text, "copy"), text


# =====================================================================
# Names in a reason are the source's
# =====================================================================

_LIB_BOX = ("module lib;\n\n" + _BOX.replace("private", "public") + _public(
    "unbox(@Box -> @Int)", "pure",
    "match @Box.0 { MkBox(@Int) -> @Int.0 }"))


def _record_in(wasm: bytes) -> dict[str, str]:
    record = json.loads(_custom_sections(wasm)["vera.unexported"])
    assert isinstance(record, dict)
    return record


def test_repro_2112_the_fix_for_an_imported_type_runs(tmp_path: Path) -> None:
    """84994749 writes the type's link name, `mod$lib$Box`, which no program
    can: the reason is in neither `diagnostics` nor the pass over them."""
    main = "import lib(Box, unbox);\n\n" + _public(
        "main(@Unit -> @Int)", "<State<Box>>", "unbox(get(()))")
    entry = pipeline.write_tree(
        tmp_path, {"main.vera": main, "lib.vera": _LIB_BOX})
    refused = pipeline.cli("run", entry).stderr
    assert "leaves `State<Box>` unhandled" in refused
    fixed = _fix_applied(main, "main", refused, Box="MkBox(5)")
    entry.write_text(fixed, encoding="utf-8")
    ran = pipeline.cli("run", entry)
    assert (ran.returncode, ran.stdout) == (0, "5\n"), (fixed, ran.stderr)


@pytest.mark.usefixtures("skip_map_inserts")
def test_repro_2112_no_reason_holds_a_link_name(tmp_path: Path) -> None:
    """Whichever diagnostic the reason is: `peek`'s is E914, `calls`' is the
    E620 that names the function it calls.  The module's copy is written
    from the spelled text, so it and Python's are the same."""
    lib = _LIB_BOX + "\n" + _DROPPED.replace("fn uses", "fn uses_never")
    main = "import lib(Box, unbox, uses_never);\n\n" + _public(
        "peek(@Unit -> @Int)", "<State<Box>>", "unbox(get(()))") + "\n" + (
        _public("calls(@Unit -> @Int)", "<Exn<Int>>", "uses_never(())"))
    entry = pipeline.write_tree(
        tmp_path, {"main.vera": main, "lib.vera": lib})
    result = pipeline.compile(entry).result
    record = _record_in(result.wasm_bytes)
    assert set(record) == set(result.dropped_fns) == {"peek", "calls"}
    assert "'uses_never'" in record["calls"]
    for name, reason in result.dropped_fns.items():
        assert reason is not None
        assert "mod$" not in record[name], record[name]
        assert "mod$" not in reason.format(), reason.format()
        assert reason.description in record[name]
