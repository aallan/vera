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
import subprocess
import textwrap
import threading
import urllib.request
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.node_helpers import (
    EXNREF_FLAG, needs_node, node_command, run_harness)
from tests.test_state_cell_rooting_2105 import _CHURN, TYPES, Value
from vera import types
from vera.codegen import execute
from vera.codegen.wasi import emit_wasi_component
from vera.lowering import state_cell_type_lowerable
from vera.runtime.server import make_server

pytestmark = pytest.mark.matrix(decides=[
    "vera/browser/runtime.mjs",
    "vera/codegen/api.py",
    "vera/codegen/assembly.py",
    "vera/codegen/core.py",
    "vera/command_errors.py",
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
    return _by_run(v, handled, tmp_path, "--target", "wasi-p2")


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


# =====================================================================
# The refusal
# =====================================================================

def _run(source: str, tmp_path: Path, *args: str) -> pipeline.CliResult:
    return pipeline.cli("run", _written(source, tmp_path), *args)


def test_repro_2112_the_fix_is_a_program_that_runs(tmp_path: Path) -> None:
    """The handler E914 writes, for two cells, run as it says to."""
    source = _public(
        "bump(@Unit -> @Int)", "<State<Int>>", "put(get(()) + 1);\n  get(())")
    refused = _run(source, tmp_path).stderr
    handler = textwrap.dedent(
        refused.split("run that function:")[1].split("  See:")[0]).strip()
    fixed = source + "\n" + _public("main(@Unit -> @Int)", "pure", handler)
    ran = _run(fixed, tmp_path)
    assert (ran.returncode, ran.stdout) == (0, "1\n"), (handler, ran.stderr)
    pair = _public(
        "pair(@Unit -> @Int)", "<State<Int>, State<Bool>>", "bump(())")
    both = _run(pair + "\n" + source, tmp_path, "--fn", "pair").stderr
    assert "leaves `State<Int>` and `State<Bool>` unhandled" in both
    assert (both.index("handle[State<Int>](@Int = 0)")
            < both.index("handle[State<Bool>](@Bool = false)"))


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


# =====================================================================
# One place each
# =====================================================================

def _unexported(source: str) -> dict[str, str]:
    """The module's own record of what it does not export."""
    _, name, after = _compiled(source).result.wasm_bytes.partition(
        b"vera.unexported")
    assert name, "the module has no record"
    record, _ = json.JSONDecoder().raw_decode(
        after.decode("utf-8", errors="ignore"))
    assert isinstance(record, dict)
    return record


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
    assert b"vera.unexported" not in wasm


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
