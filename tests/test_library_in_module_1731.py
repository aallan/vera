"""The standard library compiled into the module (part of #1731).

The library is Vera source in the package (``vera/library/*.vera``), and a
compiled module holds a library function exactly when the program reaches
it (spec section 9.1.2): the one set the typed program computes
(``TypedProgram.library``).  The library's own bodies verify once, here,
against their own contracts, and a failure inside a library body is told
against the program's call, never a line of the library's source (spec
sections 0.5.1 and 11.8.5).

The class instrument crosses every library function with every way a
program can reach it (called directly, only through another library
function, inside a function value, only in a contract, only from a generic
instance) and both hosts, and asserts that the module's functions, read
from the binary's name section, are the reachable set this file computes
from the library's own call graph, and that the program prints what the
function computes.  The red-first pins are the ``repro`` functions.
"""

from __future__ import annotations

import collections
import dataclasses
import functools
import json
import shutil
import subprocess
from collections.abc import Iterator
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast

pytestmark = pytest.mark.matrix(decides=[
    "vera/typed.py",
    "vera/prelude.py",
    "vera/codegen/core.py",
    "vera/obligations/table.py",
])

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "vera" / "library"
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")


# ---------------------------------------------------------------------------
# The library's call graph, read from its files here, not from the compiler
# ---------------------------------------------------------------------------


def _nodes(node: object) -> Iterator[ast.Node]:
    """Every AST node under *node*, *node* included."""
    stack: list[object] = [node]
    while stack:
        item = stack.pop()
        if isinstance(item, ast.Node):
            yield item
            stack.extend(getattr(item, f.name)
                         for f in dataclasses.fields(item))
        elif isinstance(item, (list, tuple)):
            stack.extend(item)


def _called(node: object) -> set[str]:
    return {n.name for n in _nodes(node) if isinstance(n, ast.FnCall)}


@functools.cache
def library_graph() -> dict[str, frozenset[str]]:
    """Each library function, and the library functions its declaration
    (contracts and body) calls."""
    decls: dict[str, ast.FnDecl] = {}
    for path in sorted(LIBRARY.glob("*.vera")):
        program = pipeline.parse(path).program
        for tld in program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                decls[tld.decl.name] = tld.decl
    return {name: frozenset(_called(decl) & decls.keys())
            for name, decl in decls.items()}


def reachable(source: str) -> set[str]:
    """The library functions a program reaches: those its own code calls,
    closed under the library's call graph."""
    graph = library_graph()
    found = _called(pipeline.parse(source).program) & graph.keys()
    pending = list(found)
    while pending:
        for callee in graph[pending.pop()]:
            if callee not in found:
                found.add(callee)
                pending.append(callee)
    return found


# ---------------------------------------------------------------------------
# The module's functions, read from the binary
# ---------------------------------------------------------------------------


def _uleb(data: bytes, at: int) -> tuple[int, int]:
    result = shift = 0
    while True:
        byte = data[at]
        at += 1
        result |= (byte & 0x7F) << shift
        shift += 7
        if not byte & 0x80:
            return result, at


def _name(data: bytes, at: int) -> tuple[str, int]:
    size, at = _uleb(data, at)
    return data[at:at + size].decode("utf-8"), at + size


def _limits(data: bytes, at: int) -> int:
    flags, at = _uleb(data, at)
    _, at = _uleb(data, at)
    if flags & 1:
        _, at = _uleb(data, at)
    return at


def module_functions(wasm: bytes) -> set[str]:
    """The names of the functions the module defines (its imports left
    out), from the name section's function names."""
    assert wasm[:4] == b"\0asm", "not a WebAssembly module"
    at, imported, names = 8, 0, {}
    while at < len(wasm):
        section = wasm[at]
        size, at = _uleb(wasm, at + 1)
        end = at + size
        if section == 2:
            count, cur = _uleb(wasm, at)
            for _ in range(count):
                _, cur = _name(wasm, cur)
                _, cur = _name(wasm, cur)
                kind = wasm[cur]
                cur += 1
                if kind == 0:  # function: a type index
                    imported += 1
                    _, cur = _uleb(wasm, cur)
                elif kind == 1:  # table: a reference type, limits
                    cur = _limits(wasm, cur + 1)
                elif kind == 2:  # memory: limits
                    cur = _limits(wasm, cur)
                elif kind == 3:  # global: a value type, mutability
                    cur += 2
                elif kind == 4:  # tag: an attribute, a type index
                    _, cur = _uleb(wasm, cur + 1)
                else:
                    raise AssertionError(f"import kind {kind}")
        elif section == 0:
            title, cur = _name(wasm, at)
            while title == "name" and cur < end:
                sub, cur = wasm[cur], cur + 1
                sub_size, cur = _uleb(wasm, cur)
                if sub == 1:
                    count, inner = _uleb(wasm, cur)
                    for _ in range(count):
                        index, inner = _uleb(wasm, inner)
                        names[index], inner = _name(wasm, inner)
                cur += sub_size
        at = end
    return {name for index, name in names.items() if index >= imported}


def held_library(wasm: bytes) -> set[str]:
    """The library functions the module holds: each defined function whose
    source name (a clone's base, the symbol's ``:`` dropped) is one."""
    graph = library_graph()
    return {name.removeprefix(":").split("$")[0]
            for name in module_functions(wasm)} & graph.keys()


# ---------------------------------------------------------------------------
# Programs
# ---------------------------------------------------------------------------

_HEAD = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

#: Helpers a cell's expression may call, none of them a library function.
_HELPERS = f"""\
private fn fix_obj(@Unit -> @Json)
{_HEAD}{{
  match json_parse("{{\\"n\\": 2.0, \\"s\\": \\"xy\\", \\"b\\": true, \\"arr\\": [1, 2, 3], \\"o\\": {{\\"k\\": 1}}}}") {{
    Ok(@Json) -> @Json.0,
    Err(@String) -> JNull
  }}
}}

private fn fix_arr(@Unit -> @Json)
{_HEAD}{{
  match json_parse("[1, 2, 3]") {{
    Ok(@Json) -> @Json.0,
    Err(@String) -> JNull
  }}
}}

private fn fix_html(@Unit -> @HtmlNode)
{_HEAD}{{
  HtmlElement("a", map_insert(map_new(), "href", "u"), [])
}}

private forall<T> fn some_flag(@Option<T> -> @Int)
{_HEAD}{{
  match @Option<T>.0 {{
    Some(@T) -> 1,
    None -> 0
  }}
}}

private fn int_or_zero(@Option<Int> -> @Int)
{_HEAD}{{
  match @Option<Int>.0 {{
    Some(@Int) -> @Int.0,
    None -> 0
  }}
}}

private fn ok_or_zero(@Result<Int, String> -> @Int)
{_HEAD}{{
  match @Result<Int, String>.0 {{
    Ok(@Int) -> @Int.0,
    Err(@String) -> 0
  }}
}}
"""

#: Each library function: an `@Int` expression that calls it on fixed
#: values, and the value it computes, from the function's definition
#: (spec sections 9.3 and 9.7) and the fixtures above.
USES: dict[str, tuple[str, int]] = {
    "json_get": ('some_flag(json_get(fix_obj(()), "s"))', 1),
    "json_array_get": ("some_flag(json_array_get(fix_arr(()), 1))", 1),
    "json_array_length": ("json_array_length(fix_arr(()))", 3),
    "json_keys": ("array_length(json_keys(fix_obj(())))", 5),
    "json_has_field": (
        'if json_has_field(fix_obj(()), "b") then { 7 } else { 0 }', 7),
    "json_type": ("nat_to_int(string_length(json_type(fix_obj(()))))", 6),
    "json_as_string": ('some_flag(json_as_string(JString("xy")))', 1),
    "json_as_number": ("some_flag(json_as_number(JNumber(2.5)))", 1),
    "json_as_bool": ("some_flag(json_as_bool(JBool(true)))", 1),
    "json_as_int": ("int_or_zero(json_as_int(JNumber(7.0)))", 7),
    "json_as_array": ("some_flag(json_as_array(fix_arr(())))", 1),
    "json_as_object": ("some_flag(json_as_object(fix_obj(())))", 1),
    "json_get_string": ('some_flag(json_get_string(fix_obj(()), "s"))', 1),
    "json_get_number": ('some_flag(json_get_number(fix_obj(()), "n"))', 1),
    "json_get_bool": ('some_flag(json_get_bool(fix_obj(()), "b"))', 1),
    "json_get_int": ('int_or_zero(json_get_int(fix_obj(()), "n"))', 2),
    "json_get_array": ('some_flag(json_get_array(fix_obj(()), "arr"))', 1),
    "html_attr": ('some_flag(html_attr(fix_html(()), "href"))', 1),
    "option_unwrap_or": ("option_unwrap_or(Some(5), 0)", 5),
    "option_map": (
        "int_or_zero(option_map(Some(5), "
        "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }))", 6),
    "option_and_then": (
        "int_or_zero(option_and_then(Some(5), "
        "fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0 * 2) }))", 10),
    "result_unwrap_or": (
        "result_unwrap_or(ok_four(()), 0)", 4),
    "result_map": (
        "ok_or_zero(result_map(ok_four(()), "
        "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }))", 5),
}

_OK_FOUR = f"""\
private fn ok_four(@Unit -> @Result<Int, String>)
{_HEAD}{{
  Ok(4)
}}
"""

#: The ways a program reaches a library function.
WAYS = ("direct", "via_library", "function_value", "contract", "generic")


def _main(call: str) -> str:
    return (
        "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        "  effects(<IO>)\n{\n"
        f"  IO.print(int_to_string({call}));\n  ()\n}}\n")


def program(expr: str, digest: int, way: str) -> str:
    """A program whose `main` prints *expr*'s value, reached *way*."""
    if way == "function_value":
        body = (f"array_map([0], fn(@Int -> @Int) effects(pure) "
                f"{{ {expr} }})[0]")
        use = f"private fn use_it(@Unit -> @Int)\n{_HEAD}{{\n  {body}\n}}\n"
        call = "use_it(())"
    elif way == "contract":
        use = (f"private fn use_it(@Unit -> @Int)\n  requires(true)\n"
               f"  ensures(@Int.result == {expr})\n  effects(pure)\n"
               f"{{\n  {digest}\n}}\n")
        call = "use_it(())"
    elif way == "generic":
        use = (f"private forall<T> fn use_it(@T -> @Int)\n{_HEAD}"
               f"{{\n  {expr}\n}}\n")
        call = "use_it(0)"
    else:
        use = f"private fn use_it(@Unit -> @Int)\n{_HEAD}{{\n  {expr}\n}}\n"
        call = "use_it(())"
    return "\n".join([_HELPERS, _OK_FOUR, use, _main(call)])


def _callers(name: str) -> list[str]:
    return sorted(g for g, calls in library_graph().items() if name in calls)


def _cells() -> Iterator[tuple[str, str]]:
    """Each library function with each way a program can reach it; one
    reached only through another library function where some library
    function calls it."""
    for name in sorted(library_graph()):
        for way in WAYS:
            if way != "via_library" or _callers(name):
                yield name, way


CELLS = list(_cells())


def _cell_program(name: str, way: str) -> tuple[str, int]:
    """The program of a cell, and what it prints."""
    if way == "via_library":
        name = _callers(name)[0]
    expr, digest = USES[name]
    return program(expr, digest, way if way != "via_library" else "direct"), digest


@functools.cache
def _compiled(name: str, way: str) -> tuple[str, int, bytes, str]:
    source, digest = _cell_program(name, way)
    compiled = pipeline.compile(source, file=f"cell_{name}_{way}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    return source, digest, compiled.wasm_bytes, pipeline.run(compiled).stdout


def _node(wasm: bytes, tmp_path: Path) -> str:
    path = tmp_path / "cell.wasm"
    path.write_bytes(wasm)
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(path)],
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    return str(out["stdout"])


def test_every_library_function_has_a_use() -> None:
    """A library function the instrument has no use for would escape it."""
    assert set(USES) == set(library_graph())


@pytest.mark.parametrize("path", sorted(LIBRARY.glob("*.vera")),
                         ids=lambda p: p.stem)
def test_each_library_file_is_canonical(path: Path) -> None:
    """The library's source is in the form `vera fmt` writes (spec 9.1.2),
    read as the compiler reads it, UTF-8 with its line ends normalised."""
    from vera.formatter import format_source
    from vera.parser import read_source

    text = read_source(path)
    assert format_source(text) == text


def test_the_package_data_carries_every_library_file() -> None:
    """The wheel and the sdist carry `vera/library/*.vera`: the package-data
    glob in `pyproject.toml` names them, and the distribution check
    requires each (`scripts/check_distribution.py`)."""
    import importlib.util
    import tomllib

    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    globs = data["tool"]["setuptools"]["package-data"]["vera"]
    files = sorted(LIBRARY.glob("*.vera"))
    assert files
    for path in files:
        relative = path.relative_to(ROOT / "vera").as_posix()
        assert any(Path(relative).match(glob) for glob in globs), relative
    spec = importlib.util.spec_from_file_location(
        "check_distribution", ROOT / "scripts" / "check_distribution.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module._library_files() == {
        path.relative_to(ROOT).as_posix() for path in files}


def test_the_distribution_check_refuses_a_wheel_without_a_library_file(
        tmp_path: Path) -> None:
    """An archive that drops one library file is refused, naming it."""
    import importlib.util
    import zipfile

    spec = importlib.util.spec_from_file_location(
        "check_distribution", ROOT / "scripts" / "check_distribution.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    name, version = module._project_identity()
    info = f"{name}-{version}.dist-info"
    members = {
        "vera/__init__.py": "", "vera/cli.py": "", "vera/grammar.lark": "",
        "vera/browser/harness.mjs": "", "vera/browser/runtime.mjs": "",
        f"{info}/METADATA": f"Name: {name}\nVersion: {version}\n",
        f"{info}/entry_points.txt": "[console_scripts]\nvera = vera.cli:main\n",
        f"{info}/RECORD": "", f"{info}/licenses/LICENSE": "",
        **{path: "" for path in module._library_files()},
    }
    whole = tmp_path / "whole.whl"
    with zipfile.ZipFile(whole, "w") as archive:
        for member, text in members.items():
            archive.writestr(member, text)
    module._check_wheel(whole, name, version)
    dropped = "vera/library/json.vera"
    short = tmp_path / "short.whl"
    with zipfile.ZipFile(short, "w") as archive:
        for member, text in members.items():
            if member != dropped:
                archive.writestr(member, text)
    with pytest.raises(ValueError, match=dropped):
        module._check_wheel(short, name, version)


def _installed_copy(site: Path) -> Path:
    """The files a wheel holds (every module of the `vera*` packages and
    the package data `pyproject.toml` names), copied under *site*; the
    copy's `vera` package is returned."""
    import tomllib

    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    package_data = data["tool"]["setuptools"]["package-data"]
    for source in (ROOT / "vera").rglob("*"):
        if not source.is_file() or "__pycache__" in source.parts:
            continue
        relative = source.relative_to(ROOT)
        wanted = source.suffix == ".py" or any(
            source.is_relative_to(ROOT.joinpath(*owner.split(".")))
            and source.relative_to(ROOT.joinpath(*owner.split("."))).match(glob)
            for owner, globs in package_data.items() for glob in globs)
        if wanted:
            target = site / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
    return site / "vera"


#: The start of a script run in an isolated interpreter that imports only
#: the copy under ``sys.argv[1]``.
_IN_COPY = (
    "import json, sys; sys.path.insert(0, sys.argv[1]); import vera; "
    "assert vera.__file__.startswith(sys.argv[1]), vera.__file__; ")

#: ``vera`` with the arguments after the copy's site.
_CLI = (_IN_COPY + "from vera.cli import main; "
        "sys.argv = ['vera', *sys.argv[2:]]; sys.exit(main())")

#: Each named built-in's record: its parameter and result types, or null.
_RECORDS = (
    _IN_COPY + "from vera.builtins import BUILTINS; "
    "from vera.types import pretty_type; "
    "print(json.dumps({n: [[pretty_type(p) for p in BUILTINS[n].signature.params], "
    "pretty_type(BUILTINS[n].signature.ret)] if n in BUILTINS else None "
    "for n in sys.argv[2:]}))")


def _in_copy(site: Path, script: str, *args: str | Path) -> list[str]:
    """The command that runs *script* in an isolated interpreter importing
    only the copy under *site*, with *args*; each test runs it itself."""
    import sys

    return [sys.executable, "-I", "-c", script, str(site), *map(str, args)]


def test_an_installed_copy_compiles_a_program_that_calls_the_library(
        tmp_path: Path) -> None:
    """The files a wheel holds, copied outside the checkout, compile and
    run a program that calls a library function, in an isolated
    interpreter that imports only that copy."""
    site = tmp_path / "site"
    assert (_installed_copy(site) / "library" / "json.vera").is_file()
    program = tmp_path / "length.vera"
    program.write_text(
        "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        "  effects(<IO>)\n{\n"
        '  IO.print(int_to_string(json_array_length(JArray([JNull, JNull]))));'
        "\n  ()\n}\n", encoding="utf-8")
    ran = subprocess.run(
        _in_copy(site, _CLI, "run", program), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert ran.returncode == 0, ran.stderr
    assert ran.stdout.strip() == "2"


# --- the registry's record of a library function is its declaration's ------

_IS_NULL = """
private fn json_is_null(@Json -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Json.0 {
    JNull -> true,
    JBool(@Bool) -> false,
    JNumber(@Float64) -> false,
    JString(@String) -> false,
    JArray(@Array<Json>) -> false,
    JObject(@Map<String, Json>) -> false
  }
}
"""


def _edit_the_library(package: Path) -> None:
    """In the copy *package*: `json_array_get`'s index retyped `@Nat` and a
    function, `json_is_null`, added, each in the library file alone, and
    the added function's `since` given, the one fact of its record a
    declaration has no place for."""
    json_file = package / "library" / "json.vera"
    text = json_file.read_text(encoding="utf-8")
    start = text.index("private fn json_array_get(@Json, @Int -> @Option<Json>)")
    end = text.index("\nprivate fn", start)
    text = text[:start] + text[start:end].replace("@Int", "@Nat") + text[end:]
    json_file.write_text(text + _IS_NULL, encoding="utf-8")
    registry = package / "builtins.py"
    since = "LIBRARY_SINCE: Mapping[str, str] = {\n"
    registry.write_text(registry.read_text(encoding="utf-8").replace(
        since, since + '    "json_is_null": "0.2.12",\n'), encoding="utf-8")


_CALLS_THE_EDITED_LIBRARY = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(if json_is_null(JNull) then { "null" } else { "other" });
  ()
}
"""


def test_repro_the_registry_follows_the_library_file(tmp_path: Path) -> None:
    """A function added to a library file, and a parameter type changed in
    one, reach the registry, `vera builtins --json` and the checker with
    no edit to a signature anywhere else: the record is built from the
    declaration."""
    site = tmp_path / "site"
    _edit_the_library(_installed_copy(site))
    records = subprocess.run(
        _in_copy(site, _RECORDS, "json_array_get", "json_is_null"),
        cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert records.returncode == 0, records.stderr
    assert json.loads(records.stdout) == {
        "json_array_get": [["Json", "Nat"], "Option<Json>"],
        "json_is_null": [["Json"], "Bool"],
    }
    listed = subprocess.run(
        _in_copy(site, _CLI, "builtins", "--json"), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert listed.returncode == 0, listed.stderr
    assert {"name": "json_is_null", "module": "core", "kind": "function",
            "since": "0.2.12"} in json.loads(listed.stdout)["items"]
    program = tmp_path / "is_null.vera"
    program.write_text(_CALLS_THE_EDITED_LIBRARY, encoding="utf-8")
    ran = subprocess.run(
        _in_copy(site, _CLI, "run", program), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert ran.returncode == 0, ran.stdout + ran.stderr
    assert ran.stdout.strip() == "null"


def test_a_library_function_without_a_since_is_refused(tmp_path: Path) -> None:
    """`LIBRARY_SINCE` holds the one fact a declaration cannot state, and
    the registry refuses to build when its keys are not exactly the
    library's functions."""
    site = tmp_path / "site"
    package = _installed_copy(site)
    json_file = package / "library" / "json.vera"
    json_file.write_text(
        json_file.read_text(encoding="utf-8") + _IS_NULL, encoding="utf-8")
    listed = subprocess.run(
        _in_copy(site, _CLI, "builtins", "--json"), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert listed.returncode != 0
    assert "LIBRARY_SINCE must name exactly the library's functions" in listed.stderr
    assert "missing ['json_is_null']" in listed.stderr


def test_repro_every_library_record_came_from_the_library() -> None:
    """The registry says where each record came from: every function a
    library file declares has a record built from that file, and no
    other record is lowered as a library body."""
    from vera.builtins import BUILTINS, Prelude

    declared: dict[str, str] = {}
    for path in sorted(LIBRARY.glob("*.vera")):
        for tld in pipeline.parse(path).program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                declared[tld.decl.name] = path.stem
    assert declared
    came_from = {
        name: getattr(spec.lowering, "file", None)
        for name, spec in BUILTINS.items()
        if isinstance(spec.lowering, Prelude)}
    assert came_from == declared


def test_the_call_graph_is_not_empty() -> None:
    """The graph has edges: a reading that found none would make the
    `via_library` axis empty and every cell's set a single function."""
    assert any(library_graph().values())
    assert _callers("json_get")


@pytest.mark.parametrize(("name", "way"), CELLS,
                         ids=[f"{n}-{w}" for n, w in CELLS])
def test_native_module_holds_the_reachable_library(name: str, way: str) -> None:
    source, digest, wasm, stdout = _compiled(name, way)
    assert held_library(wasm) == reachable(source)
    assert name in held_library(wasm)
    assert stdout == str(digest)


@pytest.mark.skipif(NODE is None, reason="Node.js not available")
@pytest.mark.parametrize(("name", "way"), CELLS,
                         ids=[f"{n}-{w}" for n, w in CELLS])
def test_browser_module_holds_the_reachable_library(
        name: str, way: str, tmp_path: Path) -> None:
    source, digest, wasm, _stdout = _compiled(name, way)
    assert held_library(wasm) == reachable(source)
    assert _node(wasm, tmp_path) == str(digest)


# ---------------------------------------------------------------------------
# The red-first pins
# ---------------------------------------------------------------------------

_ONE_ACCESSOR = f"""\
public fn name_of(@Json -> @Option<String>)
{_HEAD}{{
  json_get_string(@Json.0, "name")
}}
"""

_JSON_UNCALLED = f"""\
public fn zero(@Json -> @Int)
{_HEAD}{{
  0
}}
"""

_NO_LIBRARY = f"""\
public fn twice(@Int -> @Int)
{_HEAD}{{
  @Int.0 + @Int.0
}}
"""


def test_repro_one_accessor_holds_it_and_its_callees_and_nothing_else() -> None:
    """`json_get_string` calls `json_get` and `json_as_string`: the module
    holds those three, and none of the other fourteen Json functions."""
    compiled = pipeline.compile(_ONE_ACCESSOR, file="one.vera")
    assert compiled.ok
    assert held_library(compiled.wasm_bytes) == {
        "json_get_string", "json_get", "json_as_string"}


def test_repro_a_program_calling_no_library_function_holds_none() -> None:
    """Naming `Json` takes the json file into the program, and calling none
    of its functions puts none of them in the module."""
    for source in (_JSON_UNCALLED, _NO_LIBRARY):
        compiled = pipeline.compile(source, file="none.vera")
        assert compiled.ok
        assert held_library(compiled.wasm_bytes) == set()


def test_repro_the_typed_program_names_the_library_it_holds() -> None:
    """The set is the typed program's, and code generation reads it."""
    typed = pipeline.typed(_ONE_ACCESSOR, file="one.vera")
    assert typed.library == {"json_get_string", "json_get", "json_as_string"}
    assert {tld.decl.name for tld in typed.prelude
            if isinstance(tld.decl, ast.FnDecl)} == typed.library


# --- the library verifies once ---------------------------------------------

#: Each library function's obligations when its body is verified against
#: its own contract, by status and kind.  A move names its function.
LIBRARY_VERIFIED: dict[str, dict[tuple[str, str], int]] = {
    **{name: {("verified", "requires"): 1, ("verified", "ensures"): 1}
       for name in USES},
    "json_array_get": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                       ("tier3", "index_bounds"): 1},
    "json_array_length": {("verified", "requires"): 1, ("tier3", "ensures"): 1},
    "json_as_int": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                    ("tier3", "float_to_int_domain"): 1},
}


def _probe() -> str:
    """A program that reaches every library function, each from its own
    public function."""
    return "\n".join([_HELPERS, _OK_FOUR, *(
        f"public fn use_{name}(@Unit -> @Int)\n{_HEAD}{{\n  {expr}\n}}\n"
        for name, (expr, _digest) in sorted(USES.items()))])


@functools.cache
def _library_verification() -> tuple[
        dict[str, collections.Counter[tuple[str, str]]],
        pipeline.LibraryVerified]:
    """The library's records under the probe, counted by function."""
    verified = pipeline.verify_library(_probe(), file="probe.vera")
    totals: dict[str, collections.Counter[tuple[str, str]]] = {}
    for record in verified.result.obligations[verified.program_records:]:
        base = record.fn_name.split("$")[0]
        totals.setdefault(base, collections.Counter())[
            (str(record.status), str(record.kind))] += 1
    return totals, verified


def test_repro_the_library_verifies_with_pinned_totals() -> None:
    totals, _verified = _library_verification()
    assert set(totals) == set(LIBRARY_VERIFIED)
    for name, expected in sorted(LIBRARY_VERIFIED.items()):
        assert dict(totals[name]) == expected, name


def test_repro_every_library_runtime_obligation_is_guarded() -> None:
    """No library obligation is disclosed unguarded, every Tier 3 one has a
    check in the module that the reconciliation pairs with it, and every
    check in a library body answers a library obligation (E541 and W004
    over the library)."""
    from vera.reconcile import join

    _totals, verified = _library_verification()
    result, compiled, typed = verified.result, verified.compiled, verified.typed
    library = typed.library
    records = [r for r in result.obligations
               if r.fn_name.split("$")[0] in library]
    assert not [r for r in records if r.status == "tier3_unguarded"]
    joined = join(result, compiled, program=typed.program, file="probe.vera")
    assert joined.mismatches == []
    paired = {id(record) for record, _check in joined.pairs}
    runtime = [r for r in records if r.status in ("tier3", "timeout")]
    assert runtime and all(id(r) in paired for r in runtime)
    rows = {rid for r in records for rid in r.rows}
    checks = [c for c in compiled.emitted_checks if c.prelude]
    assert checks and all(c.row in rows for c in checks)


# --- a failure inside the library is told against the program's call --------

_INDEX_CALLER = f"""\
public fn second(@Json -> @Option<Json>)
{_HEAD}{{
  json_array_get(@Json.0, 1)
}}
"""


def test_repro_a_check_in_a_library_body_names_the_function_not_a_line() -> None:
    """The index check in `json_array_get` names the library function; no
    line of the library's source is in the module's messages."""
    compiled = pipeline.compile(_INDEX_CALLER, file="index.vera")
    assert compiled.ok
    assert ("Array index out of bounds (in library function json_array_get)"
            in compiled.wat)
    assert "out of bounds (line" not in compiled.wat


@pytest.fixture
def broken_library(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """The library with `json_array_length` promising a positive length and
    `json_array_get` indexing without its guard: a library contract that
    fails, and a library check that fails, at runtime."""
    from vera import prelude

    target = tmp_path / "library"
    shutil.copytree(LIBRARY, target)
    json_file = target / "json.vera"
    text = json_file.read_text(encoding="utf-8")
    text = text.replace(
        "private fn json_array_length(@Json -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result >= 0)",
        "private fn json_array_length(@Json -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result > 0)")
    text = text.replace(
        "JArray(@Array<Json>) -> if @Int.0 >= 0 && @Int.0 < "
        "array_length(@Array<Json>.0) then {",
        "JArray(@Array<Json>) -> if true then {")
    json_file.write_text(text, encoding="utf-8")

    def clear() -> None:
        for name in ("library_source", "_library_program",
                     "overridable_builtin_names", "prelude_forall_vars_read",
                     "prelude_data_decls", "prelude_adt_names"):
            getattr(prelude, name).cache_clear()

    clear()
    monkeypatch.setattr(prelude, "LIBRARY_DIR", target)
    yield tmp_path
    monkeypatch.undo()
    clear()


#: Each call is out of tail position: a call in tail position leaves no
#: frame of its caller on the stack, and the failure is placed at the
#: nearest function that still has one (spec section 11.8.5).
_LENGTH_CALLER = f"""\
private fn length_of(@Json -> @Int)
{_HEAD}{{
  json_array_length(@Json.0) + 1
}}

public fn main(@Unit -> @Int)
{_HEAD}{{
  length_of(JNull) + 1
}}
"""

_GET_CALLER = f"""\
private fn tenth(@Json -> @Int)
{_HEAD}{{
  match json_array_get(@Json.0, 10) {{
    Some(@Json) -> 1,
    None -> 0
  }}
}}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  tenth(JArray([JNull])) + 1
}}
"""


@pytest.mark.parametrize(("source", "caller", "said"), [
    (_LENGTH_CALLER, "private fn length_of(@Json -> @Int)",
     "ensures(@Int.result > 0)"),
    (_GET_CALLER, "private fn tenth(@Json -> @Int)",
     "Array index out of bounds (in library function json_array_get)"),
], ids=["contract", "check"])
def test_repro_a_failure_in_the_library_is_placed_at_the_program_s_caller(
        broken_library: Path, source: str, caller: str, said: str) -> None:
    """The E800 is at the program's function whose call reached the
    library, quoting the program's own line, and says which library
    function failed and how."""
    entry = broken_library / "main.vera"
    entry.write_text(source, encoding="utf-8")
    envelope = pipeline.cli("run", "--json", entry).json()
    [diag] = [d for d in envelope["diagnostics"] if d["error_code"] == "E800"]
    assert Path(diag["location"]["file"]).resolve() == entry.resolve()
    assert diag["source_line"] == caller
    assert diag["location"]["line"] == source.splitlines().index(caller) + 1
    assert said in diag["description"]
    assert "json_array_" in diag["description"]
    assert "(line" not in diag["description"]
