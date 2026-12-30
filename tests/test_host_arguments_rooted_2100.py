"""A value the host allocates in the module's heap stays alive until the
module is done with it (#2100).

The collector finds what is alive from the module's shadow stack alone, so a
pointer the host holds in a variable of its own roots nothing (spec §12.5.4,
The rooting rule).  `execute(raw_args=...)`, which `vera run --fn` and
`vera test` call, wrote each `String` argument into the heap and rooted none
of them.  Two things could free one:

- the allocation of a later argument, which may collect;
- the call itself.  A function that allocates nothing in its own frame does
  not root its parameters, since its caller's frame does (spec §12.5.4), so
  a collection inside a function it calls freed them.  One argument is
  enough.  A server's handler was called in the same way with a `Request`
  nothing rooted, by the native driver and by the WASI adapter.

Either way the function read text that was not its argument, and the run
exited 0.

The matrix crosses every order of `String` and scalar parameters for one to
four parameters, the scalars turned through `Int`, `Bool` and `Float64`, with
argument sizes on both sides of the first collection, the collector's setting
and the caller.  Every argument has its own letter and its own first and last
byte, and every cell compares every argument whole, through a function that
returns that argument, one that returns it after a collection, and one that
returns them all in order.  Nothing here is commutative.

A server also calls two functions of the library: one makes the `Request` of
the bytes it read and one reads the handler's `Response` (spec §9.5.6).  The
cells of the last matrix send a request whose parts all differ and compare the
whole answer, on both servers.
"""

from __future__ import annotations

import itertools
import json
import shutil
from collections.abc import Callable
from pathlib import Path

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import HAS_EXNREF, NEEDS_NODE_REASON, run_harness
from tests.test_wasi_target import _serve_request, _WasmtimeServe
from vera.codegen import CompileResult
from vera.codegen.api import HttpRequestData
from vera.codegen.wasi import emit_wasi_component
from vera.runtime import http as http_host
from vera.runtime.wasi_host import execute_wasi_p2

pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/api.py", "vera/codegen/wasi.py", "vera/runtime/heap.py"])

SETTINGS = ("plain", "eager")

_needs_wasmtime_cli = pytest.mark.skipif(
    shutil.which("wasmtime") is None,
    reason="wasmtime CLI not on PATH (dev-only live smoke)")

#: Allocates 40,000 bytes, more than the first page of heap has left, so it
#: collects with no setting, and then small blocks, which take the places of
#: whatever that collection freed.
CHURN = """\
private fn churn(@Unit -> @Nat)
  requires(true)
  ensures(@Nat.result > 0)
  effects(pure)
{
  string_length(string_repeat("z", 40000)) + string_length(string_repeat("q", 3)) + string_length(string_repeat("q", 9)) + string_length(string_repeat("q", 30))
}
"""

# =====================================================================
# The arguments of `vera run --fn` and `vera test`
# =====================================================================

TYPE = {"S": "String", "I": "Int", "B": "Bool", "F": "Float64"}
SHOWN = {"S": "{}", "I": "int_to_string({})", "B": "bool_to_string({})",
         "F": "float_to_string({})"}
#: A scalar argument's text at each position, and what its function shows.
SCALAR = {"I": ("-7", "41", "-502", "9"), "B": ("true", "false", "true", "false"),
          "F": ("1.5", "-2.25", "8.75", "0.5")}


def _shapes(turns: int) -> list[str]:
    """Every order of `String` (S) and scalar parameters, one to four of
    them with at least one `String`, each scalar position turned through
    *turns* of the three scalar types."""
    shapes: dict[str, None] = {}
    for arity in range(1, 5):
        for order in itertools.product("Ss", repeat=arity):
            if "S" not in order:
                continue
            for turn in range(turns):
                shapes["".join("S" if kind == "S" else "IBF"[(turn + i) % 3]
                               for i, kind in enumerate(order))] = None
    return list(shapes)


SHAPES = _shapes(3)

#: The bytes of the `String` arguments, taken in order.  On main, with no
#: setting, 32,000 bytes of arguments run right and 33,000 wrong.
SIZES = {
    "tiny": (1, 2, 1, 3),
    "short": (24, 24, 40, 24),
    "under": (7000, 9000, 6000, 8000),
    "over": (1000, 33000, 500, 2000),
    "long": (30000, 5000, 20000, 33000),
}


def _arguments(shape: str, size: str) -> list[str]:
    """One argument per parameter.  A `String` is a run of its position's
    letter between a first and a last byte of its own."""
    arguments = []
    sizes = iter(SIZES[size])
    for i, kind in enumerate(shape):
        if kind != "S":
            arguments.append(SCALAR[kind][i])
            continue
        length = next(sizes)
        text = "ABCD"[i] + "abcd"[i] * (length - 2) + "WXYZ"[i]
        arguments.append(text[:length])
    return arguments


def _slot(shape: str, i: int) -> str:
    """Parameter *i*'s slot reference: the parameters of its type after it."""
    return f"@{TYPE[shape[i]]}.{shape[i + 1:].count(shape[i])}"


def _program(shape: str) -> str:
    """The functions of a cell.  `keep_I` returns `String` parameter I and
    allocates nothing, `late_I` returns it after `churn`, still allocating
    nothing in its own frame, and `every` shows all the parameters in
    order."""
    params = ", ".join(f"@{TYPE[kind]}" for kind in shape)
    head = "public fn {}(" + params + " -> @String)\n  requires(true)\n" \
        "  ensures(true)\n  effects(pure)\n{{\n  {}\n}}\n"
    shown = '""'
    for i in reversed(range(len(shape))):
        shown = (f"string_concat({SHOWN[shape[i]].format(_slot(shape, i))}, "
                 f'string_concat("|", {shown}))')
    functions = [CHURN, head.format("every", shown)]
    for i, kind in enumerate(shape):
        if kind == "S":
            slot = _slot(shape, i)
            functions.append(head.format(f"keep_{i}", slot))
            functions.append(head.format(
                f"late_{i}",
                f"if churn(()) > 0 then {{ {slot} }} else {{ \"\" }}"))
    return "\n".join(functions)


@kept
def _module(shape: str, setting: str) -> CompileResult:
    """The cell's module, compiled with a collection at every allocation or
    with the collector's own rule."""
    return _compiled(_program(shape), setting)


def _compiled(source: str, setting: str) -> CompileResult:
    with pytest.MonkeyPatch.context() as patch:
        if setting == "eager":
            patch.setenv("VERA_EAGER_GC", "1")
        else:
            patch.delenv("VERA_EAGER_GC", raising=False)
        compiled = pipeline.compile(source, file="args.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled.result


def _expected(shape: str, arguments: list[str]) -> dict[str, str]:
    """What each function of the cell returns for *arguments*."""
    expected = {"every": "".join(argument + "|" for argument in arguments)}
    for i, kind in enumerate(shape):
        if kind == "S":
            expected[f"keep_{i}"] = expected[f"late_{i}"] = arguments[i]
    return expected


def _said(got: object, expected: str) -> str:
    """A wrong answer in a few words, where the two texts first differ."""
    if not isinstance(got, str):
        return repr(got)
    at = next((i for i, (a, b) in enumerate(zip(got, expected, strict=False))
               if a != b), min(len(got), len(expected)))
    return (f"{len(got)} characters for {len(expected)}, from {at}: "
            f"{got[at:at + 12]!r} for {expected[at:at + 12]!r}")


#: The functions a cell may call, by what frees an argument they read: a
#: later argument's allocation frees it for `every` and `keep_I`, and the
#: collection inside the call for `late_I`.
READS = ("every", "keep", "late")


def _wrong(shape: str, size: str, setting: str, *reads: str) -> dict[str, str]:
    """The cell's functions named by *reads* (all of them for none) that
    `execute` answers wrongly."""
    arguments = _arguments(shape, size)
    module = _module(shape, setting)
    wrong = {}
    for fn, expected in _expected(shape, arguments).items():
        if fn.partition("_")[0] not in (reads or READS):
            continue
        ran = pipeline.run(module, fn, raw_args=arguments)
        got = ran.trap or ran.value
        if got != expected:
            wrong[fn] = _said(got, expected)
    return wrong


@pytest.mark.parametrize("setting", SETTINGS)
@pytest.mark.parametrize("size", list(SIZES))
@pytest.mark.parametrize("shape", SHAPES)
@pytest.mark.parametrize("reads", READS)
def test_every_argument_arrives_whole(
    reads: str, shape: str, size: str, setting: str,
) -> None:
    """`execute(raw_args=...)`: each function of the cell answers for its
    own argument, and `every` for all of them in order."""
    assert _wrong(shape, size, setting, reads) == {}


@pytest.mark.parametrize("setting", SETTINGS)
@pytest.mark.parametrize("size", ["short", "over", "long"])
@pytest.mark.parametrize("shape", _shapes(1))
def test_every_argument_arrives_whole_from_the_command_line(
    shape: str, size: str, setting: str, tmp_path: Path,
) -> None:
    """`vera run --fn FN -- ARGS`, for the function that shows every
    argument and the one that returns the first `String` after a
    collection.  The command compiles the program at each call, so its cells
    take one turn of the scalars."""
    path = tmp_path / "args.vera"
    path.write_text(_program(shape), encoding="utf-8")
    arguments = _arguments(shape, size)
    expected = _expected(shape, arguments)
    env = {"VERA_EAGER_GC": "1" if setting == "eager" else None}
    wrong = {}
    for fn in ("every", f"late_{shape.index('S')}"):
        ran = pipeline.cli("run", str(path), "--fn", fn, "--", *arguments, env=env)
        if (ran.returncode, ran.stdout) != (0, expected[fn] + "\n"):
            wrong[fn] = (ran.returncode, _said(ran.stdout, expected[fn] + "\n"))
    assert wrong == {}


# ---------------------------------------------------------------------
# `vera test`, which passes the arguments it generates the same way
# ---------------------------------------------------------------------

def _tested(arity: int) -> str:
    """A function whose precondition gives each of its *arity* `String`
    parameters a beginning of its own, and which looks for each one again
    after a collection: the verifier proves its postcondition, so a trial
    (`vera test --distrust` runs them) fails only if an argument did not
    arrive."""
    begins = " && ".join(
        f'string_starts_with(@String.{arity - 1 - i}, "{"abcd"[i] * (3 + i)}")'
        for i in range(arity))
    return CHURN + f"""
private fn begins({", ".join(["@String"] * arity)} -> @Bool)
  requires(true)
  ensures(@Bool.result == ({begins}))
  effects(pure)
{{
  {begins}
}}

public fn whole({", ".join(["@String"] * arity)} -> @Bool)
  requires({begins})
  ensures(@Bool.result)
  effects(pure)
{{
  if churn(()) > 0 then {{ begins({", ".join(f"@String.{arity - 1 - i}" for i in range(arity))}) }} else {{ false }}
}}
"""


def _trials(arity: int, setting: str) -> tuple[int, list[str]]:
    """How many trials of `whole` ran, and what each failed one said."""
    with pytest.MonkeyPatch.context() as patch:
        if setting == "eager":
            patch.setenv("VERA_EAGER_GC", "1")
        else:
            patch.delenv("VERA_EAGER_GC", raising=False)
        tested = pipeline.contract_test(
            _tested(arity), file="args.vera", fn="whole", trials=10, distrust=True)
    assert tested.checked.ok, tested.diagnostics
    [function] = [f for f in tested.result.functions if f.fn_name == "whole"]
    return function.trials_run, [
        f"{trial.status}: {trial.args}" for trial in function.failures]


@pytest.mark.parametrize("setting", SETTINGS)
@pytest.mark.parametrize("arity", range(1, 5))
def test_a_generated_argument_arrives_whole(arity: int, setting: str) -> None:
    """`vera test`: no trial of a function that keeps its contract fails."""
    ran, failed = _trials(arity, setting)
    assert ran > 0
    assert failed == []


# ---------------------------------------------------------------------
# The reported instance, and the call with one argument
# ---------------------------------------------------------------------

KEEPS = """\
public fn keeps(@String, @String -> @String)
  requires(true)
  ensures(@String.result == @String.1)
  effects(pure)
{
  @String.1
}
"""


def test_repro_the_first_of_two_arguments() -> None:
    """The issue's program at the issue's sizes: with no setting `keeps`
    returned text it was not given."""
    module = _compiled(KEEPS, "plain")
    for first, second in ((1000, 32000), (16000, 17000), (30000, 3000), (100, 65000)):
        ran = pipeline.run(module, "keeps", raw_args=["a" * first, "b" * second])
        assert ran.value == "a" * first, (first, second, _said(ran.value, "a" * first))


def test_repro_the_first_of_two_short_arguments_under_eager_collection() -> None:
    """Two arguments of one byte: `keeps` returned the second."""
    ran = pipeline.run(_compiled(KEEPS, "eager"), "keeps", raw_args=["A", "B"])
    assert ran.value == "A"


@pytest.mark.parametrize("setting", SETTINGS)
def test_repro_one_argument_is_rooted_until_the_call_returns(setting: str) -> None:
    """One argument, so no later argument's allocation frees it: a function
    that allocates nothing itself roots no parameter, and the collection in
    the function it calls freed the argument of the call."""
    assert _wrong("S", "short", setting) == {}


def test_repro_a_middle_argument() -> None:
    """The second of three, with the first and the third read as well."""
    assert _wrong("SSS", "short", "eager") == {}


def test_the_module_takes_back_what_the_call_rooted() -> None:
    """The roots are the call's alone: an argument the function has done
    with is still held while it runs and the program's own collections
    still reclaim what it allocates, so 400 rounds of 40,000 bytes stay
    within a few pages."""
    source = CHURN + """
private fn rounds(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then { 0 } else {
    let @Nat = churn(());
    rounds(@Nat.1 - 1)
  }
}

public fn held(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if rounds(400) == 0 then { @String.0 } else { "" }
}
"""
    ran = pipeline.run(_compiled(source, "plain"), "held", raw_args=["A" * 5000])
    assert ran.value == "A" * 5000
    assert ran.execution.peak_heap_bytes < 1_000_000


def test_a_string_with_no_utf8_bytes_is_refused_before_the_call() -> None:
    """A lone surrogate has no UTF-8 bytes: the argument is refused, as a
    wrong `Int` is, and nothing runs."""
    from vera.codegen import execute
    from vera.codegen.api import ArgumentRefusal

    with pytest.raises(ArgumentRefusal, match="lone surrogate"):
        execute(_compiled(KEEPS, "plain"), fn_name="keeps", raw_args=["a", "\ud800"])


# =====================================================================
# The `Request` a server gives its handler
# =====================================================================

#: Allocates 1,000 blocks and keeps them while it does.  A swept block's
#: bytes stay as they were until another takes its place, so a handler that
#: lost its `Request` may still read it whole: these take every free place.
FILL = """
private fn fill(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_join(array_map(array_range(0, 1000), fn(@Int -> @String) effects(pure) { string_repeat("q", 100) }), ""))
}
"""

#: A handler that allocates nothing in its own frame: every value it holds
#: is a scalar.  It never returns a `Response`, which is what a frame that
#: roots nothing takes; what it read of its request is on stderr.
HANDLER = FILL + """
private fn tell(@Request -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> {
      IO.stderr("<");
      IO.stderr(@String.2);
      IO.stderr("|");
      IO.stderr(@String.1);
      IO.stderr("|");
      IO.stderr(@String.0);
      IO.stderr(">")
    }
  }
}

public fn handle(@Request -> @Response)
  requires(true)
  ensures(true)
  effects(<HttpServer, IO, Exn<Nat>>)
{
  let @Nat = fill(());
  tell(@Request.0);
  throw(@Nat.0)
}
"""

#: The bytes of each part of a request.  The long ones are past the first
#: collection together, and the body alone fills the WASI adapter's buffer
#: several times over.
REQUESTS = {"short": 8, "long": 6000}


def _request(size: str) -> dict[str, str]:
    """A request's parts, each of its own letter and its own first and last
    byte."""
    length = REQUESTS[size]
    parts = {name: first + first.lower() * (length - 2) + last
             for name, first, last in (("path", "P", "0"), ("one", "O", "1"),
                                       ("two", "T", "2"), ("body", "B", "3"))}
    if size == "long":
        parts["body"] *= 7
    parts["path"] = "/" + parts["path"]
    return parts


def _http_request(parts: dict[str, str]) -> HttpRequestData:
    return HttpRequestData(
        method=b"POST", path=parts["path"].encode(),
        fields=[(b"X-One", parts["one"].encode()), (b"X-Two", parts["two"].encode())],
        body=parts["body"].encode())


@pytest.mark.parametrize("size", list(REQUESTS))
@pytest.mark.parametrize("setting", SETTINGS)
def test_repro_a_request_is_rooted_until_the_handler_returns(
    setting: str, size: str,
) -> None:
    """`vera serve`'s driver."""
    parts = _request(size)
    ran = pipeline.run(
        _compiled(HANDLER, setting), "handle", http_request=_http_request(parts))
    assert ran.trap is not None and ran.trap.kind == "uncaught_exception"
    expected = f"<POST|{parts['path']}|{parts['body']}>"
    assert ran.stderr == expected, _said(ran.stderr, expected)


@_needs_wasmtime_cli
@pytest.mark.parametrize("setting", SETTINGS)
def test_repro_a_served_components_request_is_rooted_until_the_handler_returns(
    setting: str, tmp_path: Path,
) -> None:
    """The WASI server component's adapter, under `wasmtime serve`."""
    parts = _request("short")
    component = emit_wasi_component(_compiled(HANDLER, setting), world="server")
    with _WasmtimeServe(component, tmp_path, flags=("-W", "exceptions=y")) as server:
        status, _, _ = _serve_request(
            server.port, "POST", parts["path"],
            [("X-One", parts["one"]), ("X-Two", parts["two"])], parts["body"])
        log = server.settled_log()
    assert status == 500
    # `wasmtime serve` puts a prefix before what a component writes.
    assert "Adapter!trap_kind_uncaught_exception" in log
    assert [piece for piece in ("POST", parts["path"], parts["body"])
            if piece not in log] == []


def test_repro_the_adapter_holds_the_request_across_the_handler() -> None:
    """The same rule in the component's text, for a machine without the
    `wasmtime` command: the adapter pushes the `Request` and restores
    `$gc_sp` only once the handler has returned."""
    component = emit_wasi_component(_compiled(HANDLER, "plain"), world="server")
    lines = [line for line in (
        line.partition(";;")[0].strip() for line in component.splitlines()) if line]
    call = lines.index("call $vera_handle")
    request = ["local.get $res", "i32.load offset=4"]
    assert lines[call - 5:call] == [*request, "call $shadow_push", *request]
    assert lines[call + 1:call + 4] == [
        "local.set $resp", "local.get $sp0", "global.set $gc_sp"]


#: A handler that answers with every part of its request, in a `Response`
#: with two headers and a body.
ECHO = """
public fn handle(@Request -> @Response)
  requires(true)
  ensures(true)
  effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_insert(map_insert(map_new(), "x-method", @String.2), "x-one", option_unwrap_or(map_get(@Map<String, String>.0, "x-one"), "none")), string_join([@String.1, option_unwrap_or(map_get(@Map<String, String>.0, "x-two"), "none"), @String.0], "|"))
  }
}
"""


@pytest.mark.parametrize("size", list(REQUESTS))
@pytest.mark.parametrize("setting", SETTINGS)
@pytest.mark.parametrize("server", [
    "native", pytest.param("wasi", marks=_needs_wasmtime_cli)])
def test_every_part_of_a_request_and_its_response_arrives_whole(
    server: str, setting: str, size: str, tmp_path: Path,
) -> None:
    """The bytes a server hands the library's `vera_request`, each written
    while the ones before it are held, and the `Response` it hands
    `vera_response`, whose body it reads once that has allocated and
    returned."""
    parts = _request(size)
    body = "|".join((parts["path"], parts["two"], parts["body"]))
    module = _compiled(ECHO, setting)
    if server == "native":
        ran = pipeline.run(module, "handle", http_request=_http_request(parts))
        assert ran.trap is None, ran.trap
        response = ran.execution.http_response
        assert response is not None
        status, headers, answer = (
            response["status"], response["headers"], str(response["body"]))
    else:
        with _WasmtimeServe(
                emit_wasi_component(module, world="server"), tmp_path) as served:
            status, headers, answer = _serve_request(
                served.port, "POST", parts["path"],
                [("X-One", parts["one"]), ("X-Two", parts["two"])], parts["body"])
    assert status == 200
    assert answer == body, _said(answer, body)
    assert {name: value for name, value in headers.items()
            if name.startswith("x-")} == {"x-method": "POST", "x-one": parts["one"]}


# =====================================================================
# Every host operation that builds a value of several blocks
# =====================================================================

def _operation(effects: str, body: str) -> str:
    return CHURN + f"""
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<{effects}>)
{{
{body}
}}
"""


#: What each operation's program is, and what it prints.  Each reads the
#: value it was given after a collection.  A failure's sentence is the host's
#: own, so its operation says what it says with no setting.
OPERATIONS: dict[str, tuple[str, str | None]] = {
    "args": (_operation("IO", """\
  let @Array<String> = IO.args(());
  let @Nat = churn(());
  IO.print(string_join(@Array<String>.0, "|"))"""), "first|second one|third"),
    "get_env": (_operation("IO", """\
  let @Option<String> = IO.get_env("VERA_TEST_2100");
  let @Nat = churn(());
  match @Option<String>.0 {
    Some(@String) -> IO.print(@String.0),
    None -> IO.print("none")
  }"""), "from the environment"),
    "read_file": (_operation("IO", """\
  let @Result<String, String> = IO.read_file("in.txt");
  let @Nat = churn(());
  match @Result<String, String>.0 {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.print(string_concat("err ", @String.0))
  }"""), "the file's text"),
    "read_file-err": (_operation("IO", """\
  let @Result<String, String> = IO.read_file("no-such-file-2100");
  let @Nat = churn(());
  match @Result<String, String>.0 {
    Ok(@String) -> IO.print("ok"),
    Err(@String) -> IO.print(string_concat("err ", @String.0))
  }"""), None),
    "regex_find": (_operation("IO", """\
  let @Result<Option<String>, String> = regex_find("one two three", "t[a-z]+");
  let @Nat = churn(());
  match @Result<Option<String>, String>.0 {
    Ok(@Option<String>) -> match @Option<String>.0 {
      Some(@String) -> IO.print(@String.0),
      None -> IO.print("none")
    },
    Err(@String) -> IO.print(@String.0)
  }"""), "two"),
    "regex_find_all": (_operation("IO", """\
  let @Result<Array<String>, String> = regex_find_all("one two three", "[a-z]+");
  let @Nat = churn(());
  match @Result<Array<String>, String>.0 {
    Ok(@Array<String>) -> IO.print(string_join(@Array<String>.0, "|")),
    Err(@String) -> IO.print(@String.0)
  }"""), "one|two|three"),
    "regex_replace": (_operation("IO", """\
  let @Result<String, String> = regex_replace("one two", "two", "three");
  let @Nat = churn(());
  match @Result<String, String>.0 {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.print(@String.0)
  }"""), "one three"),
    "http_get": (_operation("IO, Http", """\
  let @Result<String, String> = Http.get("http://localhost/x");
  let @Nat = churn(());
  match @Result<String, String>.0 {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.print(@String.0)
  }"""), "a page of http://localhost/x"),
    "db_query": (_operation("IO, DB", """\
  let @Result<Array<Array<Option<String>>>, String> = DB.query("SELECT 'left', NULL, 'right'", []);
  let @Nat = churn(());
  match @Result<Array<Array<Option<String>>>, String>.0 {
    Ok(@Array<Array<Option<String>>>) -> IO.print(string_join(array_map(@Array<Array<Option<String>>>.0[0], fn(@Option<String> -> @String) effects(pure) { option_unwrap_or(@Option<String>.0, "null") }), "|")),
    Err(@String) -> IO.print(@String.0)
  }"""), "left|null|right"),
}

#: The hosts that define each operation: the browser has no files, network
#: or database, and a component has no regular expressions, network or
#: database.
HOSTS_OF = {
    "args": ("native", "browser", "wasi"),
    "get_env": ("native", "browser", "wasi"),
    "read_file": ("native", "wasi"),
    "read_file-err": ("native", "browser", "wasi"),
    "regex_find": ("native", "browser"),
    "regex_find_all": ("native", "browser"),
    "regex_replace": ("native", "browser"),
    "http_get": ("native",),
    "db_query": ("native",),
}

ARGS = ["first", "second one", "third"]


def _native(module: CompileResult, _tmp_path: Path) -> str:
    ran = pipeline.run(module, "main", cli_args=ARGS)
    assert ran.trap is None, ran.trap
    return ran.stdout


def _browser(module: CompileResult, tmp_path: Path) -> str:
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
    path = tmp_path / "module.wasm"
    path.write_bytes(module.wasm_bytes)
    ran = run_harness(path, "--args", ",".join(ARGS),
                      "--env", "VERA_TEST_2100=from the environment")
    said = json.loads(ran.stdout)
    assert said["error"] is None, said
    return str(said["stdout"])


def _wasi(module: CompileResult, _tmp_path: Path) -> str:
    return execute_wasi_p2(module, cli_args=ARGS).stdout


HOSTS: dict[str, Callable[[CompileResult, Path], str]] = {
    "native": _native, "browser": _browser, "wasi": _wasi}


@pytest.mark.parametrize(("operation", "host"), [
    (operation, host) for operation, hosts in HOSTS_OF.items() for host in hosts])
def test_a_host_operations_value_survives_a_collection_at_every_allocation(
    operation: str, host: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each operation whose value the host builds from two or more
    allocations: every allocation collects, so a block the host holds
    without a root is swept while it builds the rest."""
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("VERA_TEST_2100", "from the environment")
    monkeypatch.setattr(http_host, "fetch_get", lambda url: (True, f"a page of {url}"))
    Path("in.txt").write_text("the file's text", encoding="utf-8")
    source, expected = OPERATIONS[operation]
    if expected is None:
        expected = HOSTS[host](_compiled(source, "plain"), tmp_path)
        assert expected.startswith("err ") and len(expected) > len("err ")
    assert HOSTS[host](_compiled(source, "eager"), tmp_path) == expected
