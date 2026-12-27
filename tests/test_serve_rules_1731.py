"""Each rule for a `Request` and a `Response` is written once (#1731).

The rules spec §9.5.6 states for what a handler is given, and for what of its
answer can be written, are Vera source in `vera/library/serve.vera`, compiled
into the module.  `vera serve` and the wasi:http adapter call it.

The proof is a mutation: a rule changed in the library source changes the
answer of both servers.  A server with a copy of its own would not move.
"""

from __future__ import annotations

import ast
import http.client
import json
import re
import shutil
import socket
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import NamedTuple

import pytest

from tests import pipeline
from tests.codegen_helpers import (  # noqa: F401
    _compile_ok,
    skip_map_inserts,
    wat_fn_names,
)
from tests.test_serve import (
    BODY_ECHO,
    HEADER_ECHO,
    HEADER_FROM_THE_CLIENT,
    RESPONSE_FROM_THE_CLIENT,
    _raw,
    _Server,
)
from vera import prelude
from vera.codegen import execute
from vera.codegen.api import HttpRequestData, WasmTrapError
from vera.codegen.wasi import emit_wasi_component

ROOT = Path(__file__).resolve().parents[1]


def _get(*lines: str, method: str = "GET") -> bytes:
    head = [f"{method} / HTTP/1.1", "Host: x", "Connection: close", *lines]
    return "\r\n".join([*head, "", ""]).encode()


def _write(status: int, body: str, length: str = "", method: str = "GET") -> bytes:
    return _get(f"X-Status: {status}", f"X-Body: {body}", f"X-Length: {length}",
                method=method)


class Rule(NamedTuple):
    """A change to the library's source (every *old* becomes *new*), a
    request to *handler*, and the status and body before and after it.  A
    body of None is not compared: a refusal's own is each server's."""

    old: str
    new: str
    handler: str
    request: bytes
    before: tuple[int, str | None]
    after: tuple[int, str | None]


RULES: dict[str, Rule] = {
    "the separator of a repeated header": Rule(
        '", "', '" + "', HEADER_ECHO, _get("X-A: 1", "X-A: 2"),
        (200, "x-a=1, 2"), (200, "x-a=1 + 2")),
    "the separator of a repeated Cookie": Rule(
        '"; "', '" + "', HEADER_ECHO, _get("Cookie: a", "Cookie: b"),
        (200, "cookie=a; b"), (200, "cookie=a + b")),
    # A component's host gives names in lower case, so a rule left out would
    # not show there; one that changes the case does.
    "a header name's case": Rule(
        "vera_ascii_lower(@String.0);\n          match vq_text",
        "vera_ascii_upper(@String.0);\n          match vq_text",
        HEADER_ECHO.replace('"x-"', '"X-"'), _get("x-a: 1"),
        (200, ""), (200, "X-A=1")),
    "a header value is UTF-8": Rule(
        'Err(string_concat(@String.1, " is not UTF-8, which a String cannot hold"))',
        'Ok("changed")', HEADER_ECHO, _get("X-A: ").replace(b"X-A: ", b"X-A: \xe9"),
        (400, None), (200, "x-a=changed")),
    "a request header name is a token": Rule(
        "@Int.0 == 126", "false", HEADER_ECHO, _get("X-A~: 1"),
        (200, "x-a~=1"), (400, None)),
    "a request header value has no control character": Rule(
        "byte_to_int(@Byte.0) < 32", "byte_to_int(@Byte.0) < 33", HEADER_ECHO,
        _get("X-A: a b"), (200, "x-a=a b"), (400, None)),
    "a method is a token": Rule(
        "!vera_token(@String.1)", "vera_token(@String.1)", HEADER_ECHO,
        _get("X-A: 1"), (200, "x-a=1"), (400, None)),
    "a request target has no control character": Rule(
        'string_contains(@String.0, "\\t")', 'string_contains(@String.0, "/")',
        HEADER_ECHO, _get("X-A: 1"), (200, "x-a=1"), (400, None)),
    "a body is UTF-8": Rule(
        'Err(string_concat(@String.1, " is not UTF-8, which a String cannot hold"))',
        'Ok("changed")', BODY_ECHO, _get("Content-Length: 1", method="POST") + b"\xe9",
        (400, None), (200, "/ changed")),
    "the least status": Rule(
        "200", "201", RESPONSE_FROM_THE_CLIENT, _write(200, "a"), (200, "a"), (500, None)),
    "the greatest status": Rule(
        "599", "598", RESPONSE_FROM_THE_CLIENT, _write(599, "a"), (599, "a"), (500, None)),
    **{
        f"a {status} has no content": Rule(
            str(status), "206", RESPONSE_FROM_THE_CLIENT, _write(206, "a"),
            (206, "a"), (500, None))
        for status in (204, 205, 304)
    },
    "a response header name is a token": Rule(
        "@Int.0 == 126", "false", HEADER_FROM_THE_CLIENT, _get("X-Name: a~b", "X-Value: 1"),
        (200, "body"), (500, None)),
    "a response header value has no control character": Rule(
        "byte_to_int(@Byte.0) < 32", "byte_to_int(@Byte.0) < 33", HEADER_FROM_THE_CLIENT,
        _get("X-Name: x-a", "X-Value: a%20b"), (200, "body"), (500, None)),
    "Transfer-Encoding is the server's": Rule(
        '"transfer-encoding"', '"x-a"', HEADER_FROM_THE_CLIENT,
        _get("X-Name: X-A", "X-Value: 1"), (200, "body"), (500, None)),
    "a Content-Length is the body's length": Rule(
        '@String.0 == "\\(@Nat.0)"', "false", RESPONSE_FROM_THE_CLIENT,
        _write(200, "hello", "5"), (200, "hello"), (500, None)),
    "a HEAD response may have a GET's Content-Length": Rule(
        "byte_to_int(@Byte.0) <= 57", "byte_to_int(@Byte.0) <= 56", RESPONSE_FROM_THE_CLIENT,
        _write(200, "", "9", "HEAD"), (200, ""), (500, None)),
    "a 204 has no Content-Length": Rule(
        "if @Int.0 == 204 then", "if @Int.0 == 200 then", RESPONSE_FROM_THE_CLIENT,
        _write(200, "hello", "5"), (200, "hello"), (500, None)),
}


def _seen(port: int, rule: Rule) -> tuple[int, str | None]:
    status, body = _raw(port, rule.request)
    head = rule.request.startswith(b"HEAD")
    return status, None if status in (400, 500) else "" if head else body


@pytest.fixture
def change(monkeypatch: pytest.MonkeyPatch) -> Iterator[Callable[[Rule], None]]:
    """Compile what follows with a rule changed in the library's source.  A
    library file is read once in a process, so what was read is forgotten
    after the change, and again once the change is undone, or a later test
    would compile with the changed library."""
    source = prelude.library_source

    def apply(rule: Rule) -> None:
        def changed(name: str) -> str:
            text = source(name)
            if name != "serve":
                return text
            assert rule.old in text, "the library no longer states the rule so"
            return text.replace(rule.old, rule.new)

        monkeypatch.setattr(prelude, "library_source", changed)
        prelude.clear_parsed_library()

    yield apply
    monkeypatch.undo()
    prelude.clear_parsed_library()


@pytest.mark.parametrize("name", RULES)
def test_vera_serve_has_no_rule_of_its_own(
    name: str, change: Callable[[Rule], None],
) -> None:
    rule = RULES[name]
    with _Server(rule.handler) as srv:
        assert _seen(srv.port, rule) == rule.before
    change(rule)
    with _Server(rule.handler) as srv:
        assert _seen(srv.port, rule) == rule.after


@pytest.mark.skipif(
    shutil.which("wasmtime") is None, reason="stock wasmtime CLI not installed")
@pytest.mark.parametrize("name", RULES)
def test_the_adapter_has_no_rule_of_its_own(
    name: str, change: Callable[[Rule], None], tmp_path: Path,
) -> None:
    from tests.test_wasi_target import _WasmtimeServe

    rule = RULES[name]
    for wat, want, changed in (("a.wat", rule.before, False), ("b.wat", rule.after, True)):
        if changed:
            change(rule)
        component = emit_wasi_component(_compile_ok(rule.handler), world="server")
        with _WasmtimeServe(component, tmp_path, wat) as srv:
            assert _seen(srv.port, rule) == want


def _code(path: str) -> str:
    """The module's code, its docstrings and comments left out."""
    tree = ast.parse((ROOT / path).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        body = getattr(node, "body", None)
        if isinstance(body, list) and body and isinstance(body[0], ast.Expr) and (
                isinstance(body[0].value, ast.Constant)):
            body[0] = ast.Pass()
    return ast.unparse(tree)


def test_repro_the_native_driver_states_no_rule() -> None:
    code = _code("vera/runtime/server.py")
    # `validate_handler` joins the parts of its diagnostic so.
    code = code.replace("'; '.join(result.handler.faults)", "")
    # A separator, the header it depends on, a UTF-8 test, and the statuses
    # with a rule of their own.  (204 and 304 stay, for the Content-Length
    # the server itself adds: framing.)
    # A header's name and value are the module's to refuse: no set of a
    # token's characters, and no test for a control character.
    for rule in (r"'; '", r"', '\\.join", r"(?i)cookie", r"UnicodeDecodeError",
                 r"decode\('utf-?8", r"\b205\b", r"\b599\b", r"transfer-encoding' ?:",
                 r"!#", r"0-9A-Za-z", r"a-z", r"x1f", r"x20", r"x7f", r"(?i)token",
                 r"(?i)control", r"isalnum|isprintable|isascii"):
        assert re.search(rule, code) is None, rule


def test_repro_the_adapter_states_no_rule() -> None:
    wat = emit_wasi_component(_compile_ok(HEADER_ECHO), world="server")
    adapter = wat[wat.index("(core module $Adapter"):]
    adapter = adapter[:adapter.index("(core instance $adapter")]
    # A byte is loaded from the adapter's own slab alone, at a constant
    # address: a rule about a name, a value or a body reads one in a loop.
    lines = [line.strip() for line in adapter.split("\n")]
    for before, line in zip(lines, lines[1:], strict=False):
        if "load8" in line or "load16" in line:
            assert before.startswith("i32.const"), (before, line)
    # The status is read to be written, never compared.
    for status in (200, 204, 205, 304, 399, 599):
        assert f"i64.const {status}" not in adapter, status
    assert adapter.count("call $vera_request") == 1
    assert adapter.count("call $vera_response") == 1
    assert "map_" not in adapter


# ---------------------------------------------------------------------
# The two are roots a host calls: every command that reads the module
# accounts for them.
# ---------------------------------------------------------------------

_HOST_CALLED = {"vera_request", "vera_response"}

_NOT_HANDLERS = {
    "no handler": "public fn f(@Request -> @Response)",
    "a private handler": "private fn handle(@Request -> @Response)",
    "another signature": "public fn handle(@Request, @Int -> @Response)",
    "another parameter": "public fn handle(@Int -> @Response)",
}

#: A handler with a type parameter nothing uses.  Spec 9.5.6 asks for one
#: parameter and a return, and says nothing of type parameters.
_GENERIC = """public forall<T> fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_new(), @String.1)
  }
}
"""


def _held(signature: str, before: str = "") -> set[str]:
    source = f"""{before}
{signature}
  requires(true) ensures(true) effects(<HttpServer>)
{{
  Response(200, map_new(), "")
}}
"""
    typed = pipeline.typed(source, file="h.vera")
    return _HOST_CALLED & typed.library


@pytest.mark.parametrize("name", _NOT_HANDLERS)
def test_only_a_handler_holds_them(name: str) -> None:
    assert _held(_NOT_HANDLERS[name]) == set()


@pytest.mark.parametrize(("signature", "before"), [
    ("public fn handle(@Request -> @Response)", ""),
    ("public fn handle(@Req -> @Resp)", "type Req = Request;\ntype Resp = Response;"),
    ("public fn handle(@Same<Request> -> @Response)", "type Same<T> = T;"),
    ("public forall<T> fn handle(@Request -> @Response)", ""),
])
def test_a_handler_holds_them(signature: str, before: str) -> None:
    """The handler `validate_handler` takes, an alias read through."""
    assert _held(signature, before) == _HOST_CALLED


def test_repro_vera_serve_serves_a_generic_handler() -> None:
    with _Server(_GENERIC) as srv:
        assert _raw(srv.port, _get()) == (200, "/")


@pytest.mark.skipif(
    shutil.which("wasmtime") is None, reason="stock wasmtime CLI not installed")
def test_repro_a_component_serves_a_generic_handler(tmp_path: Path) -> None:
    from tests.test_wasi_target import _WasmtimeServe

    component = emit_wasi_component(_compile_ok(_GENERIC), world="server")
    with _WasmtimeServe(component, tmp_path) as srv:
        assert _raw(srv.port, _get()) == (200, "/")


def test_repro_one_rule_decides_which_function_is_the_handler(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The library functions the module holds, `vera serve` and the
    component all follow `vera.typed.Handler`: a fault put there moves the
    three, so none has a rule of its own."""
    from vera.runtime.server import make_server
    from vera.typed import Handler

    monkeypatch.setattr(Handler, "faults", ("it is refused by this test",))
    result = _compile_ok(HEADER_ECHO)
    assert _HOST_CALLED.isdisjoint(wat_fn_names(result.wat))
    with pytest.raises(ValueError, match="refused by this test"):
        make_server(result, host="127.0.0.1", port=0)
    with pytest.raises(ValueError, match="refused by this test"):
        emit_wasi_component(result, world="server")


def _alias_chain(base: str, returns: str, body: str) -> str:
    """A `handle` whose parameter is *base* behind 2,000 aliases, which is
    more than Python's stack holds one frame each of."""
    aliases = "".join(f"type A{n} = A{n - 1};\n" for n in range(1, 2001))
    return f"""type A0 = {base};
{aliases}public fn handle(@A2000 -> @{returns})
  requires(true) ensures(true) effects(pure)
{{ {body} }}
"""


@pytest.mark.parametrize(("base", "returns", "body", "held"), [
    ("Int", "Int", "1", set()),
    ("Request", "Response", 'Response(200, map_new(), "")', _HOST_CALLED),
    ("{ @Request | true }", "Response", 'Response(200, map_new(), "")', _HOST_CALLED),
])
def test_repro_the_check_reads_a_handler_behind_a_long_alias_chain(
    base: str, returns: str, body: str, held: set[str],
) -> None:
    typed = pipeline.typed(_alias_chain(base, returns, body), file="h.vera")
    assert _HOST_CALLED & typed.library == held


def test_the_module_exports_them_and_the_program_does_not() -> None:
    result = _compile_ok(HEADER_ECHO)
    exported = set(re.findall(r'\(export "([^"]+)"', result.wat))
    assert _HOST_CALLED <= exported
    assert result.exports == ["handle"]
    assert not {name for name in exported if name.startswith("map_")}


@pytest.mark.parametrize("source", [
    HEADER_ECHO, HEADER_FROM_THE_CLIENT, RESPONSE_FROM_THE_CLIENT,
], ids=["headers", "a header", "a response"])
def test_verify_reconciles_a_handler(
    source: str, tmp_path: Path, capsys: pytest.CaptureFixture[str],
) -> None:
    """No E541 and no W004: the checks in the two are the library's."""
    from vera.cli import cmd_verify

    path = tmp_path / "h.vera"
    path.write_text(source, encoding="utf-8")
    assert cmd_verify(str(path), as_json=True) == 0
    envelope = json.loads(capsys.readouterr().out)
    codes = {d["error_code"] for d in envelope["diagnostics"] + envelope["warnings"]}
    assert not codes & {"E541", "W004", "W005"}, codes
    assert envelope["reconciliation"]["mismatches"] == []
    assert envelope["reconciliation"]["out_of_scope"] > 0
    assert not any("vera_re" in o["description"] for o in envelope["obligations"])


def test_vera_test_tests_the_program_alone(
    tmp_path: Path, capsys: pytest.CaptureFixture[str],
) -> None:
    from vera.cli import cmd_test

    path = tmp_path / "h.vera"
    path.write_text(HEADER_ECHO + """
public fn twice(@Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 < 1000) ensures(@Int.result == @Int.0 + @Int.0) effects(pure)
{ @Int.0 * 2 }
""", encoding="utf-8")
    assert cmd_test(str(path), as_json=True, trials=5) == 0
    envelope = json.loads(capsys.readouterr().out)
    assert envelope["ok"] is True
    assert "twice" in json.dumps(envelope)
    assert "vera_re" not in json.dumps(envelope)


def test_the_registry_does_not_list_them() -> None:
    from vera.builtins import BUILTINS

    assert not _HOST_CALLED & BUILTINS.keys()
    assert _HOST_CALLED <= prelude.library_function_names()


# ---------------------------------------------------------------------
# What the module reads as ASCII, and as a pair
# ---------------------------------------------------------------------

def test_repro_a_handler_holds_no_unicode_table() -> None:
    """HTTP's names and numbers are ASCII, so no rule reads one through a
    built-in that knows every character: those bring 37 KB of tables."""
    typed = pipeline.typed(HEADER_ECHO, file="h.vera")
    declared = set(re.findall(
        r"^(?:private|public) fn (\w+)", prelude.library_source("unicode"), re.M))
    assert {"vera_nd", "vera_lower_rows", "string_lower"} <= declared
    assert typed.library & declared == set()


_BYTES = {
    **{f"name {byte:#04x}": (b"X%cX: v" % byte, byte) for byte in range(256)},
    **{f"value {byte:#04x}": (b"X-A: v%cv" % byte, byte) for byte in range(256)},
}


def _bytes_taken(port: int) -> dict[str, bool]:
    taken = {}
    for name, (line, _) in _BYTES.items():
        status, _ = _raw(port, b"GET / HTTP/1.1\r\nHost: x\r\n" + line
                         + b"\r\nConnection: close\r\n\r\n")
        assert status in (200, 400), name
        taken[name] = status == 200
    return taken


#: RFC 9110 section 5.6.2's token, with the `:` that ends the name early and
#: leaves a value; and section 5.5's field content that is UTF-8 by itself.
_TAKEN = {
    name: (byte in b"!#$%&'*+-.^_`|~0123456789abcdefghijklmnopqrstuvwxyz"
                   b"ABCDEFGHIJKLMNOPQRSTUVWXYZ:")
    if name.startswith("name") else byte == 9 or 32 <= byte < 127
    for name, (_, byte) in _BYTES.items()
}


def test_vera_serve_takes_the_bytes_of_a_name_and_a_value() -> None:
    with _Server(HEADER_ECHO) as srv:
        assert _bytes_taken(srv.port) == _TAKEN


@pytest.mark.skipif(
    shutil.which("wasmtime") is None, reason="stock wasmtime CLI not installed")
def test_a_component_takes_the_bytes_of_a_name_and_a_value(tmp_path: Path) -> None:
    from tests.test_wasi_target import _WasmtimeServe

    component = emit_wasi_component(_compile_ok(HEADER_ECHO), world="server")
    with _WasmtimeServe(component, tmp_path) as srv:
        assert _bytes_taken(srv.port) == _TAKEN


def test_repro_a_name_without_its_value_is_a_trap() -> None:
    """A driver passes names and values in pairs.  One that does not has
    dropped a header, which `vera_request`'s `requires` makes a trap."""
    request = HttpRequestData(
        method=b"GET", path=b"/", fields=[(b"x-a", b"1"), (b"x-b",)],  # type: ignore[list-item]
        body=b"")
    with pytest.raises(WasmTrapError) as caught:
        execute(_compile_ok(HEADER_ECHO), fn_name="handle", http_request=request)
    assert caught.value.kind == "contract_violation"
    assert "vera_request" in str(caught.value)


# ---------------------------------------------------------------------
# Two header names that differ in case
# ---------------------------------------------------------------------

def _two(first: tuple[str, str], second: tuple[str, str], body: str) -> str:
    return f"""public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{{
  Response(200, map_insert(map_insert(map_new(), "{first[0]}", "{first[1]}"), "{second[0]}", "{second[1]}"), "{body}")
}}
"""


#: The method, the two headers and the body, and the status answered.
_TWO = {
    "two lengths that agree": (
        "GET", ("Content-Length", "5"), ("content-length", "5"), "hello", 500),
    "two lengths that differ": (
        "HEAD", ("Content-Length", "5"), ("content-length", "9"), "", 500),
    "two of another header": ("GET", ("X-A", "1"), ("x-a", "2"), "hello", 200),
}


def _two_status(port: int, method: str) -> int:
    return _raw(port, f"{method} / HTTP/1.1\r\nHost: x\r\nConnection: close"
                      "\r\n\r\n".encode())[0]


@pytest.mark.parametrize("name", _TWO)
def test_repro_vera_serve_writes_one_content_length(name: str) -> None:
    method, first, second, body, status = _TWO[name]
    with _Server(_two(first, second, body)) as srv:
        assert _two_status(srv.port, method) == status


@pytest.mark.skipif(
    shutil.which("wasmtime") is None, reason="stock wasmtime CLI not installed")
@pytest.mark.parametrize("name", _TWO)
def test_repro_a_component_writes_one_content_length(name: str, tmp_path: Path) -> None:
    from tests.test_wasi_target import _WasmtimeServe

    method, first, second, body, status = _TWO[name]
    component = emit_wasi_component(
        _compile_ok(_two(first, second, body)), world="server")
    with _WasmtimeServe(component, tmp_path) as srv:
        assert _two_status(srv.port, method) == status


# ---------------------------------------------------------------------
# The adapter's roots
# ---------------------------------------------------------------------

#: Eight response headers, so the library allocates while it reads them, and
#: a body made in the handler, so nothing but the `Response` holds it.
_ROOTED = """public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, HEADERS, string_concat(@String.0, "!"))
  }
}
"""


def _rooted_answer(port: int) -> tuple[int, bytes]:
    """The answer to a body that comes in two reads, the first shorter than
    the buffer's first 4 KiB: the buffer grows with bytes in it."""
    with socket.create_connection(("127.0.0.1", port), timeout=30) as sock:
        sock.sendall(b"POST / HTTP/1.0\r\nHost: x\r\nContent-Length: 8100\r\n\r\n"
                     + b"a" * 100)
        time.sleep(0.5)
        sock.sendall(b"b" * 8000)
        response = http.client.HTTPResponse(sock)
        try:
            response.begin()
            return response.status, response.read()
        except (http.client.HTTPException, OSError):
            return 0, b""


@pytest.mark.skipif(
    shutil.which("wasmtime") is None, reason="stock wasmtime CLI not installed")
@pytest.mark.parametrize("root", ["body-grow", "response"])
def test_repro_each_root_of_the_adapter_is_needed(
    root: str, monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    """With a collection at every allocation, the adapter without the root
    answers otherwise."""
    from tests.test_wasi_target import _WasmtimeServe

    headers = "map_new()"
    for n in range(8):
        headers = f'map_insert({headers}, "x-header-{n}", "value {n}")'
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = _compile_ok(_ROOTED.replace("HEADERS", headers))
    monkeypatch.delenv("VERA_EAGER_GC")
    wat = emit_wasi_component(compiled, world="server")
    want = (200, b"a" * 100 + b"b" * 8000 + b"!")
    with _WasmtimeServe(wat, tmp_path, "rooted.wat") as srv:
        assert _rooted_answer(srv.port) == want
    unrooted, removed = re.subn(
        rf"\n *local\.get \S+\n *call \$shadow_push ;; root: {root}(?=\n)", "", wat)
    assert removed == 1
    with _WasmtimeServe(unrooted, tmp_path, "unrooted.wat") as srv:
        assert _rooted_answer(srv.port) != want


# ---------------------------------------------------------------------
# The test fixture that drops functions leaves the library alone
# ---------------------------------------------------------------------

@pytest.mark.usefixtures("skip_map_inserts")
def test_the_skip_fixture_drops_the_program_s_functions_alone() -> None:
    """`skip_map_inserts` (`tests/codegen_helpers.py`) makes code generation
    drop a function that calls `map_insert`.  `vera_request` calls it, and a
    handler's module must hold that one whatever the program does."""
    compiled = pipeline.compile("""public fn g(@Map<Int, Int> -> @Map<Int, Int>)
  requires(true) ensures(true) effects(pure)
{ map_insert(@Map<Int, Int>.0, 1, 2) }

public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{ Response(200, map_new(), "") }
""", file="h.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    assert [d.error_code for d in compiled.warnings] == ["E602"]
    names = wat_fn_names(compiled.wat)
    assert "g" not in names
    assert "vera_request" in names


#: What verifying the library proves of `serve.vera`, for each of its
#: functions with its helpers.  `tests/test_library_in_module_1731.py` pins
#: the rest, over a program that has no handler.
_VERIFIED = {
    "vera_request": {
        ("verified", "requires"): 4, ("verified", "ensures"): 4,
        ("verified", "int_overflow"): 4, ("verified", "div_zero"): 4,
        ("verified", "call_pre"): 2, ("tier3", "decreases"): 1,
        ("tier3", "index_bounds"): 2},
    "vera_response": {
        ("verified", "requires"): 6, ("verified", "ensures"): 6,
        ("verified", "index_bounds"): 1, ("verified", "int_overflow"): 2,
        ("tier3", "decreases"): 1},
    "vera_token": {("verified", "requires"): 2, ("verified", "ensures"): 2},
    "vera_has_control": {("verified", "requires"): 1, ("verified", "ensures"): 1},
}


def test_the_library_verifies_with_pinned_totals() -> None:
    from tests.test_library_in_module_1731 import _helper_owners

    verified = pipeline.verify_library(HEADER_ECHO, file="h.vera")
    owner = _helper_owners(verified)
    totals: dict[str, dict[tuple[str, str], int]] = {name: {} for name in _VERIFIED}
    for record in verified.result.obligations[verified.program_records:]:
        name = owner.get(record.fn_name, record.fn_name.split("$")[0])
        if name in totals:
            key = (str(record.status), str(record.kind))
            totals[name][key] = totals[name].get(key, 0) + 1
    assert totals == _VERIFIED
