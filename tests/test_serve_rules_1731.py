"""Each rule for a `Request` and a `Response` is written once (#1731).

The rules spec §9.5.6 states for what a handler is given, and for what of its
answer can be written, are Vera source in `vera/library/serve.vera`, compiled
into the module.  `vera serve` and the wasi:http adapter call it.

The proof is a mutation: a rule changed in the library source changes the
answer of both servers.  A server with a copy of its own would not move.
"""

from __future__ import annotations

import ast
import json
import re
import shutil
from pathlib import Path
from typing import NamedTuple

import pytest

from tests import pipeline
from tests.codegen_helpers import _compile_ok
from tests.test_serve import (
    BODY_ECHO,
    HEADER_ECHO,
    HEADER_FROM_THE_CLIENT,
    RESPONSE_FROM_THE_CLIENT,
    _raw,
    _Server,
)
from vera import prelude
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


def _change(monkeypatch: pytest.MonkeyPatch, rule: Rule) -> None:
    source = prelude.library_source

    def changed(name: str) -> str:
        text = source(name)
        if name != "serve":
            return text
        assert rule.old in text, "the library no longer states the rule so"
        return text.replace(rule.old, rule.new)

    monkeypatch.setattr(prelude, "library_source", changed)


@pytest.mark.parametrize("name", RULES)
def test_vera_serve_has_no_rule_of_its_own(
    name: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    rule = RULES[name]
    with _Server(rule.handler) as srv:
        assert _seen(srv.port, rule) == rule.before
    _change(monkeypatch, rule)
    with _Server(rule.handler) as srv:
        assert _seen(srv.port, rule) == rule.after


@pytest.mark.skipif(
    shutil.which("wasmtime") is None, reason="stock wasmtime CLI not installed")
@pytest.mark.parametrize("name", RULES)
def test_the_adapter_has_no_rule_of_its_own(
    name: str, monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    from tests.test_wasi_target import _WasmtimeServe

    rule = RULES[name]
    for wat, want, change in (("a.wat", rule.before, False), ("b.wat", rule.after, True)):
        if change:
            _change(monkeypatch, rule)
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
    code = code.replace("'; '.join(wrong)", "")
    # A separator, the header it depends on, a UTF-8 test, and the statuses
    # with a rule of their own.  (204 and 304 stay, for the Content-Length
    # the server itself adds: framing.)
    for rule in (r"'; '", r"', '\\.join", r"(?i)cookie", r"UnicodeDecodeError",
                 r"decode\('utf-?8", r"\b205\b", r"\b599\b", r"transfer-encoding' ?:"):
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
}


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
])
def test_a_handler_holds_them(signature: str, before: str) -> None:
    """The handler `validate_handler` takes, an alias read through."""
    assert _held(signature, before) == _HOST_CALLED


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


def test_repro_a_handler_holds_no_unicode_table() -> None:
    """HTTP's names and numbers are ASCII, so no rule reads one through a
    built-in that knows every character: those bring 37 KB of tables."""
    typed = pipeline.typed(HEADER_ECHO, file="h.vera")
    declared = set(re.findall(
        r"^(?:private|public) fn (\w+)", prelude.library_source("unicode"), re.M))
    assert {"vera_nd", "vera_lower_rows", "string_lower"} <= declared
    assert typed.library & declared == set()
