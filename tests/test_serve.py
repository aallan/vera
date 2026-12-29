"""End-to-end tests for the #305 ``vera serve`` driver.

The driver (``vera/runtime/server.py``) serves a compiled program's
``handle(Request -> Response)`` function over HTTP: one fresh
instantiation per request (perfect isolation — WASI.md check 9 measured
instantiation at ~0.02 ms), the request's bytes made a Request by
the module's ``vera_request``, the Response held to its
``vera_response``, and a handler trap (including a contract violation) mapped to a 500 whose body carries the trap
diagnostic.

All tests bind an ephemeral port (``port=0``) per the cross-platform
fixture rules in TESTING.md.
"""

from __future__ import annotations

import http.client
import io
import itertools
import json
import re
import shutil
import socket
import threading
import urllib.request
from pathlib import Path

import pytest
import wasmtime

from tests.codegen_helpers import _compile_ok
from tests.test_wasi_target import STATE_HANDLER
from vera.runtime.server import (
    _chunk_size,
    _chunked_body,
    make_server,
    request_headers,
)


ECHO_HANDLER = """
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) ->
      Response(200, map_insert(map_new(), "x-echo-path", @String.1),
               string_concat(@String.0, @String.2))
  }
}
"""
# De Bruijn in the arm: the three String bindings are method (oldest,
# @String.2), path (@String.1), body (most recent, @String.0); headers
# bind the @Map slot and do not shift String indices.


def _request(
    url: str, method: str = "GET", body: bytes | None = None,
) -> tuple[int, dict[str, str], str]:
    req = urllib.request.Request(url, data=body, method=method)
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            return (
                resp.status,
                {k.lower(): v for k, v in resp.headers.items()},
                resp.read().decode("utf-8"),
            )
    except urllib.error.HTTPError as err:  # 4xx/5xx still carry a body
        return (
            err.code,
            {k.lower(): v for k, v in err.headers.items()},
            err.read().decode("utf-8"),
        )


class _Server:
    """Context manager: serve `source` on an ephemeral port."""

    def __init__(self, source: str) -> None:
        self._result = _compile_ok(source)
        self._httpd = make_server(self._result, host="127.0.0.1", port=0)
        self.port = self._httpd.server_address[1]

    def __enter__(self) -> "_Server":
        self._thread = threading.Thread(
            target=self._httpd.serve_forever, daemon=True,
        )
        self._thread.start()
        return self

    def __exit__(self, *exc: object) -> None:
        self._httpd.shutdown()
        self._httpd.server_close()

    def url(self, path: str) -> str:
        return f"http://127.0.0.1:{self.port}{path}"


class TestServeEndToEnd305:
    def test_get_echoes_method_and_path_header(self) -> None:
        with _Server(ECHO_HANDLER) as srv:
            status, headers, body = _request(srv.url("/hello"))
        assert status == 200
        assert body == "GET"  # empty request body + method
        assert headers.get("x-echo-path") == "/hello"

    def test_post_body_reaches_the_handler(self) -> None:
        with _Server(ECHO_HANDLER) as srv:
            status, _headers, body = _request(
                srv.url("/submit"), method="POST", body=b"payload:",
            )
        assert status == 200
        assert body == "payload:POST"

    def test_handler_status_propagates(self) -> None:
        source = """
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{ Response(404, map_new(), "nope") }
"""
        with _Server(source) as srv:
            status, _headers, body = _request(srv.url("/missing"))
        assert status == 404
        assert body == "nope"

    def test_contract_violation_maps_to_500_with_diagnostic(self) -> None:
        """The #305 headline inverse: a handler whose postcondition
        fails at runtime answers 500, and the body carries the
        contract-violation trap diagnostic — never a hung connection
        or a silent empty 200."""
        source = """
public fn handle(@Request -> @Response)
  requires(true)
  ensures(false)
  effects(<HttpServer>)
{ Response(200, map_new(), "never") }
"""
        with _Server(source) as srv:
            status, _headers, body = _request(srv.url("/boom"))
        assert status == 500
        payload = json.loads(body)
        assert payload["trap_kind"] == "contract_violation"

    def test_requests_are_isolated_fresh_instance_each(
        self, monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        """Instance-per-request: each request is answered by a module
        instance of its own, so nothing one leaves in a global or in memory
        is there for the next.  The answers alone cannot say so: a handler
        writes the cell's first value (#2112), so both are `1` in one
        instance too."""
        made: list[wasmtime.Instance] = []
        instantiate = wasmtime.Linker.instantiate

        def recorded(
            linker: wasmtime.Linker, store: wasmtime.Store,
            module: wasmtime.Module,
        ) -> wasmtime.Instance:
            made.append(instantiate(linker, store, module))
            return made[-1]

        monkeypatch.setattr(wasmtime.Linker, "instantiate", recorded)
        source = """
public fn bump(@Unit -> @Int)
  requires(true) ensures(true) effects(<State<Int>>)
{
  put(get(()) + 1);
  get(())
}

public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    Response(200, map_new(), int_to_string(bump(())))
  }
}
"""
        with _Server(source) as srv:
            answers = []
            for path in ("/a", "/b"):
                _status, _headers, body = _request(srv.url(path))
                answers.append((body, len(made)))
        assert answers == [("1", 1), ("1", 2)], (
            "a request was answered without an instance of its own"
        )

    def test_a_pointer_cell_holds_its_value_in_a_handler(self) -> None:
        """The request's path, kept in a `State<Option<String>>` cell over
        allocations past the first collection (#2105), comes back whole."""
        with _Server(STATE_HANDLER) as srv:
            answers = [_request(srv.url(path))
                       for path in ("/first", "/second/path")]
        assert [(status, body) for status, _headers, body in answers] == [
            (200, "kept /first"), (200, "kept /second/path")]

    def test_round_trip_under_eager_gc(
        self, monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        """The Request builder's shadow-rooting survives eager GC: with
        VERA_EAGER_GC=1 every allocation collects, so an unrooted
        method/path/headers/body allocation would be swept mid-build
        (#570/#692 class) and the echo would return garbage."""
        monkeypatch.setenv("VERA_EAGER_GC", "1")
        with _Server(ECHO_HANDLER) as srv:
            status, headers, body = _request(
                srv.url("/gc"), method="POST", body=b"rooted:",
            )
        assert status == 200
        assert body == "rooted:POST"
        assert headers.get("x-echo-path") == "/gc"


class TestServeValidation305:
    def test_missing_handler_is_a_clean_error(self) -> None:
        result = _compile_ok("""
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{ 0 }
""")
        with pytest.raises(ValueError, match="handle"):
            make_server(result, host="127.0.0.1", port=0)

    def test_wrong_signature_is_a_clean_error(self) -> None:
        result = _compile_ok("""
public fn handle(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""")
        with pytest.raises(ValueError, match="Request"):
            make_server(result, host="127.0.0.1", port=0)


#: Answers with each `x-` header of the request, and its cookies, as `name=value`, joined by `;`.
HEADER_ECHO = """
private fn echo(@Map<String, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  string_join(array_map(array_filter(map_keys(@Map<String, String>.0), fn(@String -> @Bool) effects(pure) { string_starts_with(@String.0, "x-") || @String.0 == "cookie" }), fn(@String -> @String) effects(pure) { string_concat(@String.0, string_concat("=", option_unwrap_or(map_get(@Map<String, String>.0, @String.0), "?"))) }), ";")
}

public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_new(), echo(@Map<String, String>.0))
  }
}
"""

#: What stands between `Host` and `X-After` in a request, and the answer: the
#: headers the handler sees, or None for a 400.  A handler that answers without
#: `x-after` has lost a header it was sent.
HEADER_TABLE: dict[str, tuple[bytes, str | None]] = {
    "plain": (b"X-A: 1\r\n", "x-a=1"),
    "every token character": (b"X-!#$%&'*+.^_`|~09aZ: 1\r\n", "x-!#$%&'*+.^_`|~09az=1"),
    "value holds a colon": (b"X-A: b: c\r\n", "x-a=b: c"),
    "empty value": (b"X-A:\r\n", "x-a="),
    "whitespace round the value": (b"X-A: \t a b \t \r\n", "x-a=a b"),
    "tab in the value": (b"X-A: a\tb\r\n", "x-a=a\tb"),
    "UTF-8 value": ("X-A: \u00e9\u20ac\r\n".encode(), "x-a=\u00e9\u20ac"),
    "line ended by LF alone": (b"X-A: 1\n", "x-a=1"),
    "repeated name": (b"X-A: 1\r\nX-B: 2\r\nx-a: 3\r\nX-A: 4\r\n", "x-a=1, 3, 4;x-b=2"),
    "repeated name, empty values": (b"X-A:\r\nX-A: 1\r\nX-A:\r\n", "x-a=, 1, "),
    "repeated Cookie": (
        b"X-A: 1\r\nCookie: a=1\r\nCOOKIE: b=2\r\nX-A: 2\r\n", "cookie=a=1; b=2;x-a=1, 2"),
    "names of one length": (b"X-A: 1\r\nX-B: 2\r\n", "x-a=1;x-b=2"),
    "name not ASCII": (b"X-\xc9A: 1\r\n", None),
    "space before the colon": (b"X-A : 1\r\n", None),
    "tab before the colon": (b"X-A\t: 1\r\n", None),
    "space in the name": (b"X A: 1\r\n", None),
    "empty name": (b": 1\r\n", None),
    "no colon": (b"X-A\r\n", None),
    "folded line": (b"X-A: 1\r\n  2\r\n", None),
    "folded line, tab": (b"X-A: 1\r\n\t2\r\n", None),
    "NUL in the value": (b"X-A: a\0b\r\n", None),
    "CR in the value": (b"X-A: a\rX-B: b\r\n", None),
    "CR before the line end": (b"X-A: a\r\r\n", None),
    "VT in the value": (b"X-A: a\x0bb\r\n", None),
    "DEL in the value": (b"X-A: a\x7fb\r\n", None),
    "value not UTF-8": (b"X-A: \xe9\r\n", None),
    "value cut inside a character": (b"X-A: a\xe2\x82\r\n", None),
    "value holds a surrogate": (b"X-A: \xed\xa0\x80\r\n", None),
    "Content-Length not a number": (b"Content-Length: x\r\n", None),
    "Content-Length with a sign": (b"Content-Length: +2\r\n", None),
    "two lengths": (b"Content-Length: 1\r\nContent-Length: 2\r\n", None),
}

#: The row only `vera serve` answers so: `wasmtime serve` gives a handler no
#: `Host`, and takes two.
NATIVE_ROWS: dict[str, tuple[bytes, str | None]] = {
    "second Host": (b"Host: y\r\n", None),
}


def _raw(port: int, request: bytes, *, end: bool = False) -> tuple[int, str]:
    """The answer to *request*'s exact bytes (*end* closes the sending side)."""
    with socket.create_connection(("127.0.0.1", port), timeout=30) as sock:
        sock.sendall(request)
        if end:
            sock.shutdown(socket.SHUT_WR)
        method = request.split(b" ", 1)[0].decode("ascii")
        response = http.client.HTTPResponse(sock, method=method)
        try:
            response.begin()
        except http.client.HTTPException as exc:
            return 0, f"no answer: {exc!r}"
        return response.status, response.read().decode("utf-8")


def _headers_seen(body: str) -> list[str]:
    """The echo's headers, sorted: `wasmtime serve` gives different names in
    an order of its own, which RFC 9110 section 5.3 makes insignificant."""
    return sorted(body.split(";"))


def _answers(
    port: int, table: dict[str, tuple[bytes, str | None]],
) -> dict[str, tuple[int, list[str] | None]]:
    out: dict[str, tuple[int, list[str] | None]] = {}
    for name, (lines, _) in table.items():
        status, body = _raw(
            port, b"POST / HTTP/1.1\r\nHost: x\r\n" + lines
            + b"X-After: z\r\nConnection: close\r\n\r\nhi")
        out[name] = (status, None if status == 400 else _headers_seen(body))
    return out


def _expected(
    table: dict[str, tuple[bytes, str | None]],
) -> dict[str, tuple[int, list[str] | None]]:
    return {
        name: (400, None) if seen is None
        else (200, _headers_seen(f"{seen};x-after=z"))
        for name, (_, seen) in table.items()
    }


class TestRequestHeaders:
    """A request's headers reach the handler whole, or the answer is 400."""

    def test_repro_a_header_after_a_non_ascii_name_is_not_lost(self) -> None:
        with _Server(HEADER_ECHO) as srv:
            status, _ = _raw(
                srv.port, b"GET / HTTP/1.1\r\nHost: x\r\nX-Before: 1\r\n"
                b"X-\xc9A: 1\r\nX-After: 2\r\nConnection: close\r\n\r\n")
        assert status == 400

    def test_vera_serve_answers_the_table(self) -> None:
        table = HEADER_TABLE | NATIVE_ROWS
        with _Server(HEADER_ECHO) as srv:
            assert _answers(srv.port, table) == _expected(table)

    @pytest.mark.skipif(
        shutil.which("wasmtime") is None,
        reason="stock wasmtime CLI not installed",
    )
    @pytest.mark.parametrize("eager_gc", ["0", "1"])
    def test_the_server_world_answers_the_same_table(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, eager_gc: str,
    ) -> None:
        """Again with a collection at every allocation: the adapter holds a
        header's name and values across the allocations that join them."""
        from tests.test_wasi_target import _WasmtimeServe
        from vera.codegen.wasi import emit_wasi_component

        monkeypatch.setenv("VERA_EAGER_GC", eager_gc)
        component = emit_wasi_component(_compile_ok(HEADER_ECHO), world="server")
        with _WasmtimeServe(component, tmp_path) as srv:
            assert _answers(srv.port, HEADER_TABLE) == _expected(HEADER_TABLE)

    @pytest.mark.parametrize("request_bytes", [
        b"GET / HTTP/1.1\r\n X-A: 1\r\nHost: x\r\n\r\n",
        b"GET / HTTP/1.1\r\nHost: x\r\nX-Af",
        b"GET / HTTP/1.1\r\nHost: x\r\nX-After: 2\r\n",
    ], ids=["whitespace before the first field", "cut in a line", "cut after a line"])
    def test_a_malformed_section_is_refused(self, request_bytes: bytes) -> None:
        with _Server(HEADER_ECHO) as srv:
            status, _ = _raw(srv.port, request_bytes, end=True)
        assert status == 400

    def test_the_answer_names_the_line(self) -> None:
        with _Server(HEADER_ECHO) as srv:
            status, body = _raw(
                srv.port, b"GET / HTTP/1.1\r\nHost: x\r\nX-\xc9A: 1\r\n\r\n")
        assert status == 400
        assert "header line 2" in body
        assert "RFC 9110 section 5.1" in body

    def test_a_value_goes_out_as_it_came_in(self) -> None:
        """Both directions are UTF-8, so a handler that echoes a value sends
        the bytes it was sent."""
        source = """
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_insert(map_new(), "x-back", option_unwrap_or(map_get(@Map<String, String>.0, "x-a"), "?")), "")
  }
}
"""
        with _Server(source) as srv, socket.create_connection(
            ("127.0.0.1", srv.port), timeout=30,
        ) as sock:
            sock.sendall("GET / HTTP/1.1\r\nHost: x\r\nX-A: \u00e9\u20ac\r\n\r\n".encode())
            answer = b"".join(iter(lambda: sock.recv(4096), b""))
        assert "\r\nx-back: \u00e9\u20ac\r\n".encode() in answer


#: Answers with the path and the body the handler was given.
BODY_ECHO = """
public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_new(), string_concat(@String.1, string_concat(" ", @String.0)))
  }
}
"""


def _post(headers: bytes, body: bytes, *, version: bytes = b"1.1") -> bytes:
    return (b"POST /p HTTP/" + version + b"\r\nHost: x\r\n" + headers
            + b"Connection: close\r\n\r\n" + body)


def _chunks(body: bytes, coding: bytes = b"chunked") -> bytes:
    return _post(b"Transfer-Encoding: " + coding + b"\r\n", body)


#: A request, and its answer: the status of a refusal, or the path and body
#: the handler was given.
REQUEST_TABLE: dict[str, tuple[bytes, int | str]] = {
    "body": (_post(b"Content-Length: 2\r\n", b"hi"), "/p hi"),
    "UTF-8 body": (
        _post(b"Content-Length: 5\r\n", "\u00e9\u20ac".encode()), "/p \u00e9\u20ac"),
    "body not UTF-8": (_post(b"Content-Length: 3\r\n", b"a\xffb"), 400),
    "body cut inside a character": (_post(b"Content-Length: 2\r\n", b"\xe2\x82"), 400),
    "path starting with two slashes": (
        b"GET //a HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n", "//a "),
    "chunked": (_chunks(b"2\r\nhi\r\nA\r\n 012345678\r\n0\r\n\r\n"), "/p hi 012345678"),
    "chunked, no data": (_chunks(b"0\r\n\r\n"), "/p "),
    "chunked, in capitals": (_chunks(b"2\r\nhi\r\n0\r\n\r\n", b"Chunked"), "/p hi"),
    "chunk extension": (_chunks(b"2;a=b\r\nhi\r\n0;c\r\n\r\n"), "/p hi"),
    "chunked trailer": (_chunks(b"2\r\nhi\r\n0\r\nX-T: 1\r\n\r\n"), "/p hi"),
    "character over two chunks": (
        _chunks(b"1\r\n\xc3\r\n1\r\n\xa9\r\n0\r\n\r\n"), "/p \u00e9"),
    "UTF-8 path": (
        "GET /\u00e9\u00e0 HTTP/1.1\r\nHost: x\r\n\r\n".encode(), "/\u00e9\u00e0 "),
    "path not UTF-8": (b"GET /\xe9 HTTP/1.1\r\nHost: x\r\n\r\n", 400),
    "path ending in half a character": (b"GET /\xc3\xa0\xa0 HTTP/1.1\r\nHost: x\r\n\r\n", 400),
    "control character in the path": (b"GET /a\x0bb HTTP/1.1\r\nHost: x\r\n\r\n", 400),
    "two spaces in the request line": (b"GET  / HTTP/1.1\r\nHost: x\r\n\r\n", 400),
    "length with leading zeros": (_post(b"Content-Length: " + b"0" * 5000 + b"2\r\n", b"hi"), "/p hi"),
    "coding not ending in chunked": (_chunks(b"hi", b"gzip"), 400),
    "chunked in HTTP/1.0": (
        _post(b"Transfer-Encoding: chunked\r\n", b"0\r\n\r\n", version=b"1.0"), 400),
    "chunked body not UTF-8": (_chunks(b"1\r\n\xc3\r\n0\r\n\r\n"), 400),
}

#: The rows only `vera serve` answers so.  `wasmtime serve` reads the framing
#: for a component, and answers these its own way (spec §13.7).
NATIVE_REQUESTS: dict[str, tuple[bytes, int | str]] = {
    "HTTP/1.1 without a Host": (b"GET / HTTP/1.1\r\n\r\n", 400),
    "HTTP/1.0 without a Host": (b"GET /p HTTP/1.0\r\n\r\n", "/p "),
    "body shorter than its length": (_post(b"Content-Length: 9\r\n", b"hi"), 400),
    "length over the limit": (_post(b"Content-Length: 67108865\r\n", b"hi"), 413),
    "length over 64 bits": (_post(b"Content-Length: " + b"9" * 30 + b"\r\n", b"hi"), 413),
    "length of 5,000 digits": (_post(b"Content-Length: " + b"9" * 5000 + b"\r\n", b"hi"), 413),
    "chunk over the limit": (_chunks(b"4000001\r\nhi"), 413),
    "chunks over the limit together": (_chunks(b"1\r\na\r\n4000000\r\nhi"), 413),
    "chunk size not hexadecimal": (_chunks(b"g\r\nhi\r\n0\r\n\r\n"), 400),
    "chunk size with a sign": (_chunks(b"+2\r\nhi\r\n0\r\n\r\n"), 400),
    "chunk size ended by LF alone": (_chunks(b"2\nhi\r\n0\r\n\r\n"), 400),
    "chunk longer than its size": (_chunks(b"2\r\nhip\r\n0\r\n\r\n"), 400),
    "chunk shorter than its size": (_chunks(b"9\r\nhi\r\n"), 400),
    "chunked, no last chunk": (_chunks(b"2\r\nhi\r\n"), 400),
    "chunked, trailer not ended": (_chunks(b"2\r\nhi\r\n0\r\nX-T: 1\r\n"), 400),
    "chunked, trailer malformed": (_chunks(b"0\r\nX T: 1\r\n\r\n"), 400),
    "chunked with a length": (
        _post(b"Transfer-Encoding: chunked\r\nContent-Length: 2\r\n", b"0\r\n\r\n"), 400),
    "coding under chunked": (_chunks(b"0\r\n\r\n", b"gzip, chunked"), 501),
}


def _request_answers(
    port: int, table: dict[str, tuple[bytes, int | str]], *, end: bool,
) -> dict[str, int | str]:
    out: dict[str, int | str] = {}
    for name, (request, _) in table.items():
        status, body = _raw(port, request, end=end)
        out[name] = body if status == 200 else status
    return out


#: Answers with one header, named and valued by the request's `x-name` and
#: `x-value`, decoded as a program decodes a query.
HEADER_FROM_THE_CLIENT = """
private fn field(@Map<String, String>, @String -> @String)
  requires(true) ensures(true) effects(pure)
{
  match url_decode(option_unwrap_or(map_get(@Map<String, String>.0, @String.0), "")) {
    Ok(@String) -> @String.0,
    Err(@String) -> "undecodable"
  }
}

public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(200, map_insert(map_new(), field(@Map<String, String>.0, "x-name"), field(@Map<String, String>.0, "x-value")), "body")
  }
}
"""

#: A response header's name and value, percent-encoded, and the answer's
#: status.
RESPONSE_TABLE: dict[str, tuple[str, str, int]] = {
    "plain": ("x-a", "1", 200),
    "tab in the value": ("x-a", "a%09b", 200),
    "UTF-8 value": ("x-a", "%C3%A9", 200),
    "empty value": ("x-a", "", 200),
    "a header split off": ("x-a", "1%0D%0ASet-Cookie: s=1", 500),
    "a body split off": ("x-a", "1%0D%0A%0D%0Asplit", 500),
    "LF in the value": ("x-a", "1%0ASet-Cookie: s=1", 500),
    "CR in the value": ("x-a", "1%0Db", 500),
    "NUL in the value": ("x-a", "1%00b", 500),
    "ESC in the value": ("x-a", "1%1Bb", 500),
    "DEL in the value": ("x-a", "1%7Fb", 500),
    "empty name": ("", "1", 500),
    "space in the name": ("x a", "1", 500),
    "colon in the name": ("x-a:b", "1", 500),
    "CR LF in the name": ("x-a%0D%0AX-B", "1", 500),
    "name not ASCII": ("x-%C3%A9", "1", 500),
    "a framing of its own": ("Transfer-Encoding", "chunked", 500),
}


def _response_statuses(port: int) -> dict[str, int]:
    out = {}
    for name, (field, value, _) in RESPONSE_TABLE.items():
        with socket.create_connection(("127.0.0.1", port), timeout=30) as sock:
            sock.sendall(
                f"GET / HTTP/1.1\r\nHost: x\r\nX-Name: {field}\r\nX-Value: {value}"
                "\r\nConnection: close\r\n\r\n".encode())
            answer = b"".join(iter(lambda: sock.recv(4096), b""))
        out[name] = int(answer.split(b" ", 2)[1])
        assert b"\r\nset-cookie" not in answer.lower(), name
        assert not answer.endswith(b"split"), name
    return out


#: Answers with the status, the body and, where there is one, the
#: `Content-Length` that the request's `x-` headers give.
RESPONSE_FROM_THE_CLIENT = """
private fn field(@Map<String, String>, @String -> @String)
  requires(true) ensures(true) effects(pure)
{
  option_unwrap_or(map_get(@Map<String, String>.0, @String.0), "")
}

public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer>)
{
  match @Request.0 {
    Request(@String, @String, @Map<String, String>, @String) -> Response(result_unwrap_or(parse_int(field(@Map<String, String>.0, "x-status")), 200), if field(@Map<String, String>.0, "x-length") == "" then { map_new() } else { map_insert(map_new(), "Content-Length", field(@Map<String, String>.0, "x-length")) }, field(@Map<String, String>.0, "x-body"))
  }
}
"""

#: A method and what the handler returns for it (status, body, its own
#: `Content-Length` or ""), and whether that can be written.
WRITTEN_TABLE: dict[tuple[str, int, str, str], bool] = {
    **{("GET", status, "hello", ""): True for status in (200, 299, 404, 500, 599)},
    **{("GET", status, "hello", ""): False for status in (
        -1, 0, 99, 100, 101, 199, 600, 999, 1000, 65536, 65736, 2**32 + 200)},
    **{("GET", status, "", ""): True for status in (200, 204, 205, 304)},
    **{("GET", status, "hello", ""): False for status in (204, 205, 304)},
    **{("HEAD", status, "hello", ""): True for status in (200, 404)},
    **{("HEAD", status, "hello", ""): False for status in (101, 204, 205, 304, 600)},
    **{("HEAD", status, "", ""): True for status in (200, 204, 304)},
    ("GET", 200, "hello", "5"): True,
    ("HEAD", 200, "hello", "5"): True,
    ("HEAD", 200, "", "9"): True,
    ("GET", 304, "", "9"): True,
    ("HEAD", 200, "", "\u0663"): False,
    ("GET", 304, "", "\u0663"): False,
    ("GET", 200, "hello", "3"): False,
    ("GET", 200, "hello", "9"): False,
    ("GET", 200, "", "9"): False,
    ("GET", 200, "hello", "x"): False,
    ("GET", 200, "hello", "5, 5"): False,
    ("HEAD", 200, "hello", "9"): False,
    ("HEAD", 200, "", "x"): False,
    ("GET", 204, "", "0"): False,
}


def _written(
    port: int, table: dict[tuple[str, int, str, str], bool],
) -> dict[tuple[str, int, str, str], tuple[int, bytes, str | None]]:
    """Each row's status, the content that follows the header section, and
    its `Content-Length`; a refusal's own content is left out."""
    out = {}
    for row in table:
        method, status, body, length = row
        with socket.create_connection(("127.0.0.1", port), timeout=30) as sock:
            sock.sendall(
                f"{method} / HTTP/1.1\r\nHost: x\r\nX-Status: {status}\r\nX-Body: {body}"
                f"\r\nX-Length: {length}\r\nConnection: close\r\n\r\n".encode())
            answer = b"".join(iter(lambda: sock.recv(4096), b""))
        section, _, content = answer.partition(b"\r\n\r\n")
        start, *lines = section.split(b"\r\n")
        headers = {
            name.decode().lower(): value.decode()
            for name, value in request_headers([line + b"\r\n" for line in lines] + [b"\r\n"])}
        if "transfer-encoding" in headers:
            content = _chunked_body(io.BytesIO(content))
        code = int(start.split(b" ")[1])
        refused = code == 500 and status != 500 and method != "HEAD"
        out[row] = (
            code, b"refused" if refused else content, headers.get("content-length"))
    return out


def _to_write(
    table: dict[tuple[str, int, str, str], bool],
) -> dict[tuple[str, int, str, str], tuple[int, bytes]]:
    return {
        row: (row[1], b"" if row[0] == "HEAD" else row[2].encode()) if written
        else (500, b"" if row[0] == "HEAD" else b"refused")
        for row, written in table.items()
    }


class TestNothingChangedInSilence:
    """What the handler is given is what was sent, and what is sent is what it
    returned; anything else is an answer that says so."""

    def test_repro_a_response_header_cannot_split_the_response(self) -> None:
        with _Server(HEADER_FROM_THE_CLIENT) as srv:
            status, body = _raw(
                srv.port, b"GET / HTTP/1.1\r\nHost: x\r\nX-Name: x-a\r\n"
                b"X-Value: 1%0D%0ASet-Cookie: s=1\r\n\r\n")
        assert status == 500
        answer = json.loads(body)
        assert answer["trap_kind"] == "bad_response"
        assert "x-a" in answer["error"]
        assert answer["frames"] == []

    def test_vera_serve_answers_the_requests(self) -> None:
        table = REQUEST_TABLE | NATIVE_REQUESTS
        with _Server(BODY_ECHO) as srv:
            assert _request_answers(srv.port, table, end=True) == {
                name: answer for name, (_, answer) in table.items()}

    def test_vera_serve_answers_the_responses(self) -> None:
        with _Server(HEADER_FROM_THE_CLIENT) as srv:
            assert _response_statuses(srv.port) == {
                name: status for name, (_, _, status) in RESPONSE_TABLE.items()}

    @pytest.mark.skipif(
        shutil.which("wasmtime") is None,
        reason="stock wasmtime CLI not installed",
    )
    def test_the_server_world_writes_the_same_responses(self, tmp_path: Path) -> None:
        from tests.test_wasi_target import _WasmtimeServe
        from vera.codegen.wasi import emit_wasi_component

        component = emit_wasi_component(
            _compile_ok(RESPONSE_FROM_THE_CLIENT), world="server")
        with _WasmtimeServe(component, tmp_path) as srv:
            got = _written(srv.port, WRITTEN_TABLE)
        assert {row: answer[:2] for row, answer in got.items()} == _to_write(WRITTEN_TABLE)

    def test_vera_serve_writes_a_response_or_says_why_not(self) -> None:
        """RFC 9110 section 15: a final status is 200 to 599.  Sections 6.4.1
        and 15.3.6: a HEAD response has no content, nor a 204, 205 or 304."""
        with _Server(RESPONSE_FROM_THE_CLIENT) as srv:
            got = _written(srv.port, WRITTEN_TABLE)
        assert {row: answer[:2] for row, answer in got.items()} == _to_write(WRITTEN_TABLE)
        lengths = {
            row: got[row][2] for row, written in WRITTEN_TABLE.items() if written}
        # Section 8.6: a 204 has none, a 304's is the handler's to give, and
        # a HEAD response's is the length of the body the handler returned.
        assert lengths == {
            row: row[3] or (None if row[1] in (204, 304) else str(len(row[2])))
            for row in lengths}

    def test_a_status_that_cannot_be_written_is_a_failed_handler(self) -> None:
        with _Server(RESPONSE_FROM_THE_CLIENT) as srv:
            status, body = _raw(
                srv.port, b"GET / HTTP/1.1\r\nHost: x\r\nX-Status: 999\r\n\r\n")
        assert status == 500
        answer = json.loads(body)
        assert answer["trap_kind"] == "bad_response"
        assert "999" in answer["error"]

    @pytest.mark.skipif(
        shutil.which("wasmtime") is None,
        reason="stock wasmtime CLI not installed",
    )
    def test_the_server_world_answers_alike(self, tmp_path: Path) -> None:
        from tests.test_wasi_target import _WasmtimeServe
        from vera.codegen.wasi import emit_wasi_component

        for name, source in (("b", BODY_ECHO), ("h", HEADER_FROM_THE_CLIENT)):
            component = emit_wasi_component(_compile_ok(source), world="server")
            with _WasmtimeServe(component, tmp_path, f"{name}.wat") as srv:
                if source is BODY_ECHO:
                    assert _request_answers(srv.port, REQUEST_TABLE, end=False) == {
                        name: answer for name, (_, answer) in REQUEST_TABLE.items()}
                else:
                    assert _response_statuses(srv.port) == {
                        name: status for name, (_, _, status) in RESPONSE_TABLE.items()}


#: The grammar of a chunk's size line (RFC 9112 section 7.1), as an
#: expression.  It is the oracle the server's reading is held to.
_CHUNK_SIZE_LINE = re.compile(rb"([0-9A-Fa-f]+)[ \t]*(?:;[^\r\n]*)?\r\n")


def test_a_chunk_size_line_is_read_as_its_grammar_states() -> None:
    """Every line of up to five pieces reads as the grammar reads it, each
    piece being one of the byte strings the grammar tells apart."""
    pieces = [b"0", b"1f", b"A", b"g", b" ", b"\t", b";", b"x", b"\r", b"\n", b"\r\n"]
    lines = {b"".join(line) for size in range(6)
             for line in itertools.product(pieces, repeat=size)}
    wrong = []
    for line in lines:
        match = _CHUNK_SIZE_LINE.fullmatch(line)
        want = None if match is None else int(match[1], 16)
        if _chunk_size(line) != want:
            wrong.append(line)
    assert not wrong, sorted(wrong)[:10]
    assert _chunk_size(b"1f \t;name=value\r\n") == 31
    assert _chunk_size(b"0\r\n") == 0
