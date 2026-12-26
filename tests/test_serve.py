"""End-to-end tests for the #305 ``vera serve`` driver.

The driver (``vera/runtime/server.py``) serves a compiled program's
``handle(Request -> Response)`` function over HTTP: one fresh
instantiation per request (perfect isolation — WASI.md check 9 measured
instantiation at ~0.02 ms), the Request ADT built into guest memory
host-side, the Response ADT decoded back, and a handler trap (including
a contract violation) mapped to a 500 whose body carries the trap
diagnostic.

All tests bind an ephemeral port (``port=0``) per the cross-platform
fixture rules in TESTING.md.
"""

from __future__ import annotations

import http.client
import json
import shutil
import socket
import threading
import urllib.request
from pathlib import Path

import pytest

from tests.codegen_helpers import _compile_ok
from vera.runtime.server import BadHeader, make_server, request_headers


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

    def test_requests_are_isolated_fresh_instance_each(self) -> None:
        """Instance-per-request: State<Int> mutated inside one request
        must not leak into the next (both requests observe the same
        initial state and answer identically)."""
        source = """
public fn bump(@Unit -> @Int)
  requires(true) ensures(true) effects(<State<Int>>)
{
  put(get(()) + 1);
  get(())
}

public fn handle(@Request -> @Response)
  requires(true) ensures(true) effects(<HttpServer, State<Int>>)
{ Response(200, map_new(), int_to_string(bump(()))) }
"""
        with _Server(source) as srv:
            _s1, _h1, body1 = _request(srv.url("/a"))
            _s2, _h2, body2 = _request(srv.url("/b"))
        assert body1 == "1"
        assert body2 == "1", (
            "state leaked across requests — instance-per-request "
            "isolation is broken"
        )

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


#: Answers with each `x-` header of the request as `name=value`, joined by `;`.
HEADER_ECHO = """
private fn echo(@Map<String, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  string_join(array_map(array_filter(map_keys(@Map<String, String>.0), fn(@String -> @Bool) effects(pure) { string_starts_with(@String.0, "x-") }), fn(@String -> @String) effects(pure) { string_concat(@String.0, string_concat("=", option_unwrap_or(map_get(@Map<String, String>.0, @String.0), "?"))) }), ";")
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
    "Content-Length not a number": (b"Content-Length: x\r\n", None),
    "Content-Length with a sign": (b"Content-Length: +2\r\n", None),
    "two lengths": (b"Content-Length: 1\r\nContent-Length: 2\r\n", None),
}

#: The rows only `vera serve` answers so: `wasmtime serve` passes the bytes of
#: a Latin-1 value through, and gives a handler no `Host`.
NATIVE_ROWS: dict[str, tuple[bytes, str | None]] = {
    "value not UTF-8": (b"X-A: \xe9\r\n", None),
    "second Host": (b"Host: y\r\n", None),
}


def _raw(port: int, request: bytes, *, end: bool = False) -> tuple[int, str]:
    """The answer to *request*'s exact bytes (*end* closes the sending side)."""
    with socket.create_connection(("127.0.0.1", port), timeout=30) as sock:
        sock.sendall(request)
        if end:
            sock.shutdown(socket.SHUT_WR)
        response = http.client.HTTPResponse(sock)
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
    def test_the_server_world_answers_the_same_table(self, tmp_path: Path) -> None:
        from tests.test_wasi_target import _WasmtimeServe
        from vera.codegen.wasi import emit_wasi_component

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

    def test_every_byte_of_a_name_and_a_value(self) -> None:
        """The two alphabets, whole: RFC 9110 5.6.2's token, and 5.5's field
        content less the bytes that are not UTF-8 alone."""
        token = set(b"!#$%&'*+-.^_`|~0123456789"
                    b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")
        in_name, in_value = set(), set()
        for byte in range(256):
            for line, taken in ((b"x%cx: v\r\n", in_name), (b"x: v%cv\r\n", in_value)):
                try:
                    fields = request_headers([line % byte, b"\r\n"])
                except BadHeader:
                    continue
                taken.add(byte)
                name = f"x{chr(byte)}x".lower() if taken is in_name else "x"
                value = "v" if taken is in_name else f"v{chr(byte)}v"
                # A name's `:` ends it early, and leaves `x: v` as the value.
                if (taken, byte) != (in_name, ord(":")):
                    assert fields == {name: value}, byte
        assert in_name == token | {ord(":")}
        assert in_value == {9, *range(32, 127)}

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
