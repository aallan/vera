"""#305 — the ``vera serve`` HTTP driver.

Serves a compiled program's ``handle(Request -> Response)`` function
over HTTP with **instance-per-request isolation**: each request runs a
fresh ``execute()`` (fresh Store, fresh host state — WASI.md check 9
measured instantiation at ~0.02 ms, so isolation is effectively free).
The accept loop lives HERE, in the host — handlers are total,
termination-checked functions and need no ``Diverge``.

Request handling is sequential (v1, per the #305 plan): stdlib
``http.server.HTTPServer`` on a single thread.  A handler trap —
including a runtime contract violation — maps to a 500 whose JSON body
carries the trap diagnostic (``trap_kind``, message, frames), the same
envelope shape ``vera run --json`` uses.  Handler ``IO.print`` output
is forwarded to the server console, as its bytes
(``vera/runtime/output.py``).

A request is read here, by ``read_request``, and not by the standard library:
its email parser notes a malformed header line as a defect and drops it with
every line after it.  This module reads the wire, and no more: the lines, the
framing and the limits.  What a handler is given of the bytes, and what of its
response can be written, is the compiled module's answer, from the library's
``vera_request`` and ``vera_response`` (``vera/library/serve.vera``), which a
wasi:http component calls too.
"""

from __future__ import annotations

import http.server
import io
import json
import re
import sys

from vera.codegen.api import CompileResult, HttpRequestData, execute
from vera.runtime.output import write_output
from vera.runtime.traps import WasmTrapError


def _is_prelude_adt(result: CompileResult, actual: str | None, want: str) -> bool:
    """Is *actual* the PRELUDE's ``want``, and not merely spelled like it?

    Two facts, both required (#1442).  The name must match, and the
    prelude injection must be the thing that supplied it: an entry file
    may declare its own ``data Request``, which shadows the prelude's
    (spec 8.4.1) and takes over the single ``adt_layouts`` slot for that
    name, leaving a program whose Vera signature reads ``@Request ->
    @Response`` while neither type is the one the host marshals.
    Per-owner ADT identity is what makes the second question meaningful:
    a type is identified by who declared it, not by how it is spelled.
    """
    return actual == want and want in result.prelude_injected_adts


def validate_handler(
    result: CompileResult, *, context: str = "vera serve",
) -> None:
    """Fail loudly unless the program has a servable handler.

    The contract: a public ``handle`` export taking exactly the prelude
    ``Request`` and returning the prelude ``Response``.

    Checked against the VERA types (``fn_adt_signatures``), because the
    lowered ABI cannot express the contract and neither can the layout
    map (#1442).  This guard used to ask two proxy questions — are
    ``Request`` and ``Response`` in ``adt_layouts``, and does ``handle``
    lower to ``["i32"]`` — and a program can satisfy both while
    ``handle`` has nothing to do with either type:

    - the prelude injects the ADTs when the PROGRAM mentions them, so
      any other function in the file supplies the layouts; and
    - ``i32`` is the lowered shape of ``Bool``, of every heap ADT and of
      every boxed value, so the ABI cannot tell a ``Request`` pointer
      from anything else that is pointer-shaped.

    A ``handle(@Bool -> @Bool)`` beside a ``keep(@Request -> @Response)``
    passed both, and then ``make_server`` marshalled an
    ``HttpRequestData`` into guest memory, handed the pointer to a
    ``Bool`` parameter, and decoded whatever came back as a ``Response``
    — reading a garbage headers pointer past the end of linear memory
    into wasmtime's guard page, which is a ``SIGBUS`` in the host
    process rather than a guest trap.

    Shared between this #305 host driver and the wasi-p2 server-world
    emitter (``vera/codegen/wasi.py``) so the two serving surfaces
    cannot drift; ``context`` prefixes the diagnostics with the surface
    that rejected the program.
    """
    if "handle" not in result.exports:
        raise ValueError(
            f"{context}: the program must export a public "
            "'handle' function (public fn handle(@Request -> @Response) "
            "effects(<HttpServer>))"
        )
    if "handle" not in result.fn_adt_signatures:
        # `handle` is in `exports`, so codegen compiled it, but no
        # declaration of that name was walked.  That is a compiler
        # invariant violation rather than anything the program did, and
        # reporting it through the parameter-count branch below would
        # blame the user for "0 parameter(s)".  Refusing is still the
        # right outcome — the guard fails closed — but it has to say
        # what it actually observed.
        raise ValueError(
            f"{context}: internal error — 'handle' is exported but has "
            "no recorded Vera signature, so it cannot be checked against "
            "@Request / @Response; please report this with the program"
        )
    params, ret = result.fn_adt_signatures["handle"]
    wrong = []
    if len(params) != 1:
        wrong.append(
            f"it takes {len(params)} parameter(s), not exactly one @Request"
        )
    elif not _is_prelude_adt(result, params[0], "Request"):
        wrong.append(_explain("its parameter is", params[0], "Request"))
    if not _is_prelude_adt(result, ret, "Response"):
        wrong.append(_explain("it returns", ret, "Response"))
    if wrong:
        raise ValueError(
            f"{context}: 'handle' must take exactly one @Request "
            "parameter and return @Response — " + "; ".join(wrong)
        )


def _explain(position: str, actual: str | None, want: str) -> str:
    """One clause saying how a handler position is wrong.

    Three ways, because the REMEDY differs in each and a diagnostic's
    job is to name the fix:

    - not a data type at all (a primitive, String, Array, ...) — the
      signature is simply something else;
    - a different data type — likewise a signature to change, and
      naming it saves the reader guessing which position is meant;
    - the RIGHT name, declared by this program — a shadowing to delete,
      which no message mentioning only ``@Request`` could convey, since
      the program plainly does say ``@Request``.

    Each clause is complete on its own: the caller joins them, and does
    not append a shared "not the prelude @X" tail, which turned the
    first case into the double negative "is not a data type, not the
    prelude @Request".
    """
    if actual is None:
        return f"{position} not a data type, so it cannot be @{want}"
    if actual == want:
        return (
            f"{position} this program's own @{actual}, which shadows the "
            "prelude's"
        )
    return f"{position} @{actual}, not the prelude @{want}"


def _validate_handler(result: CompileResult) -> None:
    """#305 driver entry — ``validate_handler`` with the serve context."""
    validate_handler(result, context="vera serve")


#: The most bytes of a request body the driver reads: more is a 413.
MAX_BODY_BYTES = 64 * 1024 * 1024


class BadRequest(ValueError):
    """A request that cannot reach the handler as sent, and its answer."""

    def __init__(self, reason: str, status: int = 400) -> None:
        super().__init__(reason)
        self.status = status


#: Method, target and version with one space between them (RFC 9112 section
#: 3).  The standard library has read the version, or found there is none.
#: What bytes a method or a target may hold is `vera_request`'s rule.
_REQUEST_LINE = re.compile(rb"([^ ]+) ([^ ]+)(?: HTTP/[0-9.]+)?", re.DOTALL)
_HEX_DIGITS = b"0123456789abcdefABCDEF"


def _without_line_end(line: bytes) -> bytes:
    return line.removesuffix(b"\n").removesuffix(b"\r")


def request_headers(lines: list[bytes]) -> list[tuple[bytes, bytes]]:
    """The name and value of each header field, from a header section's lines
    as received.

    The framing alone: a line that is not a name, a colon and a value is a
    ``BadRequest``, and so is a second ``Host``.  What bytes a name and a
    value may hold is ``vera_request``'s rule.  Whitespace in a name is
    refused here because the module comes too late for it: the body is
    framed by the names this returns, so a ``Transfer-Encoding`` with a
    space before its colon would be passed over, and a trailer section is
    dropped without reaching the module.  *lines* keep their line ends, a bare LF counting
    as one (RFC 9112 section 2.2), and finish with the empty line.
    """
    fields: list[tuple[bytes, bytes]] = []
    for number, line in enumerate(lines, start=1):
        where = f"header line {number}"
        if not line.endswith(b"\n"):
            break
        text = _without_line_end(line)
        if not text:
            return fields
        if text[0] in b" \t":
            raise BadRequest(
                f"{where} starts with whitespace: a value cannot be folded "
                "over lines (RFC 9112 section 5.2)")
        name_bytes, colon, value_bytes = text.partition(b":")
        if not colon or b" " in name_bytes or b"\t" in name_bytes:
            raise BadRequest(
                f"{where} is not a name, a colon and a value, with no "
                "whitespace in the name (RFC 9112 section 5.1)")
        value_bytes = value_bytes.strip(b" \t")  # RFC 9112 section 5.1
        if name_bytes.lower() == b"host" and _values(fields, b"host"):
            raise BadRequest(f"{where} is a second Host (RFC 9112 section 3.2)")
        fields.append((name_bytes, value_bytes))
    raise BadRequest(
        "the header section ends before its empty line (RFC 9112 section 8)")


def _values(fields: list[tuple[bytes, bytes]], name: bytes) -> list[bytes]:
    """The values of each field called *name*, in lower case, in order."""
    return [value for field, value in fields if field.lower() == name]


def _exactly(stream: io.BufferedIOBase, size: int) -> bytes:
    data = stream.read(size)
    if len(data) < size:
        raise BadRequest("the body ends before its length (RFC 9112 section 8)")
    return data


def _within_limit(size: int) -> int:
    if size > MAX_BODY_BYTES:
        raise BadRequest(f"the body is over {MAX_BODY_BYTES} bytes", 413)
    return size


def _chunk_size(line: bytes) -> int | None:
    """The size a chunk's size line states, and ``None`` for a line that is
    not one (RFC 9112 section 7.1): hexadecimal digits, spaces or tabs, an
    extension from a `;` that the server does not read, then CR LF.  It is
    read by hand, in one pass over the line."""
    if not line.endswith(b"\r\n"):
        return None
    stated, _, extension = line[:-2].partition(b";")
    digits = stated.rstrip(b" \t")
    if not digits or digits.strip(_HEX_DIGITS):
        return None
    if b"\r" in extension or b"\n" in extension:
        return None
    return int(digits, 16)


def _chunked_body(stream: io.BufferedIOBase) -> bytes:
    """A chunked body, decoded (RFC 9112 section 7.1).  Its trailer section is
    read as a header section is, and dropped (section 7.1.2)."""
    body = bytearray()
    while True:
        size = _chunk_size(stream.readline(4096))
        if size is None:
            raise BadRequest(
                "a chunk's size line is not hexadecimal digits and CR LF "
                "(RFC 9112 section 7.1)")
        if size == 0:
            break
        _within_limit(len(body) + size)
        body += _exactly(stream, size)
        if _exactly(stream, 2) != b"\r\n":
            raise BadRequest(
                "a chunk is not the length its size says (RFC 9112 section 7.1)")
    trailer: list[bytes] = []
    while len(trailer) < 100 and (not trailer or _without_line_end(trailer[-1])):
        trailer.append(stream.readline(65536))
    request_headers(trailer)
    return bytes(body)


def _request_body(
    fields: list[tuple[bytes, bytes]], version: str, stream: io.BufferedIOBase,
) -> bytes:
    """The body's bytes, by the framing *fields* give (RFC 9112 section 6)."""
    codings = [value.lower() for value in _values(fields, b"transfer-encoding")]
    lengths = _values(fields, b"content-length")
    if codings:
        if lengths or version in _WITHOUT_HOST:
            raise BadRequest(
                "Transfer-Encoding stands beside a Content-Length or in "
                f"{version} (RFC 9112 section 6.1)")
        if codings == [b"chunked"]:
            return _chunked_body(stream)
        if codings[-1].split(b",")[-1].strip(b" \t") == b"chunked":
            raise BadRequest(
                "the one transfer coding read is chunked (RFC 9112 section "
                "6.1)", 501)
        raise BadRequest(
            "Transfer-Encoding does not end in chunked (RFC 9112 section 6.3)")
    if not lengths:
        return b""
    if len(lengths) > 1 or not re.fullmatch(rb"[0-9]+", lengths[0]):
        raise BadRequest(
            "Content-Length is not one decimal number (RFC 9112 section 6.3)")
    digits = lengths[0].lstrip(b"0") or b"0"
    # `int` refuses a numeral of thousands of digits, which is over the limit.
    return _exactly(stream, _within_limit(
        int(digits) if len(digits) < 20 else MAX_BODY_BYTES + 1))


#: The versions that need no `Host` and have no transfer codings.
_WITHOUT_HOST = ("HTTP/0.9", "HTTP/1.0")


def read_request(
    request_line: bytes, version: str, header_lines: list[bytes],
    stream: io.BufferedIOBase,
) -> HttpRequestData:
    """What the socket gave, read into a request's parts, or ``BadRequest``
    with the answer to give: the request line, the header lines, and the
    body by its framing."""
    line = _REQUEST_LINE.fullmatch(_without_line_end(request_line))
    if line is None:
        raise BadRequest(
            "the request line is not a method, a target and a version with "
            "one space between them (RFC 9112 section 3)")
    fields = request_headers(header_lines)
    if version not in _WITHOUT_HOST and not _values(fields, b"host"):
        raise BadRequest("there is no Host (RFC 9112 section 3.2)")
    return HttpRequestData(
        method=line[1], path=line[2], fields=fields,
        body=_request_body(fields, version, stream))


class _LineRecorder(io.BufferedIOBase):
    """Reads lines from *stream* and keeps each one."""

    def __init__(self, stream: io.BufferedIOBase) -> None:
        self._stream = stream
        self.lines: list[bytes] = []

    def readline(self, size: int | None = -1, /) -> bytes:
        line = self._stream.readline(size)
        self.lines.append(line)
        return line


def make_server(
    result: CompileResult,
    host: str = "127.0.0.1",
    port: int = 8000,
    env_vars: dict[str, str] | None = None,
) -> http.server.HTTPServer:
    """Bind an HTTP server that serves ``result``'s handler.

    Returns the bound (not yet running) server; callers drive it with
    ``serve_forever()`` and stop it with ``shutdown()``.  ``port=0``
    binds an ephemeral port (tests read ``server_address[1]``).
    """
    _validate_handler(result)

    class _Handler(http.server.BaseHTTPRequestHandler):
        raw_requestline: bytes
        _header_lines: list[bytes]

        def parse_request(self) -> bool:
            # The standard library reads the request line and the header
            # section's lines, within its limits; what they say is
            # `read_request`'s answer, never `self.headers` or `self.path`.
            stream = self.rfile
            recorder = _LineRecorder(stream)
            self.rfile = recorder
            try:
                return super().parse_request()
            finally:
                self.rfile = stream
                self._header_lines = recorder.lines

        # One fresh execute() per request — perfect isolation.
        def _serve(self) -> None:
            try:
                request = read_request(
                    self.raw_requestline, self.request_version,
                    self._header_lines, self.rfile)
            except BadRequest as exc:
                self.send_error(exc.status, explain=str(exc))
                return
            try:
                # The module refuses what a handler cannot be given, and what
                # of its response cannot be written.
                er = execute(
                    result, fn_name="handle", http_request=request,
                    env_vars=env_vars,
                )
            except WasmTrapError as trap:
                # Contract violation, runtime trap, or a host import
                # that raised (#1302 routes those here too, as
                # ``kind="host_error"``) → 500 with the diagnostic; the
                # connection is always answered.  Before #1302 a host
                # callback's exception escaped this handler entirely and
                # the request went unanswered.
                self._fail(str(trap), trap.kind,
                           [f.to_dict() for f in trap.frames])
                if trap.stdout:
                    write_output(sys.stdout, trap.stdout.encode("utf-8"))
                return
            if er.stdout:
                write_output(sys.stdout, er.stdout.encode("utf-8"))
            if er.http_bad_request is not None:
                self.send_error(400, explain=er.http_bad_request)
                return
            if er.http_bad_response is not None:
                self._fail(er.http_bad_response, "bad_response", [])
                return
            resp = er.http_response
            assert resp is not None  # noqa: S101 — set for http_request calls
            from typing import cast
            status = cast("int", resp["status"])
            headers = cast("dict[str, str]", resp["headers"])
            body_out = cast("str", resp["body"])
            self._respond(status, headers, body_out)

        def _fail(
            self, error: str, kind: str, frames: list[dict[str, object]],
        ) -> None:
            payload = json.dumps(
                {"error": error, "trap_kind": kind, "frames": frames},
                allow_nan=False)
            self._respond(500, {"content-type": "application/json"}, payload)

        def _respond(
            self, status: int, headers: dict[str, str], body: str,
        ) -> None:
            data = body.encode("utf-8")
            self.send_response(status)
            for k, v in headers.items():
                # `send_header` writes Latin-1; a String is UTF-8, and so
                # are the request's values.
                self.send_header(k, v.encode("utf-8").decode("latin-1"))
            # A 204 has no Content-Length, and a 304's is the length a 200
            # would have, which the handler alone knows (RFC 9110 section 8.6).
            if status not in (204, 304) and not any(
                k.lower() == "content-length" for k in headers
            ):
                self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            if self.command != "HEAD":  # RFC 9110 section 9.3.2
                self.wfile.write(data)

        # Same handler for every method the stdlib dispatches by name.
        do_GET = _serve
        do_POST = _serve
        do_PUT = _serve
        do_DELETE = _serve
        do_PATCH = _serve
        do_HEAD = _serve

        def log_message(self, fmt: str, *args: object) -> None:
            # One concise access-log line to the server console.
            sys.stderr.write(
                f"{self.address_string()} - {fmt % args}\n"
            )

    return http.server.HTTPServer((host, port), _Handler)
