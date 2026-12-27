"""An output operation writes the String's bytes, on every host (#1731).

The class is every path that carries a program's output to a stream or to a
capture.  Spec §9.5.1 gives `IO.print` and `IO.stderr` one meaning: the
bytes written are the bytes the String holds.  A host that decodes them and
hands text to a text stream lets that stream's encoding and newline rule
choose the bytes: a Windows standard stream writes `\\r\\n` for each `\\n`.

The instrument crosses:

- **the operation**: `IO.print` and `IO.stderr`;
- **the text**: LF, CRLF, a lone CR, NUL, a character of two, three and four
  bytes, a byte-order mark, and 64 KiB in which characters and line endings
  fall across every 4096-byte write of the WASI adapter;
- **the path**: each host's capture (`ExecuteResult`, a trap's kept output,
  the `--json` envelope, the browser's getters), and each stream (the
  process's, through a real pipe; a text stream over bytes; a stream with no
  binary layer; the console of `vera serve`).

The text stream over bytes is opened with `newline="\\r\\n"`, and as Latin-1
where the test hands it over itself, so it shows on any machine what a
Windows stream does to text.  The oracle is Python's own UTF-8 encoding of
the text the program is written with.
"""

from __future__ import annotations

import contextlib
import dataclasses
import functools
import io
import json
import subprocess
import sys
import threading
import urllib.error
import urllib.request
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import TextIO

import pytest

from tests import pipeline
from tests.node_helpers import needs_node, run_harness
from vera.codegen import CompileResult
from vera.runtime.server import make_server
from vera.runtime.traps import WasmTrapError
from vera.runtime.wasi_host import execute_wasi_p2

pytestmark = pytest.mark.matrix(decides=[
    "vera/browser/runtime.mjs",
    "vera/cli.py",
    "vera/codegen/api.py",
    "vera/codegen/wasi.py",
    "vera/runtime/output.py",
    "vera/runtime/server.py",
    "vera/runtime/text.py",
    "vera/runtime/wasi_host.py",
])

#: Thirteen bytes, so 4096 falls at a different place in each copy.
_UNIT = "0é\r\n€\U0001f600\n"
_COPIES = 5042

#: Each text, with the Vera expression that makes it.
TEXTS: dict[str, tuple[str, str]] = {
    "lf": ("a\nb\n", r'"a\nb\n"'),
    "crlf": ("a\r\nb\r\n", r'"a\r\nb\r\n"'),
    "lone_cr": ("a\rb", r'"a\rb"'),
    "nul": ("a\0b", r'"a\0b"'),
    "two_byte": ("é", '"é"'),
    "three_byte": ("€", '"€"'),
    "four_byte": ("\U0001f600", '"\U0001f600"'),
    "byte_order_mark": ("\ufeffa", r'"\u{FEFF}a"'),
    "64_kib": (_UNIT * _COPIES,
               'string_repeat("0é\\r\\n€\U0001f600\\n", %d)' % _COPIES),
}

OPERATIONS = ("print", "stderr")

#: What a path delivered: standard output's bytes and standard error's.
Written = tuple[bytes, bytes]


def _program(expression: str, *, trap: bool = False) -> str:
    """`main` writes the text to both streams, and then breaks a
    precondition when *trap*."""
    last = "positive(0 - string_length(\"a\"))" if trap else "()"
    return f"""\
private fn positive(@Int -> @Unit)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{{
  ()
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  IO.print({expression});
  IO.stderr({expression});
  {last}
}}
"""


def _handler(expression: str, *, trap: bool = False) -> str:
    """The same as a `handle` function `vera serve` serves."""
    source = _program(expression, trap=trap)
    head, body = source.split("public fn main(@Unit -> @Unit)")
    body = body.replace("effects(<IO>)", "effects(<IO, HttpServer>)")
    if trap:
        body = body.replace("0 - string_length(\"a\"));", "")
        body = body.rstrip().removesuffix("}").rstrip() + ";\n"
    else:
        body = body.rstrip().removesuffix("}").rstrip().removesuffix("()")
    return (f"{head}public fn handle(@Request -> @Response)"
            f"{body}  Response(200, map_new(), \"ok\")\n}}\n")


@functools.lru_cache(maxsize=None)
def _compiled(source: str) -> CompileResult:
    compiled = pipeline.compile(source, file="output.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:5]
    assert compiled.result is not None
    return compiled.result


def _windows_stream() -> tuple[io.BytesIO, TextIO]:
    """A text stream whose newline rule and encoding would both change the
    bytes of text handed to it, over the bytes that reach it."""
    raw = io.BytesIO()
    return raw, io.TextIOWrapper(raw, encoding="latin-1", newline="\r\n")


@contextlib.contextmanager
def _streams(out: TextIO, err: TextIO) -> Iterator[None]:
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        yield


# =====================================================================
# The paths
# =====================================================================


def _native_capture(expression: str, _directory: Path) -> Written:
    ran = pipeline.run(_compiled(_program(expression)))
    assert ran.trap is None, ran.trap
    return ran.stdout.encode(), ran.stderr.encode()


def _native_stream(expression: str, _directory: Path) -> Written:
    (out_raw, out), (err_raw, err) = _windows_stream(), _windows_stream()
    with _streams(out, err):
        ran = pipeline.run(_compiled(_program(expression)), tee_stdout=True,
                           capture_stderr=False)
    assert ran.trap is None, ran.trap
    return out_raw.getvalue(), err_raw.getvalue()


def _native_text_only(expression: str, _directory: Path) -> Written:
    out, err = io.StringIO(newline=""), io.StringIO(newline="")
    with _streams(out, err):
        ran = pipeline.run(_compiled(_program(expression)), tee_stdout=True,
                           capture_stderr=False)
    assert ran.trap is None, ran.trap
    return out.getvalue().encode(), err.getvalue().encode()


def _native_trap(expression: str, _directory: Path) -> Written:
    trap = pipeline.run(_compiled(_program(expression, trap=True))).trap
    assert trap is not None and trap.kind == "contract_violation", trap
    return trap.stdout.encode(), trap.stderr.encode()


def _wasi_capture(expression: str, _directory: Path) -> Written:
    ran = execute_wasi_p2(_compiled(_program(expression)))
    return ran.stdout.encode(), ran.stderr.encode()


def _wasi_text_only(expression: str, _directory: Path) -> Written:
    out = io.StringIO(newline="")
    with contextlib.redirect_stdout(out):
        ran = execute_wasi_p2(_compiled(_program(expression)), tee_stdout=True)
    return out.getvalue().encode(), ran.stderr.encode()


def _wasi_trap(expression: str, _directory: Path) -> Written:
    with pytest.raises(WasmTrapError) as stopped:
        execute_wasi_p2(_compiled(_program(expression, trap=True)))
    assert stopped.value.kind == "contract_violation"
    return stopped.value.stdout.encode(), stopped.value.stderr.encode()


def _node(expression: str, directory: Path) -> Written:
    wasm = directory / "output.wasm"
    wasm.write_bytes(_compiled(_program(expression)).wasm_bytes)
    proc = run_harness(wasm)
    assert proc.returncode == 0, proc.stderr
    envelope = json.loads(proc.stdout)
    assert envelope["error"] is None, envelope
    return envelope["stdout"].encode(), envelope["stderr"].encode()


def _write(source: str, directory: Path) -> Path:
    path = directory / "output.vera"
    path.write_text(source, encoding="utf-8")
    return path


def _target(target: str) -> tuple[str, ...]:
    return () if target == "native" else ("--target", target)


def _without_closing_newline(written: bytes, expression: str) -> bytes:
    """`vera run` closes output that lacks a final newline with one."""
    text = next(t for t, e in TEXTS.values() if e == expression)
    if text.endswith("\n"):
        return written
    assert written.endswith(b"\n"), written[-20:]
    return written[:-1]


def _cli(target: str) -> Callable[[str, Path], Written]:
    def run(expression: str, directory: Path) -> Written:
        ran = pipeline.cli("run", *_target(target),
                           _write(_program(expression), directory), newline="\r\n")
        assert ran.returncode == 0, ran.stderr
        return (_without_closing_newline(ran.stdout_bytes, expression),
                _without_closing_newline(ran.stderr_bytes, expression))
    return run


def _cli_trap(expression: str, directory: Path) -> Written:
    """The program's output comes before the diagnostic on stderr."""
    ran = pipeline.cli("run", _write(_program(expression, trap=True), directory),
                       newline="\r\n")
    assert ran.returncode == 1
    program, marker, _ = ran.stderr_bytes.partition(b"[E800]")
    assert marker, ran.stderr
    return (_without_closing_newline(ran.stdout_bytes, expression),
            _without_closing_newline(program, expression))


def _json(target: str) -> Callable[[str, Path], Written]:
    def run(expression: str, directory: Path) -> Written:
        envelope = pipeline.cli(
            "run", "--json", *_target(target),
            _write(_program(expression), directory), newline="\r\n")
        found = json.loads(envelope.stdout_bytes)
        return found["stdout"].encode(), found["stderr"].encode()
    return run


def _piped(target: str) -> Callable[[str, Path], Written]:
    def run(expression: str, directory: Path) -> Written:
        proc = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", *_target(target),
             str(_write(_program(expression), directory))],
            stdin=subprocess.DEVNULL, capture_output=True, timeout=300, check=False)
        assert proc.returncode == 0, proc.stderr
        return (_without_closing_newline(proc.stdout, expression),
                _without_closing_newline(proc.stderr, expression))
    return run


def _served(trap: bool) -> Callable[[str, Path], Written]:
    def run(expression: str, _directory: Path) -> Written:
        (out_raw, out), (err_raw, err) = _windows_stream(), _windows_stream()
        server = make_server(_compiled(_handler(expression, trap=trap)),
                             host="127.0.0.1", port=0)
        with _streams(out, err):
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                url = f"http://127.0.0.1:{server.server_address[1]}/"
                try:
                    with urllib.request.urlopen(url, timeout=60) as answer:
                        status = answer.status
                except urllib.error.HTTPError as refused:
                    status = refused.code
                    refused.close()
            finally:
                # The loop is between requests once this returns, so the
                # request's console output has been written.
                server.shutdown()
                server.server_close()
                thread.join(60)
        assert status == (500 if trap else 200)
        # The access log follows the program's own stderr on that stream.
        err.flush()
        program, address, _ = err_raw.getvalue().partition(b"127.0.0.1 - ")
        assert address, err_raw.getvalue()[-200:]
        return out_raw.getvalue(), program
    return run


PATHS: dict[str, Callable[[str, Path], Written]] = {
    "native-capture": _native_capture,
    "native-stream": _native_stream,
    "native-text_only": _native_text_only,
    "native-trap": _native_trap,
    "native-cli": _cli("native"),
    "native-cli_trap": _cli_trap,
    "native-json": _json("native"),
    "native-pipe": _piped("native"),
    "serve": _served(trap=False),
    "serve-trap": _served(trap=True),
    "wasi-capture": _wasi_capture,
    "wasi-text_only": _wasi_text_only,
    "wasi-trap": _wasi_trap,
    "wasi-cli": _cli("wasi-p2"),
    "wasi-json": _json("wasi-p2"),
    "wasi-pipe": _piped("wasi-p2"),
    "node": _node,
}

#: What each path delivered for each text: the two operations share a run.
_DELIVERED: dict[tuple[str, str], Written] = {}


def _cells() -> list[object]:
    return [
        pytest.param(path, name, operation, id=f"{path}-{name}-{operation}",
                     marks=(needs_node,) if path == "node" else ())
        for path in PATHS for name in TEXTS for operation in OPERATIONS
    ]


@pytest.mark.parametrize(("path", "name", "operation"), _cells())
def test_the_bytes_written_are_the_strings_bytes(
    path: str, name: str, operation: str, tmp_path: Path,
) -> None:
    text, expression = TEXTS[name]
    key = (path, name)
    if key not in _DELIVERED:
        _DELIVERED[key] = PATHS[path](expression, tmp_path)
    delivered = _DELIVERED[key][OPERATIONS.index(operation)]
    # Compared before the assertion, so a 64 KiB difference is not printed.
    same = delivered == text.encode("utf-8")
    assert same, (len(delivered), delivered[:40])


# =====================================================================
# Pins, run by every pull request
# =====================================================================


@pytest.mark.parametrize("target", ("native", "wasi-p2"))
def test_repro_1731_a_windows_stream_adds_no_cr(target: str, tmp_path: Path) -> None:
    """`vera run` of `a\\n`, `é` on a stream that writes `\\r\\n` for a
    newline: the program's bytes, and a closing `\\n` where they lack one."""
    source = _write(_program(r'"a\né"'), tmp_path)
    ran = pipeline.cli("run", *_target(target), source, newline="\r\n")
    assert (ran.returncode, ran.stdout_bytes, ran.stderr_bytes) == (
        0, "a\né\n".encode(), "a\né\n".encode())


def test_repro_1731_a_returned_string_is_written_as_its_bytes(tmp_path: Path) -> None:
    """A `String` that `vera run` prints because the program printed nothing."""
    source = _write(
        "public fn main(@Unit -> @String)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        "{\n  \"a\\r\\nb\\n\"\n}\n", tmp_path)
    ran = pipeline.cli("run", source, newline="\r\n")
    assert (ran.returncode, ran.stdout_bytes) == (0, b"a\r\nb\n\n")


def test_repro_1731_the_text_layer_keeps_its_place() -> None:
    """Text the embedder wrote before and after the program's output stays
    before and after it, though the two reach the stream by two layers."""
    raw, stream = _windows_stream()
    with _streams(stream, io.StringIO()):
        print("before")
        pipeline.run(_compiled(_program(r'"mid\n"')), tee_stdout=True)
        print("after")
        stream.flush()
    assert raw.getvalue() == b"before\r\nmid\nafter\r\n"


class _Tee:
    """The usual hand-written tee: it writes to a log and to a stream, and
    lends every other attribute, `buffer` among them, from that stream."""

    def __init__(self, stream: TextIO) -> None:
        self.stream = stream
        self.log: list[str] = []

    def write(self, text: str) -> int:
        self.log.append(text)
        return self.stream.write(text)

    def __getattr__(self, name: str) -> object:
        return getattr(self.stream, name)


def test_repro_1731_a_wrapper_with_a_borrowed_buffer_is_text_only(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Writing to the borrowed `buffer` would pass the wrapper by, and its
    log would lose the output."""
    tee = _Tee(io.TextIOWrapper(io.BytesIO(), encoding="utf-8"))
    monkeypatch.setattr(sys, "stdout", tee)
    pipeline.run(_compiled(_program('"a€"')), tee_stdout=True)
    assert "".join(tee.log) == "a€"


class _ShortWrites(io.RawIOBase):
    """A raw binary layer that takes at most 1000 bytes a write, as an
    unbuffered (`python -u`) stream may."""

    def __init__(self) -> None:
        self.taken = bytearray()

    def writable(self) -> bool:
        return True

    def write(self, data: object) -> int:
        part = bytes(memoryview(data)[:1000])  # type: ignore[arg-type]
        self.taken += part
        return len(part)


def test_repro_1731_a_short_write_is_finished() -> None:
    raw = _ShortWrites()
    text, expression = TEXTS["64_kib"]
    with _streams(io.TextIOWrapper(raw, encoding="utf-8"), io.StringIO()):  # type: ignore[type-var]
        pipeline.run(_compiled(_program(expression)), tee_stdout=True)
    same = bytes(raw.taken) == text.encode()
    assert same, len(raw.taken)


def test_repro_589_a_corrupt_string_is_no_python_error() -> None:
    """A defect upstream can hand the host bytes that are not UTF-8, which
    no program can.  They reach the stream as they are, and the text a
    caller reads holds U+FFFD for each."""
    module = _compiled(_program('"qzq"'))
    corrupt = dataclasses.replace(
        module, wat=module.wat.replace("qzq", r"\ffz\c3"))
    assert corrupt.wat != module.wat
    raw, stream = _windows_stream()
    with _streams(stream, io.StringIO()):
        ran = pipeline.run(corrupt, tee_stdout=True)
    assert ran.trap is None, ran.trap
    assert raw.getvalue() == b"\xffz\xc3"
    assert (ran.stdout, ran.stderr) == ("\ufffdz\ufffd", "\ufffdz\ufffd")
