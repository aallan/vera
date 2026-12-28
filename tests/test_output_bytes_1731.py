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

A second matrix holds `LiveOutput` to handing over whole characters: a write
may end inside one, as the WASI adapter's 4096-byte writes do.  It crosses
characters of one to four bytes, and bytes that are not UTF-8, with every
split into two and three writes and with both kinds of stream.
"""

from __future__ import annotations

import contextlib
import dataclasses
import functools
import io
import itertools
import json
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import TextIO

import pytest

from tests import pipeline
from tests.node_helpers import (
    EXNREF_FLAG, HARNESS, needs_node, node_command, run_harness)
from vera.codegen import CompileResult
from vera.runtime.output import LiveOutput
from vera.runtime.server import make_server
from vera.runtime.text import safe_utf8_decode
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


def _program(expression: str, *, trap: bool = False, last: str = "()") -> str:
    """`main` writes the text to both streams, and then ends with *last*, or
    breaks a precondition when *trap*."""
    if trap:
        last = "positive(0 - string_length(\"a\"))"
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


class _TakesNothing(io.RawIOBase):
    """A raw binary layer that answers every write with *count*.  The third
    write fails the test, which would otherwise not end."""

    def __init__(self, count: int) -> None:
        self.count = count
        self.writes = 0

    def writable(self) -> bool:
        return True

    def write(self, data: object) -> int:
        self.writes += 1
        assert self.writes < 3, "written again after an impossible count"
        return self.count


@pytest.mark.parametrize("count", (0, -1, 4))
def test_repro_1731_an_impossible_count_is_an_error(count: int) -> None:
    """A stream given three bytes takes one, two or three of them."""
    raw = _TakesNothing(count)
    stream = io.TextIOWrapper(raw, encoding="utf-8")  # type: ignore[type-var]
    with pytest.raises(OSError, match=f"took {count} of the 3 bytes"):
        LiveOutput(lambda: stream).write(b"abc")
    assert raw.writes == 1


# =====================================================================
# A stream is handed whole characters
# =====================================================================


class _Device(io.RawIOBase):
    """A binary layer that keeps each write it receives apart."""

    def __init__(self) -> None:
        self.writes: list[bytes] = []

    def writable(self) -> bool:
        return True

    def write(self, data: object) -> int:
        self.writes.append(bytes(data))  # type: ignore[call-overload]
        return len(self.writes[-1])


def _device_stream() -> tuple[_Device, TextIO]:
    device = _Device()
    return device, io.TextIOWrapper(  # type: ignore[type-var]
        device, encoding="latin-1", newline="\r\n")


#: What is written: characters of one to four bytes, and bytes no `String`
#: holds, which only a defect upstream can hand the host (#589).
PIECES: dict[str, bytes] = {
    "one_byte": b"ab",
    "two_byte": "é".encode(),
    "three_byte": "€".encode(),
    "four_byte": "\U0001f600".encode(),
    "every_length": "aé€\U0001f600\n".encode(),
    "lone_lead": b"a\xe2",
    "lone_continuation": b"a\x80b",
    "lead_then_ascii": b"\xe2\x82ab",
    "unfinished_four": b"a\xf0\x9f\x98",
    "surrogate": b"\xed\xa0\x80",
}
ILL_FORMED = ("lone_lead", "lone_continuation", "lead_then_ascii",
              "unfinished_four", "surrogate")


def _splits(data: bytes) -> list[tuple[bytes, ...]]:
    """*data* as two writes and as three, cut at every offset."""
    places = range(len(data) + 1)
    return [(data[:i], data[i:]) for i in places] + [
        (data[:i], data[i:j], data[j:])
        for i, j in itertools.combinations_with_replacement(places, 2)]


def _whole_characters(text: str, given: int) -> bytes:
    """The characters of *text* whose last byte is among the first *given*
    bytes: counted a character at a time, by Python's encoder."""
    whole = b""
    for character in text:
        encoded = character.encode()
        if len(whole) + len(encoded) > given:
            break
        whole += encoded
    return whole


@pytest.mark.parametrize("name", PIECES)
def test_repro_1731_a_binary_layer_is_handed_whole_characters(name: str) -> None:
    data = PIECES[name]
    for writes in _splits(data):
        device, stream = _device_stream()
        live = LiveOutput(lambda stream=stream: stream)  # type: ignore[misc]
        given = 0
        for piece in writes:
            live.write(piece)
            given += len(piece)
            if name not in ILL_FORMED:
                for received in device.writes:
                    received.decode("utf-8")
                assert b"".join(device.writes) == _whole_characters(
                    data.decode(), given), writes
        live.finish()
        assert b"".join(device.writes) == data, writes


@pytest.mark.parametrize("name", PIECES)
def test_repro_1731_a_text_only_stream_is_handed_the_one_reading(name: str) -> None:
    data = PIECES[name]
    for writes in _splits(data):
        stream = io.StringIO(newline="")
        live = LiveOutput(lambda stream=stream: stream)  # type: ignore[misc]
        given = 0
        for piece in writes:
            live.write(piece)
            given += len(piece)
            if name not in ILL_FORMED:
                assert stream.getvalue().encode() == _whole_characters(
                    data.decode(), given), writes
        live.finish()
        assert stream.getvalue() == safe_utf8_decode(data), writes


def test_repro_1731_what_is_held_is_handed_over_once() -> None:
    device, stream = _device_stream()
    live = LiveOutput(lambda: stream)
    live.write(b"a\xc3")
    live.finish()
    live.finish()
    assert device.writes == [b"a", b"\xc3"]


def test_repro_1731_a_wasi_write_that_ends_inside_a_character() -> None:
    """The adapter's 4096-byte writes cut characters of the 64 KiB text in
    two; the stream's binary layer receives none of the halves."""
    text, expression = TEXTS["64_kib"]
    device, stream = _device_stream()
    with contextlib.redirect_stdout(stream):
        execute_wasi_p2(_compiled(_program(expression)), tee_stdout=True)
    halves = []
    for written in device.writes:
        try:
            written.decode("utf-8")
        except UnicodeDecodeError:
            halves.append(written[-4:])
    assert not halves, (len(halves), len(device.writes), halves[0])
    assert len(device.writes) > 1
    same = b"".join(device.writes) == text.encode()
    assert same


#: How a run ends, as the program's last expression.
ENDINGS = {
    "return": "()",
    "exit": "IO.exit(3)",
    "trap": 'positive(0 - string_length("a"))',
    "interrupt": "IO.sleep(1)",
}


def _half_written(ending: str) -> CompileResult:
    """A module that writes `zz` and the first byte of `é` to both streams.
    No program can: the String is spoilt in the compiled module."""
    module = _compiled(_program('"qzq"', last=ENDINGS[ending]))
    spoilt = dataclasses.replace(
        module, wat=module.wat.replace("qzq", r"zz\c3"))
    assert spoilt.wat != module.wat
    return spoilt


def _interrupted(_seconds: float) -> None:
    raise KeyboardInterrupt


@pytest.mark.parametrize("ending", ENDINGS)
def test_repro_1731_a_native_run_ends_with_nothing_held(
    ending: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = _half_written(ending)
    if ending == "interrupt":
        monkeypatch.setattr(time, "sleep", _interrupted)
    (out_raw, out), (err_raw, err) = _windows_stream(), _windows_stream()
    with _streams(out, err):
        ran = pipeline.run(module, tee_stdout=True, capture_stderr=False)
    assert (ran.trap is not None) == (ending == "trap"), ran.trap
    assert (out_raw.getvalue(), err_raw.getvalue()) == (b"zz\xc3", b"zz\xc3")

    out_text, err_text = io.StringIO(), io.StringIO()
    with _streams(out_text, err_text):
        ran = pipeline.run(module, tee_stdout=True, capture_stderr=False)
    assert ran.stdout == "zz\ufffd"
    assert (out_text.getvalue(), err_text.getvalue()) == (
        "zz\ufffd", "zz\ufffd")


@pytest.mark.parametrize("ending", ("return", "exit", "trap"))
def test_repro_1731_a_wasi_run_ends_with_nothing_held(ending: str) -> None:
    module = _half_written(ending)

    def run(stream: TextIO) -> str:
        with contextlib.redirect_stdout(stream):
            if ending != "trap":
                return execute_wasi_p2(module, tee_stdout=True).stdout
            with pytest.raises(WasmTrapError) as stopped:
                execute_wasi_p2(module, tee_stdout=True)
            return stopped.value.stdout

    raw, stream = _windows_stream()
    run(stream)
    assert raw.getvalue() == b"zz\xc3"
    text = io.StringIO()
    captured = run(text)
    assert (captured, text.getvalue()) == ("zz\ufffd", "zz\ufffd")


#: Runs a module on a copy of the browser runtime that exports its capture,
#: and prints the text captured and the number of pieces it was kept in.
_PIECES_KEPT = """\
import { readFileSync } from 'fs';
import { initFromBytes, call, getStdout, stdoutCapture } from './runtime.mjs';
await initFromBytes(readFileSync(process.argv[2]), {});
call('main');
const kept = stdoutCapture.chunks.length;
process.stdout.write(JSON.stringify([kept, getStdout()]));
"""


@needs_node
def test_repro_1731_the_browser_keeps_nothing_for_an_empty_write(
    tmp_path: Path,
) -> None:
    """The runtime exports only the text, which an empty piece does not
    change, so the copy under test exports the capture too."""
    runtime = HARNESS.with_name("runtime.mjs").read_text(encoding="utf-8")
    (tmp_path / "runtime.mjs").write_text(
        runtime + "\nexport { stdoutCapture };\n", encoding="utf-8")
    script = tmp_path / "kept.mjs"
    script.write_text(_PIECES_KEPT, encoding="utf-8")
    wasm = tmp_path / "output.wasm"
    wasm.write_bytes(_compiled(_program(
        '""', last='IO.print("a"); IO.print(""); IO.print("b")')).wasm_bytes)
    ran = subprocess.run(
        node_command(script, str(wasm), flags=(EXNREF_FLAG,)),
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert ran.returncode == 0, ran.stderr
    assert json.loads(ran.stdout) == [2, "ab"]
