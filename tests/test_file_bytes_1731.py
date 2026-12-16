"""`IO.read_file` and `IO.write_file` move a file's bytes on every host (#1731).

The class is a hand-written host operation that follows its host's rules
where the specification states one contract.  Its members here are the file
operations' handling of a file's bytes:

- the native host read in text mode, with universal newlines, so `\\r\\n`
  and a lone `\\r` came back as `\\n`, and wrote in text mode, so on Windows
  every `\\n` went to disk as `\\r\\n`;
- the native host wrote a `String` holding a byte that is not UTF-8 with
  that byte replaced by U+FFFD, where the WASI command world wrote the bytes
  as they are;
- the WASI command world read a file that is not UTF-8 as an `Ok` holding
  its bytes, where the native host gave an `Err`, in the text of Python's
  decoder.

Spec §9.5.1 states the one contract: neither operation translates a line
ending; `write_file` writes the string's bytes as they are; `read_file` is
`Err("invalid UTF-8 at byte N")` for a file that is not well-formed UTF-8,
by `bytes_to_string`'s table and with its message, and otherwise `Ok` of the
file's bytes, a byte-order mark included.

The instrument crosses each payload with the hosts that perform the file
operations, the native host and the WASI command world (the browser refuses
both, which `tests/test_bytes_1711.py` holds), and with three directions:

- **read**: the test writes the payload's bytes, and the program reads the
  file and prints its length and its bytes in Base64, or the `Err`;
- **write**: the program builds a `String` holding the payload's bytes and
  writes it, and the test reads the file's bytes;
- **round trip**: the program writes the payload and reads it back.

Each cell asserts the bytes on disk and the string or `Err` read back
against the payload itself, not only that the two hosts agree.  The
payloads are a CRLF file, a lone CR, LF alone (the control for Windows'
translation on write), a UTF-8 byte-order mark, a NUL byte, an empty file,
a megabyte of text with every line ending in it, and six that are not
UTF-8: a bad byte at the start, in the middle and at the end, one after a
four-byte character (so the offset is a byte's, not a character's), an
encoded surrogate, and a three-byte sequence the file ends inside.
"""

from __future__ import annotations

import base64
from pathlib import Path

import pytest

from tests import pipeline
from vera.codegen import CompileResult
from vera.runtime.wasi_host import execute_wasi_p2

# A class instrument (tests/matrix_sample.py): a pull request runs a sample
# of its cells, and all of them when it changes this file or a module that
# decides the file operations on a host that performs them.
pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/api.py",
    "vera/codegen/wasi.py",
    "vera/runtime/heap.py",
    "vera/runtime/wasi_host.py",
    "vera/wasm/calls_encoding.py",
])

#: The unit the megabyte payload repeats: an ASCII letter, a two-byte
#: character, and every line ending.
_UNIT = b"ab\xc3\xa9\r\n\r\n\n"
_REPEATS = (1 << 20) // len(_UNIT) + 1

#: The payloads, by name.
PAYLOADS: dict[str, bytes] = {
    "crlf": b"a\r\nb\r\n",
    "lone_cr": b"a\rb\r",
    "lf": b"a\nb\n",
    "bom": b"\xef\xbb\xbfhi\r\n",
    "nul": b"a\x00b\r\n",
    "empty": b"",
    "megabyte": _UNIT * _REPEATS,
    "bad_start": b"\xffAB",
    "non_utf8": b"A\xffB\r\n",
    "bad_end": b"AB\xff",
    "bad_after_emoji": b"\xf0\x9f\x98\x80\xffz",
    "surrogate": b"a\xed\xa0\x80b",
    "truncated_end": b"AB\xe2\x82",
}

#: The payloads that are not well-formed UTF-8, each with the offset of the
#: first byte of its first sequence that is not well formed: the `N` of
#: `invalid UTF-8 at byte N`.  Written out, not computed by a decoder, so
#: the oracle is not the native host's own.
BAD_AT: dict[str, int] = {
    "bad_start": 0,
    "non_utf8": 1,
    "bad_end": 2,
    "bad_after_emoji": 4,
    "surrogate": 1,
    "truncated_end": 2,
}

TARGETS = ("native", "wasi-p2")
DIRECTIONS = ("read", "write", "round_trip")


def _string_of(payload: bytes) -> str:
    """A Vera expression of type `String` holding *payload*'s bytes: its
    Base64 decoded, repeated for the megabyte so the source stays small."""
    if payload == PAYLOADS["megabyte"]:
        unit = base64.b64encode(_UNIT).decode("ascii")
        return f'string_repeat(decoded("{unit}"), {_REPEATS})'
    return f'decoded("{base64.b64encode(payload).decode("ascii")}")'


_HELPERS = """\
private fn decoded(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match base64_decode(@String.0) {
    Ok(@String) -> @String.0,
    Err(@String) -> string_concat("bad base64 ", @String.0)
  }
}

private fn shown(@Result<String, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_concat(string_concat(
      string_concat("ok ", nat_to_string(string_length(@String.0))), " "),
      base64_encode(@String.0)),
    Err(@String) -> string_concat("err ", @String.0)
  }
}

private fn written(@Result<Unit, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<Unit, String>.0 {
    Ok(_) -> "written",
    Err(@String) -> string_concat("write err ", @String.0)
  }
}

"""


def _program(direction: str, payload: bytes) -> str:
    if direction == "read":
        body = 'IO.print(shown(IO.read_file("in.bin")))'
    elif direction == "write":
        body = f'IO.print(written(IO.write_file("out.bin", {_string_of(payload)})))'
    else:
        body = (
            f'IO.print(written(IO.write_file("out.bin", {_string_of(payload)})));\n'
            '  IO.print("\\n");\n'
            '  IO.print(shown(IO.read_file("out.bin")))')
    return _HELPERS + f"""\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  {body}
}}
"""


def _read_back(name: str) -> str:
    """What `shown` prints for `IO.read_file` of the payload *name*: an `Ok`
    holding its bytes, or the `Err` naming its first bad byte."""
    if name in BAD_AT:
        return f"err invalid UTF-8 at byte {BAD_AT[name]}"
    payload = PAYLOADS[name]
    return f"ok {len(payload)} {base64.b64encode(payload).decode('ascii')}"


def _expected(direction: str, name: str) -> str:
    if direction == "read":
        return _read_back(name)
    if direction == "write":
        return "written"
    return f"written\n{_read_back(name)}"


def _compile(source: str, name: str) -> CompileResult:
    compiled = pipeline.compile(source, file=f"{name}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:5]
    assert compiled.result is not None
    return compiled.result


def _stdout(result: CompileResult, target: str) -> str:
    """What `main` prints on *target*, run from the working directory the
    caller set (the WASI component's preopened directory is `.`)."""
    if target == "native":
        ran = pipeline.run(result, budget_s=600)
        assert ran.trap is None, ran.trap
        return ran.stdout
    assert target == "wasi-p2"
    return execute_wasi_p2(result).stdout


def _run(direction: str, payload: bytes, target: str,
         directory: Path) -> tuple[str, bytes | None]:
    """Run the *direction* program for *payload* on *target* in
    *directory*: what it prints, and the bytes of the file it wrote."""
    if direction == "read":
        (directory / "in.bin").write_bytes(payload)
    result = _compile(_program(direction, payload), f"file_{direction}")
    out = _stdout(result, target)
    written = directory / "out.bin"
    return out, (written.read_bytes() if written.exists() else None)


def _cells() -> list[object]:
    return [pytest.param(name, direction, target,
                         id=f"{name}-{direction}-{target}")
            for name in PAYLOADS
            for direction in DIRECTIONS
            for target in TARGETS]


@pytest.mark.parametrize(("name", "direction", "target"), _cells())
def test_the_file_holds_the_string_s_bytes(
    name: str, direction: str, target: str,
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The payload's bytes, unchanged, on disk; read back as the string
    holding them, or for a payload that is not UTF-8 as the `Err` naming
    its first bad byte; on each host that performs the file operations."""
    payload = PAYLOADS[name]
    monkeypatch.chdir(tmp_path)
    out, on_disk = _run(direction, payload, target, tmp_path)
    assert out == _expected(direction, name)
    if direction != "read":
        assert on_disk == payload


# =====================================================================
# The same table as bytes_to_string
# =====================================================================

_SAME_TABLE = _HELPERS + """\
private fn shown_bytes(@Result<Array<Byte>, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<Array<Byte>, String>.0 {
    Ok(@Array<Byte>) -> shown(bytes_to_string(@Array<Byte>.0)),
    Err(@String) -> string_concat("bytes err ", @String.0)
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(shown(IO.read_file("in.bin")));
  IO.print("\\n");
  IO.print(shown_bytes(IO.read_bytes("in.bin")))
}
"""


@pytest.mark.parametrize("target", TARGETS)
@pytest.mark.parametrize("name", sorted(BAD_AT))
def test_read_file_refuses_what_bytes_to_string_refuses(
    name: str, target: str,
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`IO.read_file` of a file that is not UTF-8 gives the `Err` that
    `bytes_to_string` gives for the file's bytes, on each host."""
    (tmp_path / "in.bin").write_bytes(PAYLOADS[name])
    monkeypatch.chdir(tmp_path)
    out = _stdout(_compile(_SAME_TABLE, "same_table"), target)
    assert out == f"{_read_back(name)}\n{_read_back(name)}"


# =====================================================================
# The issue's program
# =====================================================================

_REPRO = """\
private fn length_of(@Result<String, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> nat_to_string(string_length(@String.0)),
    Err(@String) -> string_concat("err ", @String.0)
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Result<Unit, String> = IO.write_file("crlf.txt", "a\\r\\nb\\r\\n");
  IO.print(string_concat("crlf ", length_of(IO.read_file("crlf.txt"))));
  let @String = match base64_decode("Qf9C") {
    Ok(@String) -> @String.0,
    Err(@String) -> @String.0
  };
  let @Result<Unit, String> = IO.write_file("bin.dat", @String.0);
  IO.print(string_concat(" bin ", length_of(IO.read_file("bin.dat"))));
  IO.print("\\n")
}
"""


def test_repro_1731_crlf_reads_back_as_written(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The issue's program, its CRLF half: six bytes written natively are
    six bytes on disk and six read back, as under WASI."""
    monkeypatch.chdir(tmp_path)
    out = _stdout(_compile(_REPRO, "repro_1731"), "native")
    assert out.startswith("crlf 6 ")
    assert (tmp_path / "crlf.txt").read_bytes() == b"a\r\nb\r\n"


@pytest.mark.parametrize("target", TARGETS)
def test_repro_1731_the_issue_s_program(
    target: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The issue's program whole, on each host: the three bytes `A`, `FF`,
    `B` reach the disk as they are, and reading them back is the `Err`
    naming the byte at offset 1."""
    monkeypatch.chdir(tmp_path)
    out = _stdout(_compile(_REPRO, "repro_1731"), target)
    assert out == "crlf 6 bin err invalid UTF-8 at byte 1\n"
    assert (tmp_path / "crlf.txt").read_bytes() == b"a\r\nb\r\n"
    assert (tmp_path / "bin.dat").read_bytes() == b"A\xffB"
