"""`IO.read_file` and `IO.write_file` move a file's bytes on every host (#1731).

The class is a hand-written host operation that follows its host's rules
where the specification states one contract.  Its member here is the
native host's file text: it read in text mode, with universal newlines, so
`\\r\\n` and a lone `\\r` came back as `\\n`, and it wrote in text mode, so on
Windows every `\\n` went to disk as `\\r\\n`.  The WASI command world's
adapters move the bytes as they are (spec §13.4), and the native host now
does the same: it reads and writes the file in binary mode, and neither
operation translates a line ending on any platform (spec §9.5.1).

The instrument crosses each payload with the hosts that perform the file
operations, the native host and the WASI command world (the browser refuses
both, which `tests/test_bytes_1711.py` holds), and with three directions:

- **read**: the test writes the payload's bytes, and the program reads the
  file and prints its length and its bytes in Base64;
- **write**: the program builds a `String` holding the payload's bytes and
  writes it, and the test reads the file's bytes;
- **round trip**: the program writes the payload and reads it back.

Each cell asserts the bytes on disk or the string read back against the
payload itself, not only that the two hosts agree.  The payloads are a CRLF
file, a lone CR, LF alone (the control for Windows' translation on write), a
UTF-8 byte-order mark, a NUL byte, an empty file, a megabyte of text with
every line ending in it, and a payload that is not UTF-8.

The last is a product that is not a settled cell.  What `IO.read_file`
returns for a file that is not UTF-8, and what `IO.write_file` writes for a
`String` holding bytes outside UTF-8 (`base64_decode` returns one), is not
stated by spec §9.5.1, and the hosts differ today: the native host reads such
a file as an `Err` and writes the string with each byte that does not decode
replaced by U+FFFD, and the WASI component reads and writes the bytes as they
are.  Those cells assert that the hosts agree and are strict `xfail`s, so the
answer, when the specification gives it, turns them green.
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
])

#: The unit the megabyte payload repeats: an ASCII letter, a two-byte
#: character, and every line ending.
_UNIT = b"ab\xc3\xa9\r\n\r\n\n"
_REPEATS = (1 << 20) // len(_UNIT) + 1

#: The payloads, by name.  Each holds well-formed UTF-8 bar `non_utf8`.
PAYLOADS: dict[str, bytes] = {
    "crlf": b"a\r\nb\r\n",
    "lone_cr": b"a\rb\r",
    "lf": b"a\nb\n",
    "bom": b"\xef\xbb\xbfhi\r\n",
    "nul": b"a\x00b\r\n",
    "empty": b"",
    "megabyte": _UNIT * _REPEATS,
    "non_utf8": b"A\xffB\r\n",
}

#: Payloads whose cells wait on the language question the module docstring
#: names.
_OPEN = frozenset({"non_utf8"})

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
    Err(@String) -> "err"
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


def _shown(payload: bytes) -> str:
    """What `shown` prints for an `Ok` holding *payload*."""
    return f"ok {len(payload)} {base64.b64encode(payload).decode('ascii')}"


def _expected(direction: str, payload: bytes) -> str:
    if direction == "read":
        return _shown(payload)
    if direction == "write":
        return "written"
    return f"written\n{_shown(payload)}"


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
            for name in PAYLOADS if name not in _OPEN
            for direction in DIRECTIONS
            for target in TARGETS]


@pytest.mark.parametrize(("name", "direction", "target"), _cells())
def test_the_file_holds_the_string_s_bytes(
    name: str, direction: str, target: str,
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The payload's bytes, unchanged, on disk and in the string read back,
    on each host that performs the file operations."""
    payload = PAYLOADS[name]
    monkeypatch.chdir(tmp_path)
    out, on_disk = _run(direction, payload, target, tmp_path)
    assert out == _expected(direction, payload)
    if direction != "read":
        assert on_disk == payload


_OPEN_REASON = (
    "spec §9.5.1 does not say what IO.read_file returns for a file that is"
    " not UTF-8, or what IO.write_file writes for a String that is not"
    " UTF-8 (#1731)")


@pytest.mark.xfail(strict=True, reason=_OPEN_REASON)
@pytest.mark.parametrize("direction", DIRECTIONS)
@pytest.mark.parametrize("name", sorted(_OPEN))
def test_the_hosts_agree_on_bytes_outside_utf8(
    name: str, direction: str,
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """What each host prints and leaves on disk for a payload that is not
    UTF-8.  No answer is asserted, only that the hosts give the same one:
    the specification does not yet say which it is."""
    payload = PAYLOADS[name]
    seen = []
    for target in TARGETS:
        directory = tmp_path / target
        directory.mkdir()
        monkeypatch.chdir(directory)
        seen.append(_run(direction, payload, target, directory))
    assert seen[0] == seen[1]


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


@pytest.mark.xfail(strict=True, reason=_OPEN_REASON)
def test_repro_1731_the_hosts_agree_on_the_issue_s_program(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The issue's program whole: the two hosts print the same line."""
    result = _compile(_REPRO, "repro_1731")
    printed = []
    for target in TARGETS:
        directory = tmp_path / target
        directory.mkdir()
        monkeypatch.chdir(directory)
        printed.append(_stdout(result, target))
    assert printed[0] == printed[1]
