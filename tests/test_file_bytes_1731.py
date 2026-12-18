"""What `String` some bytes make is decided in the module, not by a host (#1731).

The class is a host deciding what text some bytes are: a host's
implementation of an effect operation that carries text decodes, encodes,
translates line endings or replaces bytes by its own rules, so the hosts
can disagree about what `String` the same bytes make.  Spec §9.5.1 now
defines `IO.read_file` and `IO.write_file` in the standard library over
the byte operations (`vera/library/io.vera`, spec §9.1.2):
`IO.read_file(p)` is `bytes_to_string` of `IO.read_bytes(p)`, and
`IO.write_file(p, s)` is `IO.write_bytes(p, string_to_bytes(s))`, so the
one decision is `bytes_to_string`'s inline code, the same module on every
host.  The hosts' own `read_file` and `write_file` bodies are deleted.

The instrument crosses each text-carrying operation the module defines
with every kind of byte content and with each host:

- **read**: the test writes the content, and the program reads it with
  `IO.read_file` and prints the `Ok` string's bytes in Base64, or the `Err`;
- **write**: the program builds a `String` holding the content's bytes
  (with `base64_decode`) and writes it with `IO.write_file`, and the test
  reads the file's bytes;
- **round trip**: the program writes the content and reads it back.

A `String` is well-formed UTF-8 and no pure built-in makes one that is not
(#509, spec section 2.2), so the write and round-trip cells run the
contents a `String` can hold; a content that is not UTF-8 is read.

The oracle is not the module's decoder: Python's ``bytes.decode("utf-8",
"strict")`` states independently whether bytes are well-formed UTF-8 and,
when they are not, the offset of the first byte of the first sequence that
is not (its ``start``), the ``N`` of ``invalid UTF-8 at byte N``.  Each
cell asserts its host's output and the bytes on disk against the oracle,
so two hosts that agreed on a wrong answer would both fail.

The hosts are the native host and the WASI 0.2 command world, the two that
have a filesystem.  The browser runtime has none: it refuses
`IO.read_bytes` and `IO.write_bytes`, so the module's `IO.read_file` and
`IO.write_file` over them are that one `Err` whatever the content (spec
§12.9.3), which `tests/test_browser.py` pins against a file that exists
(`test_read_file_is_err_stub_in_browser`,
`test_write_file_is_err_stub_in_browser`).

`IO.read_line`, `IO.print` and `IO.stderr` are in the same class and are
not defined in the module yet: which `String` `IO.read_line` makes of a
line that is not UTF-8, or that ends in `\\r\\n`, has no failure value to
carry the answer, and the choice is open.  Its two disagreements on main
are the strict `xfail` repros at the end of this file.
"""

from __future__ import annotations

import base64
import subprocess
import sys
from pathlib import Path

import pytest

from tests import pipeline
from vera.codegen import CompileResult
from vera.runtime.wasi_host import execute_wasi_p2

# A class instrument (tests/matrix_sample.py): a pull request runs a sample
# of its cells, and all of them when it changes this file or a module that
# decides what String a file's bytes make on some host.
pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/api.py",
    "vera/codegen/wasi.py",
    "vera/library/io.vera",
    "vera/prelude.py",
    "vera/runtime/heap.py",
    "vera/typed.py",
    "vera/wasm/calls.py",
    "vera/wasm/calls_encoding.py",
])

#: The unit the megabyte content repeats: an ASCII letter, a two-byte
#: character, and every line ending.
_UNIT = b"ab\xc3\xa9\r\n\r\n\n"
_REPEATS = (1 << 20) // len(_UNIT) + 1

#: The byte contents, by name: well-formed UTF-8 first, then each kind of
#: sequence that is not; `_generated` below adds the ill-formed sequences
#: made from the structure of UTF-8, and the well-formed ones at their edges.
CONTENTS: dict[str, bytes] = {
    "empty": b"",
    "ascii": b"plain text",
    "multibyte": "h\u00e9 \u20ac \U0001f600".encode("utf-8"),
    "bom": b"\xef\xbb\xbfhi\r\n",
    "crlf": b"a\r\nb\r\n",
    "lone_cr": b"a\rb\r",
    "lf": b"a\nb\n",
    "nul": b"a\x00b\r\n",
    "megabyte": _UNIT * _REPEATS,
    "lone_continuation": b"ab\x80c",
    "invalid_lead": b"A\xffB\r\n",
    "truncated_end": b"AB\xe2\x82",
    "overlong_two": b"x\xc0\xafy",
    "overlong_three": b"x\xe0\x80\xafy",
    "overlong_four": b"x\xf0\x80\x80\xafy",
    "surrogate": b"a\xed\xa0\x80b",
    "past_10ffff": b"a\xf4\x90\x80\x80b",
    "past_f4_lead": b"a\xf5\x80\x80\x80b",
    "bad_after_emoji": b"\xf0\x9f\x98\x80\xffz",
}

#: A well-formed sequence of each length, the shapes the generated contents
#: below break one byte at a time.
_SEQUENCES = {2: b"\xc3\xa9", 3: b"\xe2\x82\xac", 4: b"\xf0\x9f\x98\x80"}

#: The range a lead byte's second byte must be in (Unicode §3.9, Table
#: 3-7): the four leads with a restricted range, and one lead of each length
#: whose range is the whole `80`..`BF`.  Only the contents are made from
#: this table; whether a content is well formed is the oracle's answer.
_SECOND = {
    0xC2: (0x80, 0xBF), 0xE0: (0xA0, 0xBF), 0xE1: (0x80, 0xBF),
    0xED: (0x80, 0x9F), 0xF0: (0x90, 0xBF), 0xF1: (0x80, 0xBF),
    0xF4: (0x80, 0x8F),
}

#: Bytes that lead no sequence: the overlong leads `C0` and `C1`, `F5` to
#: `FF`, and the two ends of the continuation range.
_NO_LEAD = (0x80, 0xBF, 0xC0, 0xC1, *range(0xF5, 0x100))


#: The well-formed prefixes: `A` and a sequence of two, three or four bytes.
_AFTER_2, _AFTER_3, _AFTER_4 = (b"A" + _SEQUENCES[n] for n in (2, 3, 4))


def _length(lead: int) -> int:
    return 2 if lead < 0xE0 else 3 if lead < 0xF0 else 4


def _generated() -> dict[str, bytes]:
    """The contents made from the structure of UTF-8, each after `A` and a
    well-formed sequence of two bytes (the first group), three (the second)
    or four (the third), so the offset an `Err` names differs by group and
    the decoder has stepped over a sequence first, and, where it is not cut
    short, before an ASCII `Z`:

    - each continuation byte of a sequence of each length replaced by an
      ASCII byte, by a lead byte, and by the end of the input;
    - each lead in `_SECOND` with the second byte just below its range, at
      each end of it, and just above it, the later bytes continuation bytes;
    - each byte in `_NO_LEAD` where a sequence's lead would be."""
    out: dict[str, bytes] = {}
    for length, seq in _SEQUENCES.items():
        for k in range(1, length):
            at = f"seq{length}_byte{k + 1}"
            out[f"{at}_ascii"] = _AFTER_2 + seq[:k] + b"B" + seq[k + 1:] + b"Z"
            out[f"{at}_lead"] = _AFTER_2 + seq[:k] + seq[:1] + seq[k + 1:] + b"Z"
            out[f"{at}_end"] = _AFTER_2 + seq[:k]
    for lead, (lo, hi) in _SECOND.items():
        rest = b"\x80" * (_length(lead) - 2)
        for second in (lo - 1, lo, hi, hi + 1):
            out[f"lead_{lead:02x}_second_{second:02x}"] = (
                _AFTER_3 + bytes([lead, second]) + rest + b"Z")
    for lead in _NO_LEAD:
        out[f"lead_{lead:02x}"] = _AFTER_4 + bytes([lead]) + b"\x80\x80\x80Z"
    return out


CONTENTS.update(_generated())

TARGETS = ("native", "wasi-p2")
DIRECTIONS = ("read", "write", "round_trip")


def oracle(content: bytes) -> str:
    """What `IO.read_file` of *content* prints through `shown`, by Python's
    strict decoder: the string's bytes, or the `Err` naming the first bad
    byte."""
    try:
        content.decode("utf-8", "strict")
    except UnicodeDecodeError as bad:
        return f"err invalid UTF-8 at byte {bad.start}"
    return f"ok {len(content)} {base64.b64encode(content).decode('ascii')}"


def _string_of(content: bytes) -> str:
    """A Vera expression of type `String` holding *content*'s bytes: its
    Base64 decoded, repeated for the megabyte so the source stays small."""
    if content == CONTENTS["megabyte"]:
        unit = base64.b64encode(_UNIT).decode("ascii")
        return f'string_repeat(decoded("{unit}"), {_REPEATS})'
    return f'decoded("{base64.b64encode(content).decode("ascii")}")'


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
      base64_encode_bytes(string_to_bytes(@String.0))),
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


def _program(direction: str, content: bytes) -> str:
    if direction == "read":
        body = 'IO.print(shown(IO.read_file("in.bin")))'
    elif direction == "write":
        body = f'IO.print(written(IO.write_file("out.bin", {_string_of(content)})))'
    else:
        body = (
            f'IO.print(written(IO.write_file("out.bin", {_string_of(content)})));\n'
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


def _expected(direction: str, content: bytes) -> str:
    if direction == "read":
        return oracle(content)
    if direction == "write":
        return "written"
    return f"written\n{oracle(content)}"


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


def _cells() -> list[object]:
    return [pytest.param(name, direction, target,
                         id=f"{name}-{direction}-{target}")
            for name in CONTENTS
            for direction in DIRECTIONS
            if direction == "read" or _is_text(CONTENTS[name])
            for target in TARGETS]


def _is_text(content: bytes) -> bool:
    """Whether *content* is well-formed UTF-8, so a `String` can hold it."""
    return oracle(content).startswith("ok ")


def test_a_string_holds_no_content_that_is_not_text() -> None:
    """The write cells leave out each content that is not UTF-8 because no
    `String` holds it: `base64_decode` of its encoding is the `Err` that
    names its first bad byte (#509)."""
    names = [name for name, content in CONTENTS.items() if not _is_text(content)]
    assert names
    calls = "".join(
        f'  IO.print(string_concat({_string_of(CONTENTS[name])}, "|"));\n'
        for name in names)
    source = _HELPERS + (
        "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        f"  effects(<IO>)\n{{\n{calls}  IO.print(\"\")\n}}\n")
    out = _stdout(_compile(source, "no_string_holds"), "native")
    assert out.split("|")[:-1] == [
        f"bad base64 {oracle(CONTENTS[name])[4:]}" for name in names]


@pytest.mark.parametrize(("name", "direction", "target"), _cells())
def test_a_file_s_bytes_make_the_oracle_s_string(
    name: str, direction: str, target: str,
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """On each host that performs the file operations, `IO.read_file` of
    the content is the string its bytes are or the `Err` naming its first
    bad byte, by Python's strict decoder, and `IO.write_file` of a string
    holding the content puts exactly those bytes on disk."""
    content = CONTENTS[name]
    monkeypatch.chdir(tmp_path)
    if direction == "read":
        (tmp_path / "in.bin").write_bytes(content)
    out = _stdout(_compile(_program(direction, content), f"file_{direction}"),
                  target)
    assert out == _expected(direction, content)
    if direction != "read":
        assert (tmp_path / "out.bin").read_bytes() == content


# =====================================================================
# The issue's program, and each disagreement measured at 54ed9224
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
  let @Array<Byte> = match base64_decode_bytes("Qf9C") {
    Ok(@Array<Byte>) -> @Array<Byte>.0,
    Err(@String) -> []
  };
  let @Result<Unit, String> = IO.write_bytes("bin.dat", @Array<Byte>.0);
  IO.print(string_concat(" bin ", length_of(IO.read_file("bin.dat"))));
  IO.print("\\n")
}
"""

_REPRO_OUT = "crlf 6 bin err invalid UTF-8 at byte 1\n"


def test_repro_1731_native(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The issue's program natively.  At 54ed9224 it printed
    `crlf 4 bin 5`: the read translated `\\r\\n` to `\\n`, and the write
    put U+FFFD on disk for the byte `FF`, which then read back as `Ok`.
    The issue's program made those bytes a `String` with `base64_decode`;
    no `String` holds them now (#509), so it writes them with
    `IO.write_bytes`."""
    monkeypatch.chdir(tmp_path)
    assert _stdout(_compile(_REPRO, "repro_1731"), "native") == _REPRO_OUT
    assert (tmp_path / "crlf.txt").read_bytes() == b"a\r\nb\r\n"
    assert (tmp_path / "bin.dat").read_bytes() == b"A\xffB"


def test_repro_1731_wasi(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The issue's program under WASI 0.2.  At 54ed9224 it printed
    `crlf 6 bin 3`: the adapter read a file that is not UTF-8 as an `Ok`
    holding its bytes, a `String` that is not well formed."""
    monkeypatch.chdir(tmp_path)
    assert _stdout(_compile(_REPRO, "repro_1731"), "wasi-p2") == _REPRO_OUT
    assert (tmp_path / "bin.dat").read_bytes() == b"A\xffB"


def test_repro_1731_native_err_is_vera_s_sentence(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """At 54ed9224 the native `Err` for a file that is not UTF-8 was
    Python's decoder text (`'utf-8' codec can't decode byte 0xff in
    position 1: invalid start byte`), where WASI gave an `Ok`."""
    monkeypatch.chdir(tmp_path)
    (tmp_path / "in.bin").write_bytes(b"A\xffB")
    out = _stdout(_compile(_program("read", b""), "repro_err"), "native")
    assert out == "err invalid UTF-8 at byte 1"


#: One content for each check of the decoder a mutant removed and the
#: matrix caught: the third and the fourth byte of a sequence as
#: continuation bytes (an ASCII byte in either survived the matrix before
#: these cells), the second byte's range after `F4`, `ED` and `E0`, and the
#: leads `C0` and `C1`.
_DECODER_KILLERS = (
    "seq3_byte3_ascii", "seq4_byte4_ascii", "lead_f4_second_90",
    "lead_ed_second_a0", "lead_e0_second_9f", "lead_c0", "lead_c1",
)


@pytest.mark.parametrize("target", TARGETS)
def test_repro_1731_each_decoder_check_has_a_content(
    target: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Every pull request reads these contents, which the matrix samples:
    each is the oracle's `Err` on both hosts, at the offset Python's
    strict decoder names."""
    monkeypatch.chdir(tmp_path)
    reader = _compile(_program("read", b""), "decoder_killers")
    for name in _DECODER_KILLERS:
        content = CONTENTS[name]
        (tmp_path / "in.bin").write_bytes(content)
        assert _stdout(reader, target) == oracle(content), name


_READ_LINE = """\
private fn line(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  base64_encode_bytes(string_to_bytes(IO.read_line(())))
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @String = line(());
  let @String = line(());
  let @String = line(());
  IO.print(string_join([@String.2, @String.1, @String.0], " "))
}
"""

#: A CRLF line and a line holding a lone CR, through a pipe.  The hosts
#: disagree about it on every platform, for a different reason on each:
#: on Linux and macOS CPython's stdin translates no line ending, so the
#: native host keeps the `\\r` of `ab\\r\\n` where the WASI adapter strips
#: it; on Windows CPython's stdin has universal newlines, so the native
#: host agrees about `ab\\r\\n` but ends a line at the lone `\\r` of
#: `c\\rd`, which the WASI adapter keeps as content.
_CR_LINES = b"ab\r\nc\rd\n"


def _read_line_on(target: str, stdin: bytes, directory: Path) -> tuple[int, bytes]:
    """`vera run` of `_READ_LINE` on *target* with *stdin* through a pipe:
    its exit status and what it printed, three lines' bytes in Base64."""
    source = directory / "read_line.vera"
    source.write_text(_READ_LINE, encoding="utf-8")
    command = [sys.executable, "-m", "vera.cli", "run"]
    if target != "native":
        command += ["--target", target]
    proc = subprocess.run([*command, str(source)], input=stdin,
                          capture_output=True, timeout=300, check=False)
    return proc.returncode, proc.stdout.rstrip(b"\r\n")


def _b64(*lines: bytes) -> bytes:
    return b" ".join(base64.b64encode(each) for each in lines)


def test_read_line_under_wasi_ends_a_line_at_lf_alone(tmp_path: Path) -> None:
    """The WASI adapter reads stdin's bytes and decides the line itself, on
    every platform: it strips the `\\n` and a `\\r` just before it, and a
    lone `\\r` is content (spec section 13.6)."""
    assert _read_line_on("wasi-p2", _CR_LINES, tmp_path) == (
        0, _b64(b"ab", b"c\rd", b""))


@pytest.mark.xfail(strict=True, reason=(
    "#1731: where IO.read_line ends a line is an open choice; the native "
    "host takes CPython's stdin newline mode, which differs by platform, "
    "and the WASI adapter strips CRLF and keeps a lone CR"))
def test_repro_1731_read_line_cr_is_one_answer(tmp_path: Path) -> None:
    """`ab\\r\\nc\\rd\\n` on stdin: under WASI `ab`, `c\\rd`; natively
    `ab\\r`, `c\\rd` on Linux and macOS, and `ab`, `c`, `d` on Windows.
    The two hosts disagree on every platform, at 54ed9224 and here."""
    native = _read_line_on("native", _CR_LINES, tmp_path)
    wasi = _read_line_on("wasi-p2", _CR_LINES, tmp_path)
    assert native == wasi


@pytest.mark.xfail(strict=True, reason=(
    "#1731: which String IO.read_line makes of a line that is not UTF-8 is "
    "an open choice; natively the program traps, under WASI the bytes "
    "become a String that is not well formed"))
def test_repro_1731_read_line_ill_formed_is_one_answer(tmp_path: Path) -> None:
    """`a\\xffb\\n` on stdin: natively the run stops with the host's decoder
    error (E800), under WASI the line is a `String` holding `61 FF 62`
    (`Yf9i`), at 54ed9224 and here."""
    native = _read_line_on("native", b"a\xffb\n", tmp_path)
    wasi = _read_line_on("wasi-p2", b"a\xffb\n", tmp_path)
    assert native == wasi
