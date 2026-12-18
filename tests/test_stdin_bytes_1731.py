"""What a line and a character of standard input are is decided in the module (#1731).

The class is a host deciding what text standard input's bytes are: each
host read a line or a character by its own rules (CPython's buffered text
stdin natively, a loop of one-byte reads in the WASI adapter, a queue of
`prompt()` lines in the browser runtime), so the hosts disagreed about a
`\\r` before a `\\n`, about a line that is not UTF-8, about end of input,
and about how much of the stream a read takes.  Spec §9.5.1 now defines
`IO.read_line` and `IO.read_char` in the standard library
(`vera/library/io.vera`) over two one-byte operations, `IO.read_stdin_byte`
and `IO.read_key_byte`, so where a line ends, where a character ends and
whether the bytes are text are each decided once, in the compiled module,
the same on every host.

The instrument crosses:

- **the line terminator arrangement**: a `\\n` after the content, a
  `\\r\\n`, a lone `\\r` between two copies, no terminator at the end,
  empty lines around it, and terminators alone;
- **the content**, from UTF-8's structure: nothing, ASCII, a NUL, a
  well-formed sequence of each length, and each kind of ill-formed
  sequence (a lone continuation byte, a byte that leads nothing, an
  overlong lead, a surrogate, a code point past U+10FFFF, a lead followed
  by ASCII, and a sequence cut short by the terminator or by the end of
  input).  Every host hands the module one byte a call, so every
  multi-byte character is split across what the host hands over;
- **the operation**: `IO.read_line` until end of input, `IO.read_char`
  until end of input, and the two alternating;
- **the host**: the native host, the WASI 0.2 command world, and the
  browser runtime under Node.

The oracle is a model of the rules written from the specification, not
from the module: a line is the bytes up to a `\\n`, which is removed;
every other byte is content; a last line with no `\\n` is a line; end of
input is `Err("EOF")`; a character's length is its lead byte's, reading
stops early at a byte that is not a continuation byte, and that byte is
read; and Python's strict decoder says whether the bytes are UTF-8 and,
when they are not, the offset in `invalid UTF-8 at byte N`.
"""

from __future__ import annotations

import base64
import functools
import json
import os
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import needs_node, run_harness
from vera.codegen import CompileResult
from vera.runtime.wasi_host import execute_wasi_p2

# A class instrument (tests/matrix_sample.py): a pull request runs a sample
# of its cells, and all of them when it changes this file or a module that
# decides what a line or a character of standard input is on some host.
pytestmark = pytest.mark.matrix(decides=[
    "vera/browser/harness.mjs",
    "vera/browser/runtime.mjs",
    "vera/builtins.py",
    "vera/codegen/api.py",
    "vera/codegen/assembly.py",
    "vera/codegen/wasi.py",
    "vera/library/io.vera",
    "vera/runtime/wasi_host.py",
    "vera/wasm/calls.py",
    "vera/wasm/calls_encoding.py",
])

#: The contents a line can hold, from the structure of UTF-8.
BODIES: dict[str, bytes] = {
    "empty": b"",
    "ascii": b"ab",
    "nul": b"a\x00b",
    "two_byte": "é".encode(),
    "three_byte": "€".encode(),
    "four_byte": "\U0001f600".encode(),
    "mixed": "aé€\U0001f600z".encode(),
    "lone_continuation": b"a\x80b",
    "no_lead": b"a\xffb",
    "overlong_lead": b"a\xc0\xafb",
    "surrogate": b"a\xed\xa0\x80b",
    "past_10ffff": b"a\xf4\x90\x80\x80b",
    "lead_then_ascii": b"a\xc3Ab",
    "four_cut_by_ascii": b"\xf0\x9f\x98Ab",
    "cut_at_terminator": b"a\xe2\x82",
}

#: Where the terminators go, around a content.
ARRANGEMENTS: dict[str, Callable[[bytes], bytes]] = {
    "lf": lambda b: b + b"\n",
    "crlf": lambda b: b + b"\r\n",
    "lone_cr": lambda b: b + b"\r" + b + b"\n",
    "none_at_end": lambda b: b,
    "empty_lines": lambda b: b"\n" + b + b"\n\n",
    "two_lines": lambda b: b + b"\n" + b + b"\n",
}

#: Terminators alone, whatever the content.
ONLY_TERMINATORS = b"\n\r\n\n\r"

OPERATIONS = ("line", "char", "both")
HOSTS = ("native", "wasi-p2", "node")

#: The most reads a program makes; every content ends well before it.
FUEL = 200


# =====================================================================
# The oracle: the rules, written from the specification
# =====================================================================

END = ("err", "EOF")


def _decoded(raw: bytes) -> tuple[str, str]:
    try:
        raw.decode("utf-8", "strict")
    except UnicodeDecodeError as bad:
        return ("err", f"invalid UTF-8 at byte {bad.start}")
    return ("ok", base64.b64encode(raw).decode("ascii"))


def _line(data: bytes, at: int) -> tuple[tuple[str, str], int]:
    if at >= len(data):
        return END, at
    end = data.find(b"\n", at)
    if end < 0:
        return _decoded(data[at:]), len(data)
    return _decoded(data[at:end]), end + 1


def _char_length(lead: int) -> int:
    """The bytes a character with this lead takes; 1 for a byte that
    leads nothing, which is read alone."""
    if 0xC2 <= lead <= 0xDF:
        return 2
    if 0xE0 <= lead <= 0xEF:
        return 3
    if 0xF0 <= lead <= 0xF4:
        return 4
    return 1


def _char(data: bytes, at: int) -> tuple[tuple[str, str], int]:
    if at >= len(data):
        return END, at
    taken = [data[at]]
    at += 1
    for _ in range(_char_length(taken[0]) - 1):
        if at >= len(data):
            break
        taken.append(data[at])
        at += 1
        if not 0x80 <= taken[-1] <= 0xBF:
            break
    return _decoded(bytes(taken)), at


def oracle(data: bytes, operation: str) -> str:
    """What the reader program prints for *data* on standard input."""
    out = []
    at = 0
    for k in range(FUEL):
        char = operation == "char" or (operation == "both" and k % 2 == 0)
        result, at = (_char if char else _line)(data, at)
        out.append(" ".join(result) + "\n")
        if result == END:
            break
    return "".join(out)


# =====================================================================
# The reader program
# =====================================================================

_READS = {
    "line": "IO.read_line(())",
    "char": "IO.read_char(())",
    "both": ("if @Nat.0 % 2 == 0 then {\n    IO.read_char(())\n  } else {\n"
             "    IO.read_line(())\n  }"),
}


def reader(operation: str) -> str:
    """A program that reads with *operation* until end of input, printing
    each result: `ok` and the string's bytes in Base64, or `err` and the
    `Err`'s sentence."""
    return f"""\
private fn shown(@Result<String, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match @Result<String, String>.0 {{
    Ok(@String) -> string_concat("ok ", base64_encode_bytes(string_to_bytes(@String.0))),
    Err(@String) -> string_concat("err ", @String.0)
  }}
}}

private fn ended(@Result<String, String> -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match @Result<String, String>.0 {{
    Ok(_) -> false,
    Err(@String) -> @String.0 == "EOF"
  }}
}}

private fn step(@Nat -> @Result<String, String>)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  {_READS[operation]}
}}

private fn reads(@Nat, @Nat -> @Unit)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<IO>)
{{
  if @Nat.0 == 0 then {{
    ()
  }} else {{
    let @Result<String, String> = step(@Nat.1);
    IO.print(string_concat(shown(@Result<String, String>.0), "\\n"));
    if ended(@Result<String, String>.0) then {{
      ()
    }} else {{
      reads(@Nat.1 + 1, @Nat.0 - 1)
    }}
  }}
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  reads(0, {FUEL})
}}
"""


@functools.lru_cache(maxsize=None)
def _compiled(operation: str) -> CompileResult:
    compiled = pipeline.compile(reader(operation), file=f"read_{operation}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:5]
    assert compiled.result is not None
    return compiled.result


def _output(host: str, operation: str, data: bytes, directory: Path) -> str:
    """What the reader prints on *host* with *data* on standard input."""
    module = _compiled(operation)
    if host == "native":
        ran = pipeline.run(module, stdin=data, budget_s=600)
        assert ran.trap is None, ran.trap
        return ran.stdout
    if host == "wasi-p2":
        return execute_wasi_p2(module, stdin=data).stdout
    assert host == "node"
    wasm = directory / f"read_{operation}.wasm"
    wasm.write_bytes(module.wasm_bytes)
    proc = run_harness(wasm, stdin=data)
    assert proc.returncode == 0, proc.stderr
    envelope = json.loads(proc.stdout)
    assert envelope["error"] is None, envelope
    return str(envelope["stdout"])


def _inputs() -> dict[str, bytes]:
    out = {f"{body}-{arrangement}": place(content)
           for body, content in BODIES.items()
           for arrangement, place in ARRANGEMENTS.items()}
    out["only_terminators"] = ONLY_TERMINATORS
    return out


INPUTS = _inputs()


def _cells() -> list[object]:
    cells = []
    for name in INPUTS:
        for operation in OPERATIONS:
            for host in HOSTS:
                marks = (needs_node,) if host == "node" else ()
                cells.append(pytest.param(
                    name, operation, host, id=f"{name}-{operation}-{host}",
                    marks=marks))
    return cells


@pytest.mark.parametrize(("name", "operation", "host"), _cells())
def test_standard_input_reads_as_the_rules_say(
    name: str, operation: str, host: str, tmp_path: Path,
) -> None:
    """On every host, each read of the input is the model's result: the
    line or character, or the `Err` naming the first bad byte, and
    `Err("EOF")` at end of input."""
    data = INPUTS[name]
    assert _output(host, operation, data, tmp_path) == oracle(data, operation)


# =====================================================================
# Pins, run by every pull request: `vera run` with a real pipe
# =====================================================================


def _vera_run(target: str, operation: str, data: bytes,
              directory: Path) -> tuple[int, str]:
    """`vera run` of the reader on *target*, *data* through a pipe: its
    exit status and what it printed."""
    source = directory / f"read_{operation}.vera"
    source.write_text(reader(operation), encoding="utf-8")
    command = [sys.executable, "-m", "vera.cli", "run"]
    if target != "native":
        command += ["--target", target]
    proc = subprocess.run([*command, str(source)], input=data,
                          capture_output=True, timeout=300, check=False)
    return proc.returncode, proc.stdout.decode("utf-8").replace("\r\n", "\n")


def _lines(*results: tuple[str, str] | bytes) -> str:
    """The reader's output for these results: a `bytes` is an `Ok` line."""
    out = []
    for result in results:
        if isinstance(result, bytes):
            result = ("ok", base64.b64encode(result).decode("ascii"))
        out.append(" ".join(result) + "\n")
    return "".join(out)


@pytest.mark.parametrize("target", ("native", "wasi-p2"))
def test_repro_1731_empty_lines_and_end_of_input_differ(
    target: str, tmp_path: Path,
) -> None:
    """`a\\n\\n`: a line `a`, an empty line, then end of input, which a
    program can tell from the empty line.  On main `IO.read_line`
    returned `""` for both, so this printed `[a][][]` on both hosts."""
    assert _vera_run(target, "line", b"a\n\n", tmp_path) == (
        0, _lines(b"a", b"", END))


@pytest.mark.parametrize("target", ("native", "wasi-p2"))
def test_repro_1731_empty_input_is_end_of_input(target: str, tmp_path: Path) -> None:
    """Nothing on standard input: the first `IO.read_line` is
    `Err("EOF")`, and so is the first `IO.read_char`."""
    assert _vera_run(target, "line", b"", tmp_path) == (0, _lines(END))
    assert _vera_run(target, "char", b"", tmp_path) == (0, _lines(END))


@pytest.mark.parametrize("target", ("native", "wasi-p2"))
def test_repro_1731_crlf_keeps_its_cr(target: str, tmp_path: Path) -> None:
    """`ab\\r\\nc\\rd\\n`: the `\\r` before a `\\n` stays in the line, and a
    lone `\\r` is content, on every host.  On main the WASI adapter
    stripped the first `\\r`, and on Windows the native host ended a line
    at the lone one."""
    assert _vera_run(target, "line", b"ab\r\nc\rd\n", tmp_path) == (
        0, _lines(b"ab\r", b"c\rd", END))


@pytest.mark.parametrize("target", ("native", "wasi-p2"))
def test_repro_1731_ill_formed_line_is_an_err(target: str, tmp_path: Path) -> None:
    """`a\\xffb\\nok\\n`: the first line is not UTF-8, an `Err` naming its
    byte 1, and the next line reads as usual.  On main the native run
    stopped with the host's decoder error, and under WASI the line was a
    `String` that is not UTF-8."""
    assert _vera_run(target, "line", b"a\xffb\nok\n", tmp_path) == (
        0, _lines(("err", "invalid UTF-8 at byte 1"), b"ok", END))


@pytest.mark.parametrize("target", ("native", "wasi-p2"))
def test_repro_1731_reads_interleave(target: str, tmp_path: Path) -> None:
    """`\\u00e9x\\ny\\xff\\n\\xe2\\x82`: a character, the rest of its line, a
    character, the rest of that line (the `Err` of a line that is not
    UTF-8), then a character cut short by the end of input, which is the
    validator's `Err`, and then end of input."""
    data = "éx\ny".encode() + b"\xff\n\xe2\x82"
    assert _vera_run(target, "both", data, tmp_path) == (0, oracle(data, "both"))
    assert oracle(data, "both") == _lines(
        "é".encode(), b"x", b"y", ("err", "invalid UTF-8 at byte 0"),
        ("err", "invalid UTF-8 at byte 0"), END)


_ONE_LINE = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match IO.read_line(()) {
    Ok(@String) -> IO.print(string_concat(string_concat("[", @String.0), "]")),
    Err(@String) -> IO.print(string_concat(string_concat("<", @String.0), ">"))
  }
}
"""


def test_repro_1731_a_read_takes_only_its_bytes(tmp_path: Path) -> None:
    """A native `vera run` that reads one line from a file leaves the rest
    of the file to whoever reads the same descriptor after it, as `head -n
    1` does.  On main CPython's buffered stdin read ahead, so the rest was
    gone.  (Under `--target wasi-p2` the module asks for one byte a read,
    but wasmtime's inherited stdin reads ahead beneath it: that is the
    runtime's, not the module's.)"""
    source = tmp_path / "one_line.vera"
    source.write_text(_ONE_LINE, encoding="utf-8")
    given = tmp_path / "three.txt"
    given.write_bytes(b"one\ntwo\nthree\n")
    with given.open("rb") as stdin:
        proc = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", str(source)],
            stdin=stdin, capture_output=True, timeout=300, check=False)
        rest = os.read(stdin.fileno(), 64)
    # The line is printed in brackets, so a read that kept its `\n` shows.
    # `vera run` then ends the output with a newline, written to its
    # text-mode stdout, which writes `\r\n` for it on Windows; the bytes
    # left on the descriptor are compared as they are.
    printed = proc.stdout.decode("utf-8").replace("\r\n", "\n")
    assert (proc.returncode, printed, rest) == (0, "[one]\n", b"two\nthree\n")


# =====================================================================
# The cost: work counted, never timed
# =====================================================================

#: The most bytes the module may allocate, and copy, for each byte a line
#: holds, whatever the line's length, and the allocation the end of input
#: adds once (its `Err("EOF")`).  Measured at the push: a million one-byte
#: lines allocate 40 bytes a byte and 48 more (a byte's `Ok`, the line's
#: array, its string and the line's `Ok`, each per line of two bytes); a
#: one-mebibyte line allocates less.
ALLOC_PER_BYTE = 40
ALLOC_AT_END = 64
COPIED_PER_BYTE = 8

_COUNT_LINES = """\
private fn count(@Nat, @Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<IO>)
{
  if @Nat.0 == 0 then {
    @Nat.1
  } else {
    match IO.read_line(()) {
      Ok(@String) -> count(@Nat.1 + string_length(@String.0), @Nat.0 - 1),
      Err(@String) -> @Nat.1
    }
  }
}

public fn main(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  count(0, 4194304)
}
"""


def _work(data: bytes) -> tuple[int, dict[str, int]]:
    saved = os.environ.get("VERA_WORK_COUNTERS")
    os.environ["VERA_WORK_COUNTERS"] = "1"
    try:
        compiled = pipeline.compile(_COUNT_LINES, file="count_lines.vera")
    finally:
        if saved is None:
            del os.environ["VERA_WORK_COUNTERS"]
        else:
            os.environ["VERA_WORK_COUNTERS"] = saved
    assert compiled.ok, compiled
    execution = pipeline.run(compiled.result, stdin=data, budget_s=600).execution
    assert execution.work is not None
    return int(execution.value), dict(execution.work)  # type: ignore[arg-type]


@pytest.mark.parametrize(("shape", "data"), [
    ("one_mebibyte_line", b"a" * (1 << 20) + b"\n"),
    ("a_million_one_byte_lines", b"a\n" * (1 << 20)),
], ids=["one_mebibyte_line", "a_million_one_byte_lines"])
def test_reading_lines_does_work_linear_in_the_bytes(shape: str, data: bytes) -> None:
    """A line is built by appending each byte to the newest version of an
    array, which extends in place, so reading a megabyte line, or a
    million one-byte lines, allocates and copies a bounded number of bytes
    for each byte read."""
    total, work = _work(data)
    assert total == data.count(b"a"), shape
    assert work["alloc_bytes"] <= ALLOC_PER_BYTE * len(data) + ALLOC_AT_END, (shape, work)
    assert work["copied_bytes"] <= COPIED_PER_BYTE * len(data), (shape, work)
