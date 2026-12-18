"""Class instrument: `json_parse` and `json_stringify` are the module's own
(#1731, spec §9.7.1).

The class is every input on which the two functions could give a result
other than the one spec §9.7.1 decides, or a different one on one runtime
than on another.  Both functions are Vera source in `vera/library/json.vera`,
compiled into the module, so a runtime holds no JSON code of its own; the
instrument holds the one implementation to the spec on all three runtimes.

Every document cell runs through one driver program, compiled once, on the
native runtime, in Node (the browser runtime) and as a WASI 0.2 component,
and the three outputs are compared byte for byte with each other and with
`tests/json_spec_oracle.py`, which is the spec's rules written in Python from
the spec's text.  The cells:

* **generated documents**: seeded random values, written by Python's `json`
  with random whitespace, escapes and `ensure_ascii`, which Python's `json`
  and the oracle both read back to the value;
* **the reject matrix**: single-edit mutations of documents over the
  grammar's punctuation, and the named refusals (a leading zero, a bare
  sign, an exponent with no digits, every prefix of a literal and of an
  escape, every raw control character, the lone surrogates, text after the
  value, an empty text and one of whitespace), each `Err` sentence and byte
  offset against the oracle;
* **the number matrix**: the `Float64` boundaries, halfway cases, long
  mantissas and exponents from -400 to 400, each compared bit for bit with
  Python's `float()`;
* **round trips**: the text `json_stringify` gives each accepted document,
  read again, gives itself (a fixed point after one round).

Depth and width run from 1 to 1,000,000 by powers of ten, natively, to
completion or `heap_exhausted` and nothing else; the cost gate counts the
work of two sizes eight times apart.
"""

from __future__ import annotations

import base64
import decimal
import functools
import json
import math
import os
import random
import re
import struct
import subprocess
import sys
from pathlib import Path

import pytest
import wasmtime

import vera


from tests import json_spec_oracle as oracle
from tests import pipeline
from tests.node_helpers import HAS_EXNREF, needs_node, run_harness

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/json.vera",
    "vera/binding.py",
    "vera/codegen/core.py",
    "vera/prelude.py",
])

def _cli(args: list[str], *, stdin: str = "") -> pipeline.CliResult:
    """`vera <args>`, in process, as the command line runs it."""
    return pipeline.cli(*args, stdin=stdin, budget_s=600)

#: Reads a count, then that many base64 lines, and prints for each the
#: base64 of `OK <json_stringify of the value>` (with ` -0` or ` +0` for
#: each zero in the value, the sign `json_stringify` does not print, in the
#: order `_zero_signs` visits them) or `ERR <the Err message>`.
DRIVER = """
private fn zero_sign(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Float64.0 == 0.0 then {
    if 1.0 / @Float64.0 < 0.0 then { " -0" } else { " +0" }
  } else {
    ""
  }
}

-- @String.0 with the sign of every zero in the values @Array<Json>.0
-- after it, breadth first, each container's elements or members in order.
private fn zero_signs(@Array<Json>, @String, @Nat -> @String)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 || array_length(@Array<Json>.0) == 0 then {
    @String.0
  } else {
    let @Array<Json> = array_slice(@Array<Json>.0, 1, array_length(@Array<Json>.0));
    match @Array<Json>.1[0] {
      JNumber(@Float64) -> zero_signs(@Array<Json>.0, string_concat(@String.0, zero_sign(@Float64.0)), @Nat.0 - 1),
      JArray(@Array<Json>) -> zero_signs(array_concat(@Array<Json>.1, @Array<Json>.0), @String.0, @Nat.0 - 1),
      JObject(@Map<String, Json>) -> zero_signs(array_concat(@Array<Json>.0, map_values(@Map<String, Json>.0)), @String.0, @Nat.0 - 1),
      _ -> zero_signs(@Array<Json>.0, @String.0, @Nat.0 - 1)
    }
  }
}

private fn one(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match base64_decode(@String.0) {
    Err(@String) -> string_concat("BAD ", @String.0),
    Ok(@String) -> match json_parse(@String.0) {
      Ok(@Json) -> zero_signs([@Json.0], string_concat("OK ", json_stringify(@Json.0)), 1000000),
      Err(@String) -> string_concat("ERR ", @String.0)
    }
  }
}

private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    let @String = result_unwrap_or(IO.read_line(()), "");
    IO.print(string_concat(base64_encode(one(@String.0)), "\\n"));
    each(@Nat.0 - 1)
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match parse_nat(result_unwrap_or(IO.read_line(()), "")) {
    Ok(@Nat) -> each(@Nat.0),
    Err(@String) -> IO.print("bad count\\n")
  }
}
"""


# ---------------------------------------------------------------------------
# The cells
# ---------------------------------------------------------------------------

def _random_string(rng: random.Random) -> str:
    pool = ["a", "Z", " ", '"', "\\", "/", "\b", "\f", "\n", "\r", "\t",
            "\x00", "\x01", "\x1f", "\x7f", "é", "€", " ", " ",
            "﻿", "日", "\U0001F600", "\U00010000", "\U0010FFFF"]
    return "".join(rng.choice(pool) for _ in range(rng.randrange(0, 8)))


def _random_number(rng: random.Random) -> float:
    kind = rng.randrange(6)
    if kind == 0:
        return float(rng.randrange(-10**6, 10**6))
    if kind == 1:
        return rng.uniform(-1e3, 1e3)
    if kind == 2:
        return struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64) & ~(0x7FF << 52)
                                               | (rng.randrange(1, 0x7FF) << 52)))[0]
    if kind == 3:
        return rng.choice([0.0, -0.0, 0.1, 1e21, 1e-7, 1e-6, 5e-324, 2.2250738585072014e-308])
    if kind == 4:
        return float(rng.randrange(-2**63, 2**63))
    return rng.random() * 10 ** rng.randrange(-30, 30)


def _random_value(rng: random.Random, depth: int) -> oracle.JsonValue:
    kind = rng.randrange(7 if depth < 4 else 4)
    if kind == 0:
        return None
    if kind == 1:
        return rng.random() < 0.5
    if kind == 2:
        return _random_number(rng)
    if kind == 3:
        return _random_string(rng)
    if kind in (4, 5):
        return [_random_value(rng, depth + 1) for _ in range(rng.randrange(0, 5))]
    members: dict[str, oracle.JsonValue] = {}
    for _ in range(rng.randrange(0, 5)):
        members[_random_string(rng)] = _random_value(rng, depth + 1)
    return members


def _spaced(text: str, rng: random.Random) -> str:
    """*text* with RFC 8259 whitespace around its structural characters."""
    out: list[str] = []
    in_string = escaped = False
    for ch in text:
        if in_string:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            continue
        if ch == '"':
            in_string = True
        if ch in "[]{},:" and rng.random() < 0.3:
            out.append(rng.choice([" ", "\t", "\n", "\r", "  \n"]))
        out.append(ch)
    return rng.choice(["", " ", "\n"]) + "".join(out) + rng.choice(["", " ", "\r\n"])


def _generated() -> dict[str, str]:
    rng = random.Random(1731)
    cells: dict[str, str] = {}
    for i in range(160):
        value = _random_value(rng, 0)
        text = json.dumps(value, ensure_ascii=rng.random() < 0.5,
                          separators=(",", ":"), allow_nan=False)
        cells[f"generated-{i:03d}"] = _spaced(text, rng)
    return cells


#: Documents the mutations start from, each touching every kind of value.
_BASES = (
    '{"a":[1,-2.5e3,true,false,null],"b":{"c":"d\\n"}}',
    '[{"k":"v"},[],{},"\\u00e9\\ud83d\\ude00",0]',
)
_PUNCTUATION = ',:"[]{}'


def _mutations() -> dict[str, str]:
    cells: dict[str, str] = {}
    for b, base in enumerate(_BASES):
        for i, ch in enumerate(base):
            if ch in _PUNCTUATION:
                cells[f"drop-{b}-{i:02d}"] = base[:i] + base[i + 1:]
            for extra in _PUNCTUATION:
                if extra != ch and (i * 7 + ord(extra)) % 5 == 0:
                    cells[f"insert-{b}-{i:02d}-{ord(extra)}"] = base[:i] + extra + base[i:]
    return cells


def _named_refusals() -> dict[str, str]:
    cells = {
        "leading-zero": "01", "leading-zero-neg": "-01", "leading-zero-frac": "00.5",
        "bare-minus": "-", "bare-minus-array": "[-]", "plus": "+1",
        "exponent-no-digits": "1e", "exponent-sign-no-digits": "1e+",
        "fraction-no-digits": "1.", "fraction-then-exp": "1.e3", "dot-first": ".5",
        "trailing-comma-array": "[1,]", "trailing-comma-object": '{"a":1,}',
        "missing-comma": "[1 2]", "missing-colon": '{"a" 1}', "unquoted-key": "{a:1}",
        "single-quote": "'a'", "comment": "[1 /* c */]", "line-comment": "// c\n1",
        "text-after": "1 2", "text-after-object": "{} x", "empty": "", "whitespace": " \t\n\r",
        "vertical-tab": "\v1", "nbsp": " 1", "bom": "﻿1",
        "nan": "NaN", "infinity": "[Infinity]", "neg-infinity": '{"a":-Infinity}',
        "nan-prefix": "Na", "infinity-in-array-late": "[1,NaN]",
        "lone-high": '"\\ud83d"', "lone-high-then-char": '"\\ud83dx"',
        "lone-low": '"\\ude00"', "reversed-pair": '"\\ude00\\ud83d"',
        "lone-in-key": '{"\\ud800":1}', "high-then-bad-escape": '"\\ud83d\\u12"',
        "high-then-high": '"\\ud83d\\ud83d"',
        "unterminated": '"abc', "unterminated-escape": '"abc\\',
        "bad-escape": '"\\x"', "unclosed-array": "[1", "unclosed-object": '{"a":1',
        "upper-literal": "True", "nested-error": '{"a":[{"b":tru}]}',
        "two-faults": "[01, x]",
    }
    for word in ("true", "false", "null"):
        for n in range(1, len(word)):
            cells[f"prefix-{word}-{n}"] = word[:n]
            cells[f"prefix-{word}-{n}-then"] = "[" + word[:n] + "]"
    for esc in ("\\", "\\u", "\\u1", "\\u12", "\\u123", "\\uD83D\\", "\\uD83D\\u", "\\uD83D\\uDE"):
        cells[f"escape-prefix-{esc!r}"] = '"' + esc
        cells[f"escape-prefix-{esc!r}-closed"] = '"' + esc + '"'
    for code in range(0x20):
        cells[f"raw-control-{code:02x}"] = '"a' + chr(code) + 'b"'
    # Every sentence after a character of two, three and four bytes: the
    # offset counts bytes, which a count of characters would not match.
    for width, char in ((2, "é"), (3, "日"), (4, "😀")):
        for name, template in _AFTER_MULTIBYTE.items():
            cells[f"after-{width}-byte-{name}"] = template.replace("C", char)
    return cells


#: One refusal of each sentence, with a character `C` before its fault.
_AFTER_MULTIBYTE = {
    "expected-value": '["C",]', "string-key": '{"C":1,}', "colon": '{"C" 1}',
    "comma-bracket": '["C" 2]', "comma-brace": '{"C":1 2}', "text-after": '"C" x',
    "control": '"C\x01"', "ends-inside": '"C', "invalid-escape": '"C\\x"',
    "lone": '"C\\ud83d"', "invalid-number": '["C",01]', "invalid-literal": '["C",tru]',
    "constant": '["C",NaN]', "overflow": '["C",1e999]',
}


#: What may follow a high surrogate escape (`"\uD83D`), each named without a
#: backslash: every one of the nine escape forms, the `\u` forms that are
#: and are not a low surrogate, the malformed escapes, a `\u` cut short at
#: each length, and the characters that are not a backslash.
_AFTER_HIGH = {
    "quote-escape": '\\"', "backslash-escape": "\\\\", "solidus-escape": "\\/",
    "b-escape": "\\b", "f-escape": "\\f", "n-escape": "\\n", "r-escape": "\\r",
    "t-escape": "\\t",
    "low-first": "\\uDC00", "low": "\\uDE00", "low-last": "\\uDFFF", "low-lower-case": "\\ude00",
    "high": "\\uD83D", "below-low": "\\uDBFF", "above-low": "\\uE000",
    "letter": "\\u0041", "nul": "\\u0000",
    "x-escape": "\\x", "upper-u-escape": "\\U0041", "digit-escape": "\\0",
    "space-escape": "\\ ", "apostrophe-escape": "\\'", "non-ascii-escape": "\\é",
    "raw-control-escape": "\\\n", "bad-hex": "\\u12zz", "bad-last-hex": "\\uDE0g",
    "backslash-only": "\\", "u-only": "\\u", "one-digit": "\\u1", "two-digits": "\\u12",
    "three-digits": "\\u123",
    "nothing": "", "character": "x", "non-ascii": "é", "raw-control": "\x01",
}

#: The eight escapes of one letter, as spec section 9.7.1 lists them.
_ONE_LETTER = '"\\/bfnrt'


def _after_high_text(follower: str, closed: bool) -> str:
    return '"\\uD83D' + follower + ('"' if closed else "")


def _after_high_expected(text: str) -> str:
    """The driver's output for *text*, a high surrogate escape at byte 1 and
    what follows it from byte 7, by spec section 9.7.1's rules: a low
    surrogate escape after it makes one character with it; a backslash
    whose escape is malformed (not one of the nine forms, or a `\\u`
    without its four hexadecimal digits) is `invalid escape` at that
    backslash; anything else leaves the high surrogate lone, at byte 1."""
    lone = "ERR " + oracle.lone_message(0xD83D, 1)
    rest = text[7:]
    if rest[:1] != "\\":
        # A quote, a character, a raw control byte or the end of the text:
        # the high surrogate is not followed by a low one.
        return lone
    letter = rest[1:2]
    if letter == "u":
        digits = rest[2:6]
        if len(digits) < 4 or any(c not in "0123456789abcdefABCDEF" for c in digits):
            return "ERR " + oracle._msg("invalid escape", 7)
        unit = int(digits, 16)
        if not 0xDC00 <= unit <= 0xDFFF:
            return lone
        if rest[6:] != '"':
            return "ERR " + oracle._msg("the text ends inside a string", len(text.encode("utf-8")))
        return "OK " + json.dumps(chr(0x10000 + (0xD83D - 0xD800) * 1024 + unit - 0xDC00),
                                  ensure_ascii=False)
    if letter and letter in _ONE_LETTER:
        return lone
    return "ERR " + oracle._msg("invalid escape", 7)


def _after_high() -> dict[str, str]:
    return {f"after-high-{name}-{'closed' if closed else 'open'}": _after_high_text(follower, closed)
            for name, follower in _AFTER_HIGH.items() for closed in (False, True)}


#: Accepted documents whose printed text pins one decision each.
_NAMED_DOCUMENTS = {
    # A repeated key keeps its first position and takes its last value.
    "repeated-key": '{"a":1,"b":2,"a":3}',
    "repeated-key-nested": '{"o":{"x":1,"x":[2]},"o":{"y":3}}',
    # Members print in the order they were read, not sorted.
    "key-order": '{"b":1,"a":2,"c":{"z":0,"y":1}}',
    # A surrogate pair decodes to one scalar value, printed as itself.
    "surrogate-pair": '"\\ud83d\\ude00"',
    "surrogate-pair-upper": '"\\uD834\\uDD1E x"',
    "max-scalar": '"\\udbff\\udfff"',
    # The printer's escapes: the short forms, `\u00XX` in lower case for
    # the other controls, and every other character as itself.
    "printer-escapes": '"\\u0000\\u0008\\u0009\\u000a\\u000c\\u000d\\u001f\\u001F\\"\\\\\\/\\u007f\\u2028\\u2029é"',
    "escaped-key": '{"\\n\\u0001":"\\t"}',
    "zero-forms": "[0,-0,0.0,-0.0,0e0,-0E-0]",
    # The driver prints every zero's sign, so a sign lost where an element
    # or a member is stored is seen at any depth.
    "zero-members": '{"a":-0,"b":0,"c":{"d":-0.0,"e":0.0}}',
    "zero-nested": '[[-0],[[0,-0e0]],{"z":-0E-0},[{"y":[-0.0]}]]',
}


def _numbers() -> dict[str, str]:
    cells = {
        "largest-finite": "1.7976931348623157e308",
        "rounds-to-largest": "1.7976931348623158e308",
        "first-overflow": "1.7976931348623159e308",
        "neg-overflow": "-1e309",
        "smallest-normal": "2.2250738585072014e-308",
        "smallest-subnormal": "5e-324",
        "below-half-subnormal": "2e-324",
        "half-subnormal": "2.4703282292062327e-324",
        "above-half-subnormal": "2.4703282292062328e-324",
        "halfway-even-down": "9007199254740993",
        "halfway-even-up": "9007199254740995",
        "halfway-just-above": "9007199254740993.0000000000000000001",
        "halfway-long": "9007199254740992." + "0" * 300 + "1",
        "minus-zero": "-0", "minus-zero-frac": "-0.0", "minus-zero-exp": "-0e5",
        "zero-big-exp": "0e999", "tiny": "1e-999", "neg-tiny": "-1e-999",
        "one": "1", "one-point-zero": "1.0", "upper-e": "1E2", "plus-exp": "1e+2",
        "e21": "1e21", "below-e21": "999999999999999999999", "e-7": "1e-7", "e-6": "0.000001",
        "huge-int": "1" + "0" * 400, "point-one": "0.1",
    }
    # The subnormal ties, written exactly: `2^-1075` is half the smallest
    # subnormal and goes to zero (even), `3 * 2^-1075` goes to twice it
    # (even), and a decimal just above or below either goes to its nearer.
    with decimal.localcontext() as context:
        context.prec = 1200
        half = decimal.Decimal(2) ** -1075
        step = decimal.Decimal("1e-1100")
        for name, tie in (("half-subnormal-tie", half), ("three-halves-subnormal-tie", 3 * half)):
            cells[name] = format(tie, "e")
            cells[f"neg-{name}"] = "-" + format(tie, "e")
            cells[f"above-{name}"] = format(tie + step, "e")
            cells[f"below-{name}"] = format(tie - step, "e")
    cells.update({"three-e-minus-324": "3e-324", "four-e-minus-324": "4e-324",
                  "neg-four-e-minus-324": "-4e-324", "seven-e-minus-324": "7e-324",
                  "eight-e-minus-324": "8e-324"})
    rng = random.Random(9071)
    for digits in (17, 18, 19, 20, 25, 40, 100, 400, 800):
        mantissa = str(rng.randrange(1, 10)) + "".join(str(rng.randrange(10)) for _ in range(digits - 1))
        cells[f"mantissa-{digits}"] = mantissa
        cells[f"mantissa-{digits}-scaled"] = mantissa[:1] + "." + mantissa[1:] + "e-" + str(rng.randrange(1, 300))
    for exp in range(-400, 401, 25):
        cells[f"exponent-{exp}"] = f"1.5e{exp}"
        cells[f"exponent-{exp}-digits"] = f"123456789.987654321e{exp}"
    return cells


@functools.cache
def _cells() -> dict[str, str]:
    cells = {**_generated(), **_mutations(), **_named_refusals(), **_after_high(),
             **_NAMED_DOCUMENTS, **_numbers()}
    # The round trips: the text the spec gives each accepted document is a
    # document whose own text is itself.
    for name, text in list(cells.items()):
        try:
            printed = oracle.dumps(oracle.parse(text))
        except oracle.Refused:
            continue
        cells[f"round-trip-{name}"] = printed
    return cells


def _expected(text: str) -> str:
    try:
        value = oracle.parse(text)
    except oracle.Refused as refused:
        return "ERR " + str(refused)
    return "OK " + oracle.dumps(value) + _zero_signs(value)


def _zero_signs(value: oracle.JsonValue) -> str:
    """The sign of every zero in *value*, in the driver's order: breadth
    first, each container's elements or members in order."""
    signs, queue = "", [value]
    while queue:
        item = queue.pop(0)
        if isinstance(item, float) and item == 0.0:
            signs += " -0" if math.copysign(1.0, item) < 0 else " +0"
        elif isinstance(item, list):
            queue.extend(item)
        elif isinstance(item, dict):
            queue.extend(item.values())
    return signs


# ---------------------------------------------------------------------------
# The three runtimes, each run once over every cell
# ---------------------------------------------------------------------------

def _stdin(texts: list[str]) -> list[str]:
    return [str(len(texts))] + [base64.b64encode(t.encode("utf-8")).decode("ascii") for t in texts]


def _decode(stdout: str, count: int) -> list[str]:
    lines = [base64.b64decode(line).decode("utf-8") for line in stdout.split("\n") if line]
    assert len(lines) == count, (len(lines), count, stdout[-500:])
    return lines


@functools.cache
def _driver_file(tmp: str) -> Path:
    path = Path(tmp) / "json_driver.vera"
    path.write_text(DRIVER, encoding="utf-8")
    return path


@functools.cache
def _compiled():
    compiled = pipeline.compile(DRIVER, file="json_driver.vera")
    assert compiled.ok, compiled
    return compiled.result


def _native(texts: tuple[str, ...]) -> list[str]:
    ran = pipeline.run(_compiled(), stdin="\n".join(_stdin(list(texts))) + "\n")
    # `execution` raises a trap that ended the run, after its last line too.
    return _decode(ran.execution.stdout, len(texts))


def _browser(texts: tuple[str, ...], tmp: Path) -> list[str]:
    """Every text in one run of the browser harness, its input in a file."""
    wasm = tmp / "json_driver.wasm"
    wasm.write_bytes(_compiled().wasm_bytes)
    proc = run_harness(wasm, stdin="\n".join(_stdin(list(texts))))
    assert proc.returncode == 0, proc.stderr
    result = json.loads(proc.stdout)
    assert not result.get("error"), result
    return _decode(result["stdout"], len(texts))


def _wasi(texts: tuple[str, ...], tmp: Path) -> list[str]:
    """The driver as a WASI component under `vera run --target wasi-p2`,
    in a child process: the WASI host hands the component the process's
    own stdin (`inherit_stdin`), which an in-process run cannot set."""
    source = _driver_file(str(tmp))
    # The child imports the `vera` this process did, wherever it lives.
    home = str(Path(vera.__file__).resolve().parent.parent)
    proc = subprocess.run(
        [sys.executable, "-m", "vera.cli", "run", "--target", "wasi-p2", str(source)],
        # Bytes both ways: a text-mode pipe on Windows writes each `\n` as
        # `\r\n`, and the driver reads whole lines.
        input=("\n".join(_stdin(list(texts))) + "\n").encode("utf-8"),
        capture_output=True, timeout=600, check=False, cwd=home,
        env={**os.environ, "PYTHONPATH": home})
    assert proc.returncode == 0, proc.stderr[-2000:].decode("utf-8", "replace")
    return _decode(pipeline.written_text(proc.stdout), len(texts))


@functools.cache
def _outputs(tmp: str) -> dict[str, dict[str, str]]:
    names = sorted(_cells())
    texts = tuple(_cells()[n] for n in names)
    native = _native(texts)
    hosts = {"native": native}
    # The browser leg runs where Node can run the harness; the native and
    # WASI legs run everywhere (`test_the_browser_leg_ran` reports a skip).
    if HAS_EXNREF:
        hosts["browser"] = _browser(texts, Path(tmp))
    hosts["wasi"] = _wasi(texts, Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(names)}


@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _outputs(str(tmp_path_factory.mktemp("json_in_module")))


@pytest.mark.parametrize("cell", sorted(_cells()))
def test_cell(cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """The runtimes agree byte for byte, and with the spec."""
    got = outputs[cell]
    expected = _expected(_cells()[cell])
    assert set(got.values()) == {expected}, (cell, got, expected)


@needs_node
def test_the_browser_leg_ran(outputs: dict[str, dict[str, str]]) -> None:
    """Every cell has the browser's output beside the other two."""
    assert all(set(got) == {"native", "browser", "wasi"} for got in outputs.values())


@pytest.mark.parametrize("cell", sorted(_after_high()))
def test_an_escape_after_a_high_surrogate_is_read_by_the_spec_s_rule(
        cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """What follows a high surrogate escape, against the expectation the
    spec's rule gives in this file, not the oracle's: the oracle and the
    library could share a misreading that a comparison of the two cannot
    see."""
    got = outputs[cell]
    assert set(got.values()) == {_after_high_expected(_cells()[cell])}, (cell, got)


@pytest.mark.parametrize("cell", sorted(n for n in _numbers()))
def test_number_is_python_float_bit_for_bit(cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """An accepted number decodes to Python's `float()` of the same text,
    bit for bit, its sign included."""
    text = _numbers()[cell]
    want = float(text)
    got = outputs[cell]["native"]
    if math.isinf(want):
        assert got.startswith("ERR json_parse: the number at byte 0 overflows"), got
        return
    printed = got.split(" ")[1]
    value = float(printed)
    if value == 0.0:
        value = -0.0 if got.endswith(" -0") else 0.0
    assert struct.pack("<d", value) == struct.pack("<d", want), (cell, got)


def _sentence(message: str) -> str:
    """*message* with its byte offset, constant, sign and escape digits
    taken out: the row of spec section 9.7.1's refusals table it is."""
    message = re.sub(r"byte \d+", "byte N", message)
    message = re.sub(r"^ERR json_parse: (NaN|-?Infinity) at", "ERR json_parse: CONSTANT at", message)
    message = re.sub(r"overflows to -?Infinity", "overflows to INFINITY", message)
    return re.sub(r"\\u[0-9A-F]{4} at", lambda _m: "\\uXXXX at", message)


#: Every sentence of spec section 9.7.1's refusals table, written from the
#: oracle's own functions, each form of a variable part included.
_SPEC_SENTENCES = {
    "ERR " + oracle._msg(what, 0) for what in (
        "expected a value", "invalid literal", "invalid number",
        "control character in a string", "the text ends inside a string",
        "invalid escape", "expected ',' or ']'", "expected ',' or '}'",
        "expected a string key", "expected ':'", "unexpected text after the value")
} | {"ERR " + oracle.constant_message(c, 0) for c in ("NaN", "Infinity", "-Infinity")} \
  | {"ERR " + oracle.overflow_message(neg, 0) for neg in (False, True)} \
  | {"ERR " + oracle.lone_message(0xD83D, 0)}


def test_the_reject_matrix_holds_every_sentence_of_the_spec() -> None:
    """Every row of the refusals table, every constant and both overflow
    signs, is some cell's expected output (so `test_cell` asserts each
    sentence and its byte offset on every runtime)."""
    raw = {_expected(text) for text in _cells().values()}
    assert {_sentence(m) for m in _SPEC_SENTENCES} <= {_sentence(m) for m in raw}
    for words in ("NaN", "-Infinity", "Infinity"):
        assert any(m.startswith(f"ERR json_parse: {words} at") for m in raw), words
    for sign in ("to Infinity", "to -Infinity"):
        assert any(sign in m for m in raw), sign


def test_a_repeated_key_prints_its_last_value_at_its_first_position(
        outputs: dict[str, dict[str, str]]) -> None:
    assert set(outputs["repeated-key"].values()) == {'OK {"a":3,"b":2}'}
    assert set(outputs["repeated-key-nested"].values()) == {'OK {"o":{"y":3}}'}


def test_generated_documents_are_python_json_documents() -> None:
    """The generated cells are documents Python's `json` reads to the value
    the oracle reads (so the oracle is not alone in deciding them)."""
    for name, text in _generated().items():
        assert oracle.python_json_agrees(text, oracle.parse(text)), name


# ---------------------------------------------------------------------------
# Depth and width, to completion or heap_exhausted only
# ---------------------------------------------------------------------------

_SHAPES = {
    "nested-arrays": 'string_concat(string_repeat("[", {n}), string_repeat("]", {n}))',
    "nested-objects": 'string_join([string_repeat("{{\\"k\\":", {n}), "1", string_repeat("}}", {n})], "")',
    "wide-array": 'string_join(["[", string_repeat("1.5,", {n}), "0]"], "")',
}

#: The two operations a size cell runs: reading the document, and reading
#: it then printing it.  Each returns a positive number on success (1, or
#: the printed text's length) and a negative one for an `Err`.
_SIZE_BODIES = {
    "parse": "Ok(@Json) -> 1",
    "round-trip": "Ok(@Json) -> nat_to_int(string_length(json_stringify(@Json.0)))",
}

_SIZE_PROGRAM = """
public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match json_parse({doc}) {{
    {ok},
    Err(@String) -> 0 - nat_to_int(string_length(@String.0))
  }}
}}
"""

_PAGE = 65536

#: A store limit well under the default, in pages: past it a deep document
#: must stop with `heap_exhausted`, never a call-stack trap.
_CAP_PAGES = 64


def _run_size(op: str, shape: str, n: int, pages: int | None) -> object:
    """The program's value, or its trap's kind, natively under a store
    limit of *pages* (None: the default memory)."""
    source = _SIZE_PROGRAM.format(doc=_SHAPES[shape].format(n=n), ok=_SIZE_BODIES[op])
    compiled = pipeline.compile(source, file="size.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    real = wasmtime.Store

    class Capped(real):  # type: ignore[misc, valid-type]
        def __init__(self, *args: object, **kwargs: object) -> None:
            super().__init__(*args, **kwargs)
            if pages is not None:
                self.set_limits(memory_size=pages * _PAGE)

    wasmtime.Store = Capped  # type: ignore[misc]
    try:
        ran = pipeline.run(compiled.result, "main")
    finally:
        wasmtime.Store = real  # type: ignore[misc]
    return ran.value if ran.trap is None else ran.trap.kind


def len_of(op: str, shape: str, n: int) -> int:
    """The value the size program returns for a document read whole."""
    if op == "parse":
        return 1
    if shape == "nested-arrays":
        return 2 * n
    if shape == "nested-objects":
        return 6 * n + 1
    return len("[" + "1.5," * n + "0]")


def _size_cells() -> list[object]:
    cells: list[object] = []
    for op in _SIZE_BODIES:
        for shape in _SHAPES:
            for k in range(7):
                n = 10 ** k
                for cap in (None, _CAP_PAGES):
                    cells.append(pytest.param(
                        op, shape, n, cap,
                        id=f"{op}-{shape}-{n}-{'cap' if cap else 'default'}"))
    return cells


@pytest.mark.parametrize(("op", "shape", "n", "cap"), _size_cells())
def test_depth_and_width(op: str, shape: str, n: int, cap: int | None) -> None:
    """A document of any depth or width parses and prints, or the program
    stops with `heap_exhausted`; never a call-stack trap or an `Err`."""
    got = _run_size(op, shape, n, cap)
    assert got == len_of(op, shape, n) or got == "heap_exhausted", (op, shape, n, cap, got)


def test_eager_collection_sample(monkeypatch: pytest.MonkeyPatch) -> None:
    """A sample of the cells under a collection before every allocation
    (`VERA_EAGER_GC=1`) prints what it prints without one."""
    names = sorted(_cells())[::25]
    texts = tuple(_cells()[n] for n in names)
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(DRIVER, file="json_driver_eager.vera")
    assert compiled.ok
    ran = pipeline.run(compiled, stdin="\n".join(_stdin(list(texts))) + "\n")
    assert _decode(ran.execution.stdout, len(texts)) == [_expected(t) for t in texts]


# ---------------------------------------------------------------------------
# The rows where the runtimes disagreed before (each red at 7ca4332d)
# ---------------------------------------------------------------------------

def test_repro_negative_zero_keeps_its_sign() -> None:
    """`-0` decodes to negative zero on every runtime; the native host's
    parser returned positive zero (an integer)."""
    ran = pipeline.run(_compiled(), stdin="\n".join(_stdin(["-0"])) + "\n")
    assert _decode(ran.execution.stdout, 1) == ["OK 0 -0"]


def test_repro_a_malformed_document_has_the_spec_s_sentence() -> None:
    """Each runtime worded a malformed document's `Err` in its host parser's
    words; the spec now gives the sentence and the byte."""
    ran = pipeline.run(_compiled(), stdin="\n".join(_stdin(["[1,]"])) + "\n")
    assert _decode(ran.execution.stdout, 1) == ["ERR json_parse: expected a value at byte 3"]


def test_repro_depth_is_bounded_by_memory_not_the_host() -> None:
    """A document nested 1,000 deep parsed in the browser and was refused
    natively ("nested more deeply than this host can follow")."""
    assert _run_size("round-trip", "nested-arrays", 1000, None) == 2000


def test_repro_the_wasi_target_takes_json(tmp_path: Path) -> None:
    """`--target wasi-p2` refused a program calling `json_parse`."""
    from vera.codegen.wasi import emit_wasi_component
    emit_wasi_component(_compiled())


# ---------------------------------------------------------------------------
# A JSON number is finite by its type (spec section 9.7.1): `JNumber`'s field
# is refined, so a NaN or an infinity never reaches `json_stringify`
# ---------------------------------------------------------------------------

def _constructs(expr: str, *, param: str = "", requires: str = "true") -> str:
    """A program whose `build` returns `json_stringify` of `JNumber(<expr>)`
    (*param* its parameter list), its construction on line 5."""
    return (f"public fn build({param or '@Unit'} -> @String)\n"
            f"  requires({requires})\n  ensures(true)\n  effects(pure)\n"
            f"{{ json_stringify(JNumber({expr})) }}\n")


#: A computed `Float64` that is not finite, written each way a program
#: writes one.
_NON_FINITE = {"nan-division": "0.0 / 0.0", "nan": "nan()",
               "infinity": "infinity()", "negative-infinity": "0.0 - infinity()"}


@pytest.mark.parametrize("name", sorted(_NON_FINITE))
def test_repro_a_non_finite_jnumber_is_refused_where_it_is_built(name: str) -> None:
    """`vera verify` refuses `JNumber` of a value that is not finite with
    E505, at the line that builds it."""
    verified = pipeline.verify(_constructs(_NON_FINITE[name]), file="build.vera")
    assert [(d.error_code, d.location.line) for d in verified.errors] == [("E505", 5)]


def test_repro_an_unguarded_jnumber_of_a_parameter_is_refused() -> None:
    verified = pipeline.verify(_constructs("@Float64.0", param="@Float64"), file="build.vera")
    assert [(d.error_code, d.location.line) for d in verified.errors] == [("E505", 5)]


def test_a_guarded_or_required_jnumber_verifies() -> None:
    """The two ways a program establishes the predicate: a guard, and a
    precondition its callers discharge.  A literal needs neither."""
    guarded = """\
public fn build(@Float64 -> @Option<Json>)
  requires(true)
  ensures(true)
  effects(pure)
{
  if float_is_nan(@Float64.0) || float_is_infinite(@Float64.0) then { None } else { Some(JNumber(@Float64.0)) }
}
"""
    required = _constructs("@Float64.0", param="@Float64",
                           requires="!float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0)")
    for source in (guarded, required, _constructs("1.5")):
        verified = pipeline.verify(source, file="build.vera")
        assert verified.ok, [(d.error_code, d.description) for d in verified.errors]


_NAN_PROGRAM = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print("before\\n");
  IO.print(json_stringify(JArray([JNumber(1.0), JNumber(nan())])));
  IO.print("after\\n")
}
"""

#: What every runtime reports for a program that builds `JNumber(nan())`
#: and runs without `vera verify`: the construction stops it, before
#: `json_stringify` is called.  At 7ca4332d the native and browser hosts
#: stopped inside `json_stringify` with trap kind `host_error`, and
#: `--target wasi-p2` refused the program (E908).
_NAN_TRAP = ("contract_violation", "Refinement violation in JNumber(…) construction")


def test_repro_a_non_finite_jnumber_stops_the_program_on_every_runtime(
        tmp_path: Path) -> None:
    source = tmp_path / "nan.vera"
    source.write_text(_NAN_PROGRAM, encoding="utf-8")
    seen: dict[str, tuple[str, str, str]] = {}
    for target in ((), ("--target", "wasi-p2")):
        proc = _cli(["run", "--json", *target, str(source)])
        envelope = json.loads(proc.stdout)
        [diag] = envelope["diagnostics"]
        seen["wasi" if target else "native"] = (
            diag.get("trap_kind"), diag["description"].split("\n")[0],
            envelope.get("stdout"))
    assert set(seen.values()) == {(*_NAN_TRAP, "before\n")}, seen
    if HAS_EXNREF:
        wasm = tmp_path / "nan.wasm"
        compiled = pipeline.compile(_NAN_PROGRAM, file="nan.vera")
        assert compiled.ok
        wasm.write_bytes(compiled.wasm_bytes)
        proc = run_harness(wasm)
        result = json.loads(proc.stdout)
        seen["browser"] = (result["trapKind"], result["error"].split("\n")[0],
                           result["stdout"])
    assert set(seen.values()) == {(*_NAN_TRAP, "before\n")}, seen


def test_repro_json_declares_no_host_import() -> None:
    """The module imports nothing for JSON and holds both bodies."""
    wat = _compiled().wat
    assert '"json_parse"' not in wat and '"json_stringify"' not in wat
    assert "(func $:json_parse " in wat and "(func $:json_stringify " in wat


# ---------------------------------------------------------------------------
# The cost gate: work at two sizes eight times apart
# ---------------------------------------------------------------------------

_COST_SHAPES = {
    "nested-arrays": lambda n: "[" * n + "]" * n,
    "flat-numbers": lambda n: "[" + ",".join("1.5" for _ in range(n)) + "]",
    "escaped-string": lambda n: '"' + "abcdefghijklmn\\n" * n + '"',
    "many-keys": lambda n: "{" + ",".join(f'"k{i}":{i}' for i in range(n)) + "}",
}
_COST_SMALL = 200
_COST_FACTOR = 8

_COST_PROGRAM = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match json_parse(result_unwrap_or(IO.read_line(()), "")) {
    Ok(@Json) -> IO.print(nat_to_string(string_length(json_stringify(@Json.0)))),
    Err(@String) -> IO.print(@String.0)
  }
}
"""


@functools.cache
def _work(shape: str, n: int) -> dict[str, int]:
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(_COST_PROGRAM, file="cost.vera")
    assert compiled.ok, compiled
    doc = _COST_SHAPES[shape](n)
    # The run's budget is the suite's one way to stop a run that does not
    # end: past it the worker process ends, naming this test.
    ran = pipeline.run(compiled, stdin=doc + "\n", budget_s=120).execution
    # Each shape is written in json_stringify's canonical form, so the round
    # trip prints the document itself.
    assert ran.stdout == str(len(doc)), ran.stdout[:200]
    return dict(ran.work)


@pytest.mark.parametrize("shape", sorted(_COST_SHAPES))
def test_allocated_bytes_grow_linearly(shape: str) -> None:
    small = _work(shape, _COST_SMALL)
    large = _work(shape, _COST_SMALL * _COST_FACTOR)
    assert large["alloc_bytes"] / small["alloc_bytes"] <= 16, (small, large)


@pytest.mark.parametrize("shape", sorted(_COST_SHAPES))
def test_collector_work_per_allocated_byte_is_bounded(shape: str) -> None:
    large = _work(shape, _COST_SMALL * _COST_FACTOR)
    per = (large["walked_bytes"] + large["marked_bytes"]) / large["alloc_bytes"]
    assert per <= 6, (per, large)


@pytest.mark.parametrize("shape", sorted(_COST_SHAPES))
def test_free_list_steps_per_allocation_are_bounded(shape: str) -> None:
    large = _work(shape, _COST_SMALL * _COST_FACTOR)
    assert large["free_list_steps"] / large["alloc_calls"] <= 4, large


@pytest.mark.parametrize("shape", sorted(_COST_SHAPES))
def test_copied_bytes_grow_linearly(shape: str) -> None:
    """Bytes an append copies when it cannot extend in place (#2036)."""
    small = _work(shape, _COST_SMALL)
    large = _work(shape, _COST_SMALL * _COST_FACTOR)
    assert large["copied_bytes"] / small["copied_bytes"] <= 16, (small, large)
