"""#1869: the four parsing built-ins follow the grammar spec §9.6.15 states,
and `parse_float64` returns the `Float64` nearest the decimal it reads.

The rules (spec §9.6.15):

- All four strip the ASCII whitespace `is_whitespace` names (space, tab,
  `\\n`, `\\v`, `\\f`, `\\r`) from both ends, and no other byte; whitespace
  inside the text is an error.
- `parse_nat` and `parse_int` read `[+-]? digit+`.  `parse_nat` takes a
  `-` only before a zero numeral (`"-0"` is `0`; `"-1"` is
  `Err("invalid digit")`).  The text is held to the grammar before its value
  to the type, so `"99999999999999999999x"` is `Err("invalid digit")` and
  `"99999999999999999999"` is `Err("out of range")`.
- `parse_float64` reads `-? digit+ ("." digit+)? ([eE] [+-]? digit+)?`: no
  `+`, an integer digit and a fraction digit wherever there is a point, and
  an exponent.  The result is the `Float64` nearest the exact value of the
  decimal, rounded once, a tie to the even significand; a decimal whose
  nearest `Float64` is not finite is `Err("out of range")`, and one that
  rounds to zero is a zero with the decimal's sign.
- `parse_bool` reads `true` or `false`.
- An input that is empty after the strip, or a sign alone, is
  `Err("empty string")` (`parse_bool`: `Err("expected true or false")`).

Before this every scanner skipped the space byte alone; `parse_float64`
took a `+`, a number with no integer digit (`.5`) and one with a point and
no fraction digit (`5.`), refused an exponent, and accumulated its digits in
`f64`, rounding at each step, so a long decimal read as a neighbour of its
nearest `Float64`; `parse_nat` refused every sign.

The instrument is a matrix of texts by every host the scanners run on: the
grammar's axes (sign, integer digits, fraction, exponent, whitespace class
before and after, whitespace inside), each text through all four
built-ins; and for `parse_float64`'s value, the exact halfway points between
adjacent doubles with the decimals one unit either side (in the normal
range, at a binade boundary, at the subnormal boundary, the smallest
subnormal, the largest finite value and the overflow threshold), long inputs
of 20 to 800 significant digits, exponents past any integer, and the text
`float_to_string` prints for each of the printing instrument's finite
values (the round trip).  The hosts: the native runtime on a parameter at
run time (with every allocation collecting, `VERA_EAGER_GC=1`, too), and
literals in one program under the browser runtime (Node) and as a WASI 0.2
component.  The oracle for the grammar is a recogniser written here from
the spec's sentences; the oracle for a value is Python's `float`, which is
correctly rounded and shares no code with the scanners, compared by bits.
"""

from __future__ import annotations

import functools
import math
import random
import re
import shutil
import struct
import subprocess
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.test_float_print_1978 import _ALL as _PRINTED_VALUES
from tests.test_float_print_1978 import oracle as _printed
from vera.codegen import CompileResult
from vera.runtime.wasi_host import execute_wasi_p2

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/calls_parsing.py",
    "vera/wasm/float_parse.py",
    "vera/wasm/bignum.py",
])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

_MAX = 1.7976931348623157e308
_MIN_NORMAL = 2.2250738585072014e-308
_MIN_SUB = 5e-324

#: Whether `parse_float64` takes a leading `+` (spec §9.6.15: it does not).
#: The scanner's switch is `vera.wasm.float_parse.ACCEPTS_PLUS`; the two
#: are held equal below, so flipping the rule is one line in each.
FLOAT_ACCEPTS_PLUS = False


# ---------------------------------------------------------------------------
# The oracle, from the spec's sentences
# ---------------------------------------------------------------------------

#: The bytes stripped from both ends: `is_whitespace`'s set.
WHITESPACE = " \t\n\x0b\x0c\r"

_INTEGER = re.compile(r"([+-]?)([0-9]+)")
_FLOAT = re.compile(
    (r"[+-]?" if FLOAT_ACCEPTS_PLUS else r"-?")
    + r"[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?")

_INT_MAX = 2 ** 63 - 1


def _bits(x: float) -> int:
    return int(struct.unpack("<Q", struct.pack("<d", x))[0])


def oracle_nat(text: str) -> tuple[str, int | str]:
    s = text.strip(WHITESPACE)
    if s in ("", "+", "-"):
        return ("Err", "empty string")
    m = _INTEGER.fullmatch(s)
    if m is None:
        return ("Err", "invalid digit")
    value = int(m[2])
    if m[1] == "-" and value != 0:
        return ("Err", "invalid digit")
    if value > _INT_MAX:
        return ("Err", "out of range")
    return ("Ok", value)


def oracle_int(text: str) -> tuple[str, int | str]:
    s = text.strip(WHITESPACE)
    if s in ("", "+", "-"):
        return ("Err", "empty string")
    m = _INTEGER.fullmatch(s)
    if m is None:
        return ("Err", "invalid digit")
    value = -int(m[2]) if m[1] == "-" else int(m[2])
    if not -(2 ** 63) <= value <= _INT_MAX:
        return ("Err", "out of range")
    return ("Ok", value)


def oracle_float(text: str) -> tuple[str, int | str]:
    """`("Ok", bits)` or `("Err", message)`."""
    s = text.strip(WHITESPACE)
    if s in (("", "-", "+") if FLOAT_ACCEPTS_PLUS else ("", "-")):
        return ("Err", "empty string")
    if _FLOAT.fullmatch(s) is None:
        return ("Err", "invalid character")
    value = float(s)  # correctly rounded, a tie to even
    if math.isinf(value):
        return ("Err", "out of range")
    return ("Ok", _bits(value))


def oracle_bool(text: str) -> tuple[str, bool | str]:
    s = text.strip(WHITESPACE)
    if s == "true":
        return ("Ok", True)
    if s == "false":
        return ("Ok", False)
    return ("Err", "expected true or false")


class TestTheOracle:
    """The recogniser states the spec's sentences; checked without the
    compiler."""

    def test_the_spec_examples(self) -> None:
        assert oracle_nat("42") == ("Ok", 42)
        assert oracle_nat("  7  ") == ("Ok", 7)
        assert oracle_nat("007") == ("Ok", 7)
        assert oracle_nat("abc") == ("Err", "invalid digit")
        assert oracle_nat("") == ("Err", "empty string")
        assert oracle_nat("9223372036854775808") == ("Err", "out of range")
        assert oracle_nat("+0") == oracle_nat("-0") == ("Ok", 0)
        assert oracle_int("-9223372036854775808") == ("Ok", -(2 ** 63))
        assert oracle_int("-") == ("Err", "empty string")
        assert oracle_float("1e3") == ("Ok", _bits(1000.0))
        assert oracle_float("2.5e-1") == ("Ok", _bits(0.25))
        assert oracle_float(".5") == ("Err", "invalid character")
        assert oracle_float("5.") == ("Err", "invalid character")
        assert oracle_float("+1.0") == ("Err", "invalid character")
        assert oracle_float("1e400") == ("Err", "out of range")
        assert oracle_float("-1e-400") == ("Ok", _bits(-0.0))
        assert oracle_bool("\ttrue\r\n") == ("Ok", True)

    def test_the_oracle_rounds_once(self) -> None:
        """Python's `float` is the nearest double, a tie to even: the
        instances on the issue, checked in exact arithmetic."""
        assert float("1152921504606847500.0") == 2.0 ** 60 + 512
        assert float("9007199254740993") == 2.0 ** 53  # a tie, to even
        assert float("9007199254740995") == 2.0 ** 53 + 4
        threshold = Fraction(2) ** 1024 - Fraction(2) ** 970
        assert float(_sci(threshold)) == math.inf
        assert float(_sci(threshold - 1)) == _MAX


# ---------------------------------------------------------------------------
# The texts
# ---------------------------------------------------------------------------

_SIGNS = ["", "-", "+"]
_INTEGER_DIGITS = ["", "0", "7", "123", "007"]
_FRACTIONS = ["", ".", ".5", ".1234567890123456789012345"]
_EXPONENTS = ["", "e", "E", "e5", "E5", "e+5", "e-5", "e0", "e400", "e-400",
              "e99999999999999999999", "e-99999999999999999999"]

#: Each class of whitespace, and a run of all of them.
_SPACES = {
    "none": "", "space": " ", "tab": "\t", "cr": "\r", "lf": "\n",
    "vt": "\x0b", "ff": "\x0c", "mixed": " \t\r\n\x0b\x0c",
}

#: What every built-in reads inside the whitespace.
_CORES = ["5", "-0", "+12", "1.5e3", "true", "false"]

#: Whitespace, or another byte, inside the text: always an error, bar the
#: bytes that are not whitespace at all.
_INSIDE = ["1 2", "1\t2", "- 5", "-\t5", "1. 5", "1 .5", "1e 5", "1.5 e3",
           "1.5e 3", "tr ue", "true false", "1\r\n2", "+ 0", "\x005",
           "5\x00", " 5", "5 ", "٥", "1_000", "0x10", "1,5"]

_SPECIAL = [
    "", " ", "\t", "\r\n", " \t\r\n\x0b\x0c", "-", "+", ".", "-.", "+.",
    "e5", "-e5", ".e5", "nan", "inf", "-inf", "Infinity", "-Infinity",
    "NaN", "True", "TRUE", "1", "0", "yes", "falsey", "truefalse",
    "9223372036854775807", "9223372036854775808", "-9223372036854775808",
    "-9223372036854775809", "+9223372036854775807", "99999999999999999999",
    "99999999999999999999x", "-99999999999999999999", "-00", "+00",
    "-0000000000000000000000000", "00000000000000000000000000001",
    "-0.0", "0.0", "-0e5", "0e-5",
]


def _sci(q: Fraction) -> str:
    """The exact decimal of a dyadic rational *q* > 0, as `d.ddde±x`."""
    digits, exp = _digits(q)
    return _sci_text(digits, exp)


def _digits(q: Fraction) -> tuple[str, int]:
    """The digits of dyadic *q* > 0 and the power of ten of the last one:
    ``q == int(digits) * 10**exp`` exactly, no trailing zero."""
    den = q.denominator
    k = den.bit_length() - 1
    assert den == 1 << k, q
    m, exp = q.numerator * 5 ** k, -k
    while m % 10 == 0:
        m, exp = m // 10, exp + 1
    return str(m), exp


def _sci_text(digits: str, exp: int) -> str:
    point = exp + len(digits) - 1
    mantissa = digits if len(digits) == 1 else f"{digits[0]}.{digits[1:]}"
    return f"{mantissa}e{point}"


def _upper_half(x: float) -> Fraction:
    """The midpoint between positive finite *x* (or zero) and the double
    above it; above the largest, the overflow threshold."""
    above = math.nextafter(x, math.inf)
    if math.isinf(above):
        return Fraction(x) + (Fraction(x) - Fraction(math.nextafter(x, 0.0))) / 2
    return (Fraction(x) + Fraction(above)) / 2


#: The places a halfway point is taken: (name, the double below it).
_HALF_PLACES = [
    ("zero", 0.0),                       # 2^-1075: half the smallest subnormal
    ("min_subnormal", _MIN_SUB),
    ("3_min_subnormal", 3 * _MIN_SUB),
    ("max_subnormal", math.nextafter(_MIN_NORMAL, 0.0)),
    ("min_normal", _MIN_NORMAL),
    ("below_1", math.nextafter(1.0, 0.0)),   # a binade boundary
    ("1", 1.0),
    ("0.1", 0.1),
    ("2^53", 2.0 ** 53),
    ("1e23", 1e23),
    ("1e-100", 1e-100),
    ("1e300", 1e300),
    ("below_max", math.nextafter(_MAX, 0.0)),
    ("max", _MAX),                       # the overflow threshold
]


def _halfway_texts() -> list[str]:
    """Each halfway point exactly, one unit in its last place either side,
    and padded to 800 significant digits one unit either side."""
    out: list[str] = []
    for _, x in _HALF_PLACES:
        digits, exp = _digits(_upper_half(x))
        n = int(digits)
        out += [_sci_text(digits, exp),
                _sci_text(str(n + 1), exp), _sci_text(str(n - 1), exp)]
        pad = 800 - len(digits)
        if pad > 0:
            wide = n * 10 ** pad
            out += [_sci_text(str(wide + 1), exp - pad),
                    _sci_text(str(wide - 1), exp - pad)]
    return out


def _long_texts() -> list[str]:
    rng = random.Random(1869)
    out: list[str] = []
    for count in (20, 100, 400, 800):
        for _ in range(3):
            digits = str(rng.randint(1, 9)) + "".join(
                str(rng.randint(0, 9)) for _ in range(count - 1))
            point = rng.randint(1, count)
            out.append(f"{digits[:point]}.{digits[point:] or '0'}")
            out.append(f"{digits[0]}.{digits[1:]}e{rng.randint(-330, 300)}")
    out += [
        "0." + "0" * 300 + "123",
        "0." + "0" * 330 + "247",
        "123" + "0" * 300 + ".0",
        "17" + "0" * 307 + ".0",
        "18" + "0" * 307 + ".0",
        "0" * 1000 + "1.5",
        "1" + "0" * 400 + "e-400",
        "0." + "0" * 400 + "1e400",
        "1.000000000000000000000000000000000000000000000000000000001",
        "0.999999999999999999999999999999999999999999999999999999999",
        "9" * 800 + "e-800",
        "4" + "9" * 799 + "e-800",
    ]
    return out


_EDGE_VALUES = [
    # The instances on the issue.
    "1152921504606847500.0", "42.156425845607",
    "0.1234567890123456789012345", "1e3", "1E3", "2.5e-1", "1e-7", "1e+21",
    # The candidate's boundary: 19 and 20 significant digits.
    "9999999999999999999", "18446744073709551615", "18446744073709551616",
    "9007199254740993", "9007199254740995", "9007199254740993.0000000001",
    # Overflow and underflow, by the value and by the exponent alone.
    "1.7976931348623157e308", "1.7976931348623158e308",
    "1.7976931348623159e308", "1e308", "1e309", "0.1e310", "0.09e310", "0.009e310",
    "1e400", "-1e400", "1e-400", "-1e-400", "4.9e-324", "2.5e-324",
    "2.4703282292062327e-324", "2.4703282292062328e-324",
    "100000e-329", "0.000001e-318", "2.2250738585072011e-308",
    "2.2250738585072012e-308", "1e-323", "1e-324",
    "1e99999999999999999999", "1e-99999999999999999999",
    "0e99999999999999999999", "-0.000e99999999999999999999",
    "1e2147483648", "1e-2147483649", "1e4294967296", "1e9223372036854775807",
    "1e-9223372036854775808", "1e18446744073709551616",
    # Exact values a step from one another.
    "0.1", "0.2", "0.3", "0.30000000000000004", "123456.789", "2.5", "-2.5",
    "1.0", "-1.0", "100", "4.35", "1e22", "1e23", "8.98846567431158e307",
]


def _round_trip_texts() -> list[str]:
    """What `float_to_string` prints for each of the printing instrument's
    finite values."""
    return [_printed(x) for x in _PRINTED_VALUES if math.isfinite(x)]


def _grammar_texts() -> list[str]:
    shapes = [s + i + f + e for s in _SIGNS for i in _INTEGER_DIGITS
              for f in _FRACTIONS for e in _EXPONENTS]
    spaced = [b + core + a for core in _CORES for b in _SPACES.values()
              for a in _SPACES.values()]
    return shapes + spaced + _INSIDE + _SPECIAL + HOST_EDGES


#: The edge cells every run checks on every host.
HOST_EDGES = ["\t5", "5\r", "+0", "-0", "-1", "+1.0", ".5", "5.", "1e3",
              "2.5e-1", "1e-7", "1e+21", "1152921504606847500.0",
              "42.156425845607", "1e400", "1e-400", "-1e-400",
              "1e99999999999999999999", "\ttrue\r", "9007199254740993"]


def _dedupe(texts: list[str]) -> list[str]:
    return list(dict.fromkeys(texts))


GRAMMAR = _dedupe(_grammar_texts())
VALUES = _dedupe([t for t in _halfway_texts() + _long_texts() + _EDGE_VALUES
                  if t not in GRAMMAR])
ROUND_TRIP = _dedupe([t for t in _round_trip_texts()
                      if t not in GRAMMAR and t not in VALUES])
ALL = GRAMMAR + VALUES + ROUND_TRIP


#: How a cell's id names a character that is not printable ASCII.  Never a
#: backslash escape: pytest prints an id's backslash doubled, and the printed
#: node id then selects nothing, which is how the mutation job addresses a
#: test (`tests/test_mutate_diff.py`, `TestASecondCollectionInOneProcess`).
_ID_NAMES = {"\t": "{TAB}", "\n": "{LF}", "\r": "{CR}", "\x0b": "{VT}",
             "\x0c": "{FF}", "\\": "{BSL}"}


def _id(text: str) -> str:
    shown = text if len(text) <= 24 else f"{text[:12]}..{len(text)}..{text[-8:]}"
    return "".join(
        _ID_NAMES.get(ch) or (ch if " " <= ch <= "~" else f"{{U+{ord(ch):04X}}}")
        for ch in shown)


def test_repro_no_cell_id_holds_a_backslash() -> None:
    """Every parametrised text's id is one the suite can be handed back."""
    for text in ["5\t", "\r\n7", "\x0b1", "1\x0c", "a\\b", "\x00", "é"]:
        assert "\\" not in _id(text), text
        assert _id(text).isascii() and _id(text).isprintable(), text
    assert _id("5\t") == "5{TAB}" and _id(" 5\r") == " 5{CR}"
    for text in [*GRAMMAR, *VALUES, *ROUND_TRIP]:
        assert "\\" not in _id(text), text


def expected_row(text: str) -> list[tuple[str, Any]]:
    return [oracle_nat(text), oracle_int(text), oracle_float(text),
            oracle_bool(text)]


# ---------------------------------------------------------------------------
# The programs
# ---------------------------------------------------------------------------

_ROW_SRC = """\
private fn fz(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Float64.0 == 0.0 then {
    if 1.0 / @Float64.0 < 0.0 then { "-0.0" } else { "0.0" }
  } else {
    float_to_string(@Float64.0)
  }
}

private fn rn(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_nat(@String.0) {
    Ok(@Nat) -> string_concat("Ok ", nat_to_string(@Nat.0)),
    Err(@String) -> string_concat("Err ", @String.0)
  }
}

private fn ri(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_int(@String.0) {
    Ok(@Int) -> string_concat("Ok ", int_to_string(@Int.0)),
    Err(@String) -> string_concat("Err ", @String.0)
  }
}

private fn rf(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_float64(@String.0) {
    Ok(@Float64) -> string_concat("Ok ", fz(@Float64.0)),
    Err(@String) -> string_concat("Err ", @String.0)
  }
}

private fn rb(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_bool(@String.0) {
    Ok(@Bool) -> if @Bool.0 then { "Ok true" } else { "Ok false" },
    Err(@String) -> string_concat("Err ", @String.0)
  }
}

public fn row(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_join([rn(@String.0), ri(@String.0), rf(@String.0), rb(@String.0)], "|")
}

public fn value(@String -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_float64(@String.0) {
    Ok(@Float64) -> @Float64.0,
    Err(@String) -> nan()
  }
}

public fn round_trip(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_float64(float_to_string(@Float64.0)) {
    Ok(@Float64) -> @Float64.0,
    Err(@String) -> nan()
  }
}
"""


def _vera_string(text: str) -> str:
    out = []
    for ch in text:
        code = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        elif code < 32 or code > 126:
            out.append(f"\\u{{{code:X}}}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def _batch_program(texts: list[str]) -> str:
    lines = [_ROW_SRC, "public fn main(@Unit -> @Unit)", "  requires(true)",
             "  ensures(true)", "  effects(<IO>)", "{"]
    lines += [f'  IO.print(string_concat(row({_vera_string(t)}), "\\n"));'
              for t in texts]
    lines += ["  ()", "}", ""]
    return "\n".join(lines)


#: Texts per program: few enough that a program's literals stay well inside
#: one page of memory with its heap.
_CHUNK_BYTES = 12000


def _chunks() -> list[list[str]]:
    out: list[list[str]] = [[]]
    size = 0
    for text in ALL:
        if out[-1] and (size + len(text) > _CHUNK_BYTES or len(out[-1]) >= 300):
            out.append([])
            size = 0
        out[-1].append(text)
        size += len(text)
    return out


CHUNKS = _chunks()
_CHUNK_OF = {text: i for i, chunk in enumerate(CHUNKS) for text in chunk}


def _compile(source: str, name: str, eager: bool = False) -> CompileResult:
    with pytest.MonkeyPatch.context() as patch:
        if eager:
            patch.setenv("VERA_EAGER_GC", "1")
        else:
            patch.delenv("VERA_EAGER_GC", raising=False)
        compiled = pipeline.compile(source, file=f"{name}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:5]
    result = compiled.result
    if eager:
        assert "call $gc_collect" in result.wat.split("(func $alloc", 1)[1][:400]
    return result


@functools.cache
def _row_module(eager: bool) -> CompileResult:
    return _compile(_ROW_SRC, "rows_eager" if eager else "rows", eager)


@functools.cache
def _chunk_module(index: int) -> CompileResult:
    return _compile(_batch_program(CHUNKS[index]), f"rows_{index}")


def _node_supports_exnref() -> bool:
    if NODE is None:
        return False
    try:
        proc = subprocess.run(
            [NODE, "--experimental-wasm-exnref", "-e", "0"],
            capture_output=True, timeout=30, check=False)
    except (OSError, subprocess.SubprocessError):
        return False
    return proc.returncode == 0


_HAS_NODE = _node_supports_exnref()


@functools.cache
def _chunk_output(index: int, host: str) -> tuple[str, ...]:
    result = _chunk_module(index)
    if host == "wasi-p2":
        out = execute_wasi_p2(result).stdout
    else:
        assert host == "browser"
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            wasm = Path(tmp) / f"rows_{index}.wasm"
            wasm.write_bytes(result.wasm_bytes)
            proc = subprocess.run(
                [NODE or "node", "--experimental-wasm-exnref", str(HARNESS),
                 str(wasm)],
                capture_output=True, text=True, encoding="utf-8", timeout=600,
                check=False)
        assert proc.returncode == 0, proc.stderr
        import json
        envelope = json.loads(proc.stdout)
        assert envelope["error"] is None, envelope["error"]
        out = str(envelope["stdout"])
    lines = tuple(out.split("\n")[:-1])
    assert len(lines) == len(CHUNKS[index]), (index, host, len(lines))
    return lines


def _row(text: str, host: str) -> str:
    if host in ("native", "eager"):
        ran = pipeline.run(_row_module(host == "eager"), "row", raw_args=[text])
        assert ran.trap is None, (text, ran.trap)
        assert isinstance(ran.value, str)
        return ran.value
    index = _CHUNK_OF[text]
    return _chunk_output(index, host)[CHUNKS[index].index(text)]


def _decode(field: str) -> tuple[str, Any]:
    tag, _, rest = field.partition(" ")
    if tag == "Err":
        return ("Err", rest)
    return ("Ok", rest)


def _wrong(text: str, host: str) -> list[str]:
    """Each built-in whose answer on *text* differs from the oracle's."""
    got = _row(text, host).split("|")
    assert len(got) == 4, got
    names = ("parse_nat", "parse_int", "parse_float64", "parse_bool")
    wrong = []
    for name, field, want in zip(names, got, expected_row(text), strict=True):
        tag, rest = _decode(field)
        if name == "parse_float64" and tag == "Ok" and want[0] == "Ok":
            # The printed text reads back as the value it prints (the
            # printing instrument, #1978), so its bits are the value's.
            ok = _bits(float(rest)) == want[1]
        elif name == "parse_bool" and tag == "Ok":
            ok = want == ("Ok", rest == "true")
        elif tag == "Ok" and want[0] == "Ok":
            ok = int(rest) == want[1]
        else:
            ok = (tag, rest) == want
        if not ok:
            wrong.append(f"{name}({text!r}) = {field}, want {want}")
    return wrong


def _value_bits(text: str, eager: bool = False) -> int:
    ran = pipeline.run(_row_module(eager), "value", raw_args=[text])
    assert ran.trap is None, (text, ran.trap)
    assert isinstance(ran.value, float)
    return _bits(ran.value)


# ---------------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------------

_HOSTS = [
    "native", "eager", "wasi-p2",
    pytest.param("browser", marks=pytest.mark.skipif(
        not _HAS_NODE, reason="Node.js with exnref is not available")),
]


@pytest.mark.parametrize("host", _HOSTS)
@pytest.mark.parametrize("text", GRAMMAR, ids=[_id(t) for t in GRAMMAR])
def test_the_grammar(text: str, host: str) -> None:
    assert not _wrong(text, host)


@pytest.mark.parametrize("host", _HOSTS)
@pytest.mark.parametrize("text", VALUES, ids=[_id(t) for t in VALUES])
def test_a_value(text: str, host: str) -> None:
    assert not _wrong(text, host)


@pytest.mark.parametrize("host", _HOSTS)
@pytest.mark.parametrize("text", ROUND_TRIP, ids=[_id(t) for t in ROUND_TRIP])
def test_a_printed_text_reads_back(text: str, host: str) -> None:
    assert not _wrong(text, host)


@pytest.mark.parametrize("eager", [False, True], ids=["native", "eager"])
@pytest.mark.parametrize("text", VALUES, ids=[_id(t) for t in VALUES])
def test_a_value_by_its_bits(text: str, eager: bool) -> None:
    """The `Float64` itself, returned, against the oracle's bits: no printed
    text between the two."""
    want = oracle_float(text)
    if want[0] == "Ok":
        assert _value_bits(text, eager) == want[1], text
    else:
        assert math.isnan(pipeline.run(
            _row_module(eager), "value", raw_args=[text]).value)


_FINITE = [x for x in _PRINTED_VALUES if math.isfinite(x)]


@pytest.mark.parametrize("x", _FINITE, ids=[repr(x) for x in _FINITE])
def test_the_round_trip_by_bits(x: float) -> None:
    """`parse_float64(float_to_string(x))` is `x` for every finite `x`, bit
    for bit, bar the sign of a zero: `float_to_string` prints either zero
    `0.0` (#1978), which reads back as `0.0`."""
    ran = pipeline.run(_row_module(False), "round_trip", [x])
    assert ran.trap is None, ran.trap
    assert isinstance(ran.value, float)
    want = 0.0 if x == 0.0 else x
    assert _bits(ran.value) == _bits(want), (x, ran.value)


# ---------------------------------------------------------------------------
# The reported instances and the edge cells, every run
# ---------------------------------------------------------------------------


def _assert_rows(texts: list[str], host: str = "native") -> None:
    wrong = [w for t in texts for w in _wrong(t, host)]
    assert not wrong, wrong


def test_repro_the_switch_matches_the_scanner() -> None:
    from vera.wasm import float_parse
    assert float_parse.ACCEPTS_PLUS is FLOAT_ACCEPTS_PLUS


def test_repro_whitespace_of_every_class_is_stripped() -> None:
    """Only the space byte was skipped: a tab before a number, or a `\\r`
    after one, was an error in all four."""
    _assert_rows([space + core + space for space in _SPACES.values()
                  for core in ("5", "-0", "1.5", "true")])
    _assert_rows(["\t5", "5\r", "\n5\n", "\t1.0", "1.0\r", "\ttrue", "true\r",
                  "\x0b7\x0c", " \t\r\n-12\r\n"])
    assert _row("\t5\r\n", "native") == "Ok 5|Ok 5|Ok 5.0|Err expected true or false"
    assert _row("\ttrue\r", "native").split("|")[3] == "Ok true"


def test_repro_whitespace_inside_is_an_error() -> None:
    _assert_rows(["1 2", "1\t2", "- 5", "1. 5", "1e 5", "tr ue", " 5"])
    assert _row("1 2", "native") == (
        "Err invalid digit|Err invalid digit|Err invalid character"
        "|Err expected true or false")


def test_repro_parse_nat_takes_a_sign() -> None:
    assert _row("+0", "native").split("|")[0] == "Ok 0"
    assert _row("-0", "native").split("|")[0] == "Ok 0"
    assert _row("-000", "native").split("|")[0] == "Ok 0"
    assert _row("+42", "native").split("|")[0] == "Ok 42"
    assert _row("-1", "native").split("|")[0] == "Err invalid digit"
    assert _row("-", "native").split("|")[0] == "Err empty string"
    assert _row("+", "native").split("|")[0] == "Err empty string"
    assert _row("-99999999999999999999", "native").split("|")[0] == (
        "Err invalid digit")


def test_repro_the_integer_range_ends_where_the_types_do() -> None:
    """The last numeral in range and the first out of it, at both ends of
    `Int` and the top of `Nat`: the accumulator's bound and its last digit
    decide them, and only a numeral with the bound's first 18 digits
    reaches that digit."""
    assert _row("9223372036854775807", "native").split("|")[:2] == [
        "Ok 9223372036854775807", "Ok 9223372036854775807"]
    assert _row("+9223372036854775807", "native").split("|")[:2] == [
        "Ok 9223372036854775807", "Ok 9223372036854775807"]
    assert _row("9223372036854775808", "native").split("|")[:2] == [
        "Err out of range", "Err out of range"]
    assert _row("9223372036854775806", "native").split("|")[:2] == [
        "Ok 9223372036854775806", "Ok 9223372036854775806"]
    assert _row("-9223372036854775808", "native").split("|")[1] == (
        "Ok -9223372036854775808")
    assert _row("-9223372036854775809", "native").split("|")[1] == (
        "Err out of range")
    assert _row("-9223372036854775807", "native").split("|")[1] == (
        "Ok -9223372036854775807")
    _assert_rows(["9223372036854775807", "9223372036854775808",
                  "-9223372036854775808", "-9223372036854775809",
                  "92233720368547758070", "-92233720368547758080"])
    # Every small numeral of either sign is in range: only the magnitude of
    # -2^63 is refused for want of a sign.
    _assert_rows([sign + str(n) for n in range(256) for sign in ("", "-")])


_BOOL_SRC = """\
public fn is_true(@String -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_bool(@String.0) { Ok(@Bool) -> @Bool.0 == true, Err(_) -> false }
}

public fn is_false(@String -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_bool(@String.0) { Ok(@Bool) -> @Bool.0 == false, Err(_) -> false }
}
"""


def test_repro_parse_bool_reads_the_two_values() -> None:
    """`Ok(true)` is the `true` every other expression makes, compared by
    `==`, not only a value an `if` takes as true."""
    module = _compile(_BOOL_SRC, "bools")
    for fn, text, want in (("is_true", "true", True), ("is_true", "false", False),
                           ("is_false", "false", True), ("is_false", "true", False),
                           ("is_true", "\ttrue\n", True)):
        assert pipeline.run(module, fn, raw_args=[text]).value in (want, int(want)), (
            fn, text)


def test_repro_the_grammar_before_the_range() -> None:
    assert _row("99999999999999999999x", "native").split("|")[:2] == [
        "Err invalid digit", "Err invalid digit"]
    assert _row("99999999999999999999", "native").split("|")[:2] == [
        "Err out of range", "Err out of range"]


def test_repro_a_float_takes_no_plus_and_needs_its_digits() -> None:
    for text in ("+1.0", ".5", "-.5", "5.", "-5.", "+.5", ".", "-.", "1e",
                 "1e+", "1.e5", ".e5"):
        assert _row(text, "native").split("|")[2] == "Err invalid character", text
    assert _row("-", "native").split("|")[2] == "Err empty string"


def test_repro_a_float_takes_an_exponent() -> None:
    _assert_rows(["1e3", "1E3", "2.5e-1", "1e-7", "1e+21", "-1.5E+2", "0e0",
                  "7e00000000000000000000000000000000000001"])
    assert _value_bits("1e3") == _bits(1000.0)
    assert _value_bits("2.5e-1") == _bits(0.25)


def test_repro_nan_and_the_infinities_are_refused() -> None:
    """`float_to_string` prints these three texts; they are not in the
    grammar, and the round trip is decided for finite values."""
    for text in ("nan", "inf", "-inf", "Infinity", "NaN"):
        assert _row(text, "native").split("|")[2] == "Err invalid character"


def test_repro_the_instances_on_the_issue_read_the_nearest_double() -> None:
    for text in ("1152921504606847500.0", "42.156425845607",
                 "0.1234567890123456789012345"):
        assert _value_bits(text) == _bits(float(text)), text
    assert _value_bits("1152921504606847500.0") == _bits(2.0 ** 60 + 512)


def test_repro_a_tie_goes_to_the_even_significand() -> None:
    assert _value_bits("9007199254740993") == _bits(2.0 ** 53)
    assert _value_bits("9007199254740995") == _bits(2.0 ** 53 + 4)
    assert _value_bits("9007199254740993.0000000001") == _bits(2.0 ** 53 + 2)
    # 2^-1075, half the smallest subnormal: a tie between zero and it.
    half = _sci(Fraction(1, 2 ** 1075))
    assert _value_bits(half) == _bits(0.0)
    assert _value_bits("-" + half) == _bits(-0.0)
    # 3 * 2^-1075: between the smallest subnormal (odd) and twice it.
    assert _value_bits(_sci(Fraction(3, 2 ** 1075))) == _bits(2 * _MIN_SUB)


def test_repro_one_unit_past_a_halfway_point_of_800_digits() -> None:
    """A decimal of 800 significant digits one unit above an exact halfway
    point rounds up, one unit below rounds down: no digit is dropped."""
    for _, x in _HALF_PLACES[:-1]:
        digits, exp = _digits(_upper_half(x))
        pad = 800 - len(digits)
        wide = int(digits) * 10 ** pad
        above = math.nextafter(x, math.inf)
        assert _value_bits(_sci_text(str(wide + 1), exp - pad)) == _bits(above), x
        assert _value_bits(_sci_text(str(wide - 1), exp - pad)) == _bits(x), x


def test_repro_the_overflow_threshold() -> None:
    """`2^1024 - 2^970` is the midpoint between the largest double and
    `2^1024`; the largest is odd, so the tie is out of range, and a decimal
    a unit below it is the largest."""
    threshold = Fraction(2) ** 1024 - Fraction(2) ** 970
    digits, exp = _digits(threshold)
    n = int(digits)
    assert _row(_sci_text(digits, exp), "native").split("|")[2] == (
        "Err out of range")
    assert _value_bits(_sci_text(str(n - 1), exp)) == _bits(_MAX)
    assert _row(_sci_text(str(n + 1), exp), "native").split("|")[2] == (
        "Err out of range")
    assert _row("1e400", "native").split("|")[2] == "Err out of range"
    assert _row("-1e400", "native").split("|")[2] == "Err out of range"
    assert _row("0.1e310", "native").split("|")[2] == "Err out of range"
    assert _value_bits("0.009e310") == _bits(9e307)
    assert _row("0.09e310", "native").split("|")[2] == "Err out of range"


def test_repro_underflow_is_a_signed_zero() -> None:
    assert _value_bits("1e-400") == _bits(0.0)
    assert _value_bits("-1e-400") == _bits(-0.0)
    assert _value_bits("2.4703282292062328e-324") == _bits(_MIN_SUB)
    assert _value_bits("2.4703282292062327e-324") == _bits(0.0)
    assert _value_bits("100000e-329") == _bits(0.0)


def test_repro_an_exponent_past_every_integer() -> None:
    """The exponent's digits saturate rather than wrap."""
    assert _row("1e99999999999999999999", "native").split("|")[2] == (
        "Err out of range")
    assert _row("1e18446744073709551616", "native").split("|")[2] == (
        "Err out of range")
    assert _row("1e4294967296", "native").split("|")[2] == "Err out of range"
    assert _value_bits("1e-99999999999999999999") == _bits(0.0)
    assert _value_bits("1e-18446744073709551616") == _bits(0.0)
    assert _value_bits("0e99999999999999999999") == _bits(0.0)
    assert _value_bits("-0.000e99999999999999999999") == _bits(-0.0)
    assert _value_bits("0." + "0" * 400 + "1e400") == _bits(0.1)
    assert _value_bits("1" + "0" * 400 + "e-400") == _bits(1.0)


def test_repro_long_inputs() -> None:
    for text in ("0." + "0" * 330 + "247", "17" + "0" * 307 + ".0",
                 "0" * 1000 + "1.5", "9" * 800 + "e-800",
                 "4" + "9" * 799 + "e-800"):
        want = oracle_float(text)
        if want[0] == "Ok":
            assert _value_bits(text) == want[1], _id(text)
        else:
            assert _row(text, "native").split("|")[2] == "Err " + str(want[1])


def test_repro_the_round_trip_of_the_forms_float_to_string_writes() -> None:
    for x in (2.0 ** 60 + 512, 1e-7, 1e21, _MAX, _MIN_SUB, _MIN_NORMAL,
              -(2.0 ** 60 + 512), -1e-7, 0.1 + 0.2, 1.0, 1e300):
        ran = pipeline.run(_row_module(False), "round_trip", [x])
        assert _bits(ran.value) == _bits(x), (x, ran.value)


def test_repro_every_allocation_collecting() -> None:
    """The exact path holds working memory across no allocation: under
    `VERA_EAGER_GC=1` the edge values read the same."""
    for text in ("1152921504606847500.0", "1e-7", "9" * 800 + "e-800",
                 _sci(Fraction(1, 2 ** 1075)), "\t1.5e3\r\n"):
        want = oracle_float(text)
        assert want[0] == "Ok"
        assert _value_bits(text, eager=True) == want[1], _id(text)
    _assert_rows(["\t-0\n", "+12", "1.5e3", "true\r"], "eager")


_RETAIN_SRC = """\
public fn floats(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<Result<Float64, String>> = array_map(
    array_range(0, @Int.0),
    fn(@Int -> @Result<Float64, String>) effects(pure) { parse_float64("1.5") });
  array_length(@Array<Result<Float64, String>>.0)
}

public fn ints(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<Result<Int, String>> = array_map(
    array_range(0, @Int.0),
    fn(@Int -> @Result<Int, String>) effects(pure) { parse_int("15") });
  array_length(@Array<Result<Int, String>>.0)
}
"""


def test_repro_a_kept_result_holds_no_working_memory() -> None:
    """The reader's working memory is no heap block, so a parse kept alive
    costs its 16-byte cell and nothing more: `n` parses kept in an array
    reach the same heap high-water as `n` `parse_int`s in the same module,
    whose cells are the same size, with every allocation collecting and
    without.  The allocator reuses a free block whole (first fit, no
    split), so a 320-byte working block, once a collection freed it, was
    taken by the next 16-byte request, the `Ok` cell kept: 340 bytes an
    item under `VERA_EAGER_GC=1` against `parse_int`'s 36."""
    for eager in (False, True):
        module = _compile(_RETAIN_SRC, "retain_eager" if eager else "retain",
                          eager)
        for n in (100, 400):
            peaks = [pipeline.run(module, fn, [n]).execution.peak_heap_bytes
                     for fn in ("floats", "ints")]
            assert peaks[0] == peaks[1], (eager, n, peaks)


@pytest.mark.parametrize("host", ["wasi-p2", pytest.param(
    "browser", marks=pytest.mark.skipif(
        not _HAS_NODE, reason="Node.js with exnref is not available"))])
def test_repro_the_edge_cells_on_each_host(host: str) -> None:
    _assert_rows(HOST_EDGES, host)


def test_repro_the_verifier_states_nothing_about_a_parse() -> None:
    """The four are Tier 3: a postcondition over a parse is checked at run
    time, never proved or refuted, and the run holds it."""
    src = (
        "public fn f(@Unit -> @Bool)\n"
        "  requires(true)\n"
        "  ensures(@Bool.result)\n"
        "  effects(pure)\n"
        "{\n"
        '  match parse_float64("1e-7") {\n'
        "    Ok(@Float64) -> @Float64.0 == 0.0000001,\n"
        "    Err(@String) -> false\n"
        "  }\n"
        "}\n"
    )
    verified = pipeline.verify(src, file="tier3.vera", reconcile=True)
    assert verified.ok, [d.description for d in verified.errors]
    statuses = [(o.fn_name, o.kind, o.status) for o in verified.obligations]
    # The verifier records a postcondition as kind "ensures": exactly one
    # for `f`, and it is Tier 3, neither proved nor missing.
    assert [s for s in statuses if s[1] == "ensures"] == [
        ("f", "ensures", "tier3")], statuses
    assert not [s for s in statuses
                if s[2] in ("violated", "tier3_unguarded")], statuses
    ran = pipeline.run(src, "f", file="tier3.vera")
    assert ran.trap is None, ran.trap
    assert ran.value in (True, 1)


def test_repro_the_reader_has_no_trapping_instruction() -> None:
    """No instruction of the generated reader can trap: no division, no
    truncation of a float, no `unreachable`; in every function it reaches,
    the big-number routines included, and it reaches no allocator."""
    reached = _reached(_row_module(False).wat, "$vera_parse_float64")
    assert "$alloc" not in reached, sorted(reached)
    for name in ("$vera_parse_float64", "$vera_atof_cmp", "$vera_atof_skip",
                 "$vera_atof_ws", "$vera_bn_bitlen", "$vera_bn_mul",
                 "$vera_bn_mul_pow10", "$vera_bn_shl", "$vera_bn_sub",
                 "$vera_bn_cmp", "$vera_bn_set"):
        assert name in reached, (name, sorted(reached))
    for name, body in reached.items():
        for instruction in ("trunc_f64", "div_", "rem_", "unreachable"):
            assert instruction not in body, (name, instruction)


def _reached(wat: str, entry: str) -> dict[str, str]:
    """The body of *entry* and of every function it calls, transitively;
    the allocator by name alone (its body is the runtime's, not read)."""
    bodies: dict[str, str] = {}
    todo = [entry]
    while todo:
        name = todo.pop()
        if name in bodies:
            continue
        if name == "$alloc":
            bodies[name] = ""
            continue
        start = wat.index(f"(func {name} ")
        bodies[name] = wat[start:wat.index("\n  )", start)]
        todo += re.findall(r"call (\$[\w.]+)", bodies[name])
    return bodies


_UPGRADE_SRC = """\
public fn f(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_int("5\\r") { Ok(@Int) -> @Int.0 == 5, Err(_) -> false }
  && match parse_float64("\\t1.0") { Ok(@Float64) -> @Float64.0 == 1.0, Err(_) -> false }
  && match parse_float64("1e3") { Ok(@Float64) -> @Float64.0 == 1000.0, Err(_) -> false }
  && match parse_float64("2.5e-1") { Ok(@Float64) -> @Float64.0 == 0.25, Err(_) -> false }
  && match parse_nat("+7") { Ok(@Nat) -> @Nat.0 == 7, Err(_) -> false }
  && match parse_nat("-0") { Ok(@Nat) -> @Nat.0 == 0, Err(_) -> false }
  && match parse_float64("+1.0") { Ok(_) -> false, Err(@String) -> @String.0 == "invalid character" }
  && match parse_float64(".5") { Ok(_) -> false, Err(@String) -> @String.0 == "invalid character" }
  && match parse_float64("5.") { Ok(_) -> false, Err(@String) -> @String.0 == "invalid character" }
  && match parse_float64("1152921504606847500.0") { Ok(@Float64) -> @Float64.0 == 1152921504606847488.0, Err(_) -> false }
  && match parse_float64("1e400") { Ok(_) -> false, Err(@String) -> @String.0 == "out of range" }
  && match parse_int("99999999999999999999x") { Ok(_) -> false, Err(@String) -> @String.0 == "invalid digit" }
}
"""


def test_repro_the_upgrade_notes_examples() -> None:
    """Each example the changelog's upgrade note gives, in Vera, holds; and
    the value `main` read for `1152921504606847500.0` was the double above
    the nearest one."""
    ran = pipeline.run(_UPGRADE_SRC, "f", file="upgrade.vera")
    assert ran.trap is None, ran.trap
    assert ran.value in (True, 1)
    assert math.nextafter(2.0 ** 60 + 512, math.inf) == 1152921504606847744.0
