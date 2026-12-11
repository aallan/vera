"""#1978: `Decimal` addition, subtraction and multiplication are exact;
division alone rounds, to 28 significant digits.

The rule (spec §9.7.2): `decimal_add`, `decimal_sub`, `decimal_mul`,
`decimal_neg` and `decimal_abs` return the exact value, so `10^28 + 1` is
`10000000000000000000000000001`.  `decimal_div` returns the quotient
rounded to 28 significant digits, a tie away from zero, the exact
quotient written as near the operands' exponent difference as it can be.
A result whose adjusted exponent lies outside
`[-999999999999999999, 999999999999999999]` is refused on both hosts with
one message, and so is a result with more digits than the host can hold.
Before this both hosts rounded every arithmetic result to 28 digits, the
Python host ran `decimal_neg` and `decimal_abs` in its default context (an
exponent past 999999 trapped), an exponent past the library's range raised
the library's own `Overflow` natively, went to zero silently on underflow,
and lost its low digits in the browser (a JS `Number`).

The instrument is the matrix over the operations, the operand shapes and
both hosts, against an oracle written in this file from the definition,
in Python integers (a coefficient and a power of ten), sharing no code
with either host: not `decimal`, which is the native host's engine.

- every binary operation over every pair of the ordinary operands
  (`_OPERANDS`: zeros of both signs and of a scale, one digit, 28, 29, 60
  and 500 digits, exponents small and of opposite sign), native and
  browser, compared with each other and with the oracle by the printed
  text, and for `decimal_compare` and `decimal_eq` by the answer;
- the unary operations and conversions over every operand;
- the edge cells (`_EDGES`): `10^28 + 1`, results of a million digits,
  zeros and values with exponents near the library's range, results past
  it, results wider than any host holds, division's ties;
- the run-time route of a contract: a postcondition that holds only where
  addition is exact, checked at run time, and the verifier's verdict on
  it, which is Tier 3 (`Decimal` is opaque to the verifier: it states
  nothing about the value, so there is no verdict to disagree with).

No route folds a `Decimal` at compile time (every operation is a host
import, `test_no_route_folds_a_decimal`), and `--target wasi-p2` hosts no
`Decimal` (`test_wasi_p2_hosts_no_decimal`).
"""

from __future__ import annotations

import decimal
import functools
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from tests import pipeline
from vera.runtime import decimal as native_decimal

pytestmark = pytest.mark.matrix(decides=[
    "vera/runtime/decimal.py",
    "vera/browser/runtime.mjs",
])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")
_needs_node = pytest.mark.skipif(NODE is None, reason="Node.js not available")

#: The adjusted-exponent range a `Decimal` holds (spec §9.7.2).
EMAX = 999999999999999999
EMIN = -999999999999999999

#: Widths (digits an exact sum spans) the matrix keeps out of: below the
#: first a host computes the value at once; past the second no host can hold
#: it and each says so at once.  Between them a host may hold the value or
#: not, and take seconds and gigabytes to find out, so no cell goes there.
_WIDE_OK = 10 ** 7
_WIDE_FAIL = 10 ** 12

Dec = tuple[int, int, int]  # (sign, coefficient, exponent): (-1)^s * c * 10^e


# ---------------------------------------------------------------------------
# The oracle, from the definition
# ---------------------------------------------------------------------------


def _ndigits(c: int) -> int:
    return len(str(c))


def adjusted(x: Dec) -> int:
    """The exponent of the first digit: `e + digits - 1` (`e` for a zero)."""
    return x[2] + _ndigits(x[1]) - 1


def range_message(op: str) -> str:
    return (f"{op}: the result's exponent is outside the range a Decimal "
            f"holds (its adjusted exponent must be between {EMIN} and "
            f"{EMAX}, spec §9.7.2)")


def digits_message(op: str) -> str:
    return (f"{op}: the exact result has more digits than this host can "
            "hold (spec §9.7.2)")


class Refused(Exception):
    """The oracle's answer where the operation stops the program."""

    def __init__(self, message: str) -> None:
        super().__init__(message)
        self.message = message


def _in_range(op: str, x: Dec) -> Dec:
    if not EMIN <= adjusted(x) <= EMAX:
        raise Refused(range_message(op))
    return x


def o_add(a: Dec, b: Dec, op: str = "decimal_add") -> Dec:
    lo = min(a[2], b[2])
    width = max([x[2] + _ndigits(x[1]) for x in (a, b) if x[1]] or [lo + 1]) - lo
    if width > _WIDE_FAIL:
        raise Refused(digits_message(op))
    assert width <= _WIDE_OK, ("a cell in the band no host decides fast", a, b)
    total = sum((-1) ** x[0] * x[1] * 10 ** (x[2] - lo) for x in (a, b) if x[1])
    if total:
        return _in_range(op, (int(total < 0), abs(total), lo))
    # An exact zero is negative only where both operands are.
    return _in_range(op, (int(a[0] == 1 and b[0] == 1), 0, lo))


def o_sub(a: Dec, b: Dec) -> Dec:
    return o_add(a, (1 - b[0], b[1], b[2]), "decimal_sub")


def o_mul(a: Dec, b: Dec) -> Dec:
    return _in_range("decimal_mul", (a[0] ^ b[0], a[1] * b[1], a[2] + b[2]))


def o_neg(a: Dec) -> Dec:
    return (0, 0, a[2]) if a[1] == 0 else (1 - a[0], a[1], a[2])


def o_abs(a: Dec) -> Dec:
    return (0, a[1], a[2])


def _half_away(num: int, den: int) -> tuple[int, bool]:
    """`num / den` (positive) rounded to an integer, a tie away from zero
    (up, for a magnitude), and whether it was exact."""
    q, r = divmod(num, den)
    if 2 * r >= den:
        q += 1
    return q, r == 0


def o_div(a: Dec, b: Dec) -> Dec | None:
    """The quotient to 28 significant digits, a tie away from zero; an exact one
    written with the exponent nearest the ideal `ea - eb` it can take."""
    if b[1] == 0:
        return None
    sign = a[0] ^ b[0]
    ideal = a[2] - b[2]
    if a[1] == 0:
        return _in_range("decimal_div", (sign, 0, ideal))
    num, den = a[1], b[1]
    # p: the place of the first digit of num/den, so 10^p <= num/den < 10^(p+1).
    p = _ndigits(num) - _ndigits(den)
    if num < den * 10 ** p if p >= 0 else num * 10 ** -p < den:
        p -= 1
    shift = 27 - p  # scale so the integer part has 28 digits
    n, d = (num * 10 ** shift, den) if shift >= 0 else (num, den * 10 ** -shift)
    c, exact = _half_away(n, d)
    e = ideal - shift
    if c == 10 ** 28:
        c, e = c // 10, e + 1
    if exact:
        while e < ideal and c % 10 == 0:
            c, e = c // 10, e + 1
    return _in_range("decimal_div", (sign, c, e))


def o_compare(a: Dec, b: Dec) -> str:
    def key(x: Dec) -> int:
        return 0 if x[1] == 0 else (-1 if x[0] else 1)
    sa, sb = key(a), key(b)
    if sa != sb:
        return "Less" if sa < sb else "Greater"
    if sa == 0:
        return "Equal"
    if adjusted(a) != adjusted(b):
        mag = 1 if adjusted(a) > adjusted(b) else -1
    else:
        lo = min(a[2], b[2])
        ca, cb = a[1] * 10 ** (a[2] - lo), b[1] * 10 ** (b[2] - lo)
        mag = (ca > cb) - (ca < cb)
    r = mag * sa
    return "Less" if r < 0 else ("Equal" if r == 0 else "Greater")


def to_text(x: Dec) -> str:
    """The General Decimal Arithmetic to-scientific-string form, a zero
    printed without a sign (spec §9.7.2)."""
    s, c, e = x
    digits = str(c)
    sign = "-" if s and c else ""
    adj = e + len(digits) - 1
    if e <= 0 and adj >= -6:
        if e == 0:
            return sign + digits
        point = len(digits) + e
        if point > 0:
            return sign + digits[:point] + "." + digits[point:]
        return sign + "0." + "0" * -point + digits
    mant = digits if len(digits) == 1 else digits[0] + "." + digits[1:]
    return f"{sign}{mant}E{'+' if adj >= 0 else '-'}{abs(adj)}"


_TEXT = re.compile(r"(-?)(\d+)(?:\.(\d*))?(?:E([+-]\d+))?")


def parse(text: str) -> Dec:
    """A printed (or literal) decimal as `(sign, coefficient, exponent)`."""
    m = _TEXT.fullmatch(text)
    assert m, text
    frac = m.group(3) or ""
    return (int(m.group(1) == "-"), int(m.group(2) + frac),
            int(m.group(4) or 0) - len(frac))


def o_to_float(x: Dec) -> float:
    """The `Float64` nearest the value, a tie to even (`float` of a Python
    integer ratio rounds correctly); past the doubles' range an infinity or
    a zero of the sign."""
    s, c, e = x
    if c == 0:
        return -0.0 if s else 0.0
    if adjusted(x) > 309:
        v = float("inf")
    elif adjusted(x) < -400:
        v = 0.0
    else:
        try:
            # Python rounds an integer or a ratio of two to the nearest
            # double, and raises only where that is past the largest.
            v = float(c * 10 ** e) if e >= 0 else c / 10 ** -e
        except OverflowError:
            v = float("inf")
    return -v if s else v


# ---------------------------------------------------------------------------
# The operands
# ---------------------------------------------------------------------------

_D500 = int("1234567890" * 50)

#: Every binary operation runs over every ordered pair of these.
_OPERANDS: dict[str, Dec] = {
    "0": (0, 0, 0),
    "-0": (1, 0, 0),
    "0.00": (0, 0, -2),
    "1": (0, 1, 0),
    "-1": (1, 1, 0),
    "7": (0, 7, 0),
    "0.1": (0, 1, -1),
    "-2.5": (1, 25, -1),
    "1E+28": (0, 1, 28),
    "3.3E-50": (0, 33, -51),
    "28d": (0, 1234567890123456789012345678, 0),
    "-28nines": (1, 10 ** 28 - 1, 0),
    "29d": (0, 12345678901234567890123456789, 0),
    "60d": (0, int("123456789012345678901234567890" * 2), -30),
    "-500d": (1, _D500, -250),
}


def expr(x: Dec) -> str:
    """A Vera expression whose value is exactly *x*: a literal where the
    exponent is one `decimal_from_string` takes, else the coefficient times
    a power of ten built by squaring (`p10`, `n10`), every factor exact."""
    s, c, e = x
    sign = "-" if s else ""
    if -999999 <= e <= 999999:
        return f'd("{sign}{c}e{e}")'
    power = f"p10({e})" if e > 0 else f"n10({-e})"
    return f'decimal_mul(d("{sign}{c}"), {power})'


_PRELUDE = """\
private fn d(@String -> @Decimal)
  requires(true)
  ensures(true)
  effects(pure)
{
  option_unwrap_or(decimal_from_string(@String.0), decimal_from_int(0))
}

private fn p10(@Nat -> @Decimal)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 <= 999999 then {
    d(string_concat("1e", int_to_string(@Nat.0)))
  } else {
    let @Decimal = p10(@Nat.0 / 2);
    decimal_mul(decimal_mul(@Decimal.0, @Decimal.0),
      d(string_concat("1e", int_to_string(@Nat.0 - (@Nat.0 / 2) * 2))))
  }
}

private fn n10(@Nat -> @Decimal)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 <= 999999 then {
    d(string_concat("1e-", int_to_string(@Nat.0)))
  } else {
    let @Decimal = n10(@Nat.0 / 2);
    decimal_mul(decimal_mul(@Decimal.0, @Decimal.0),
      d(string_concat("1e-", int_to_string(@Nat.0 - (@Nat.0 / 2) * 2))))
  }
}

private fn show(@Decimal -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  decimal_to_string(@Decimal.0)
}

private fn show_div(@Option<Decimal> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Option<Decimal>.0 {
    Some(@Decimal) -> decimal_to_string(@Decimal.0),
    None -> "None"
  }
}

private fn show_ord(@Ordering -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Ordering.0 {
    Less -> "Less",
    Equal -> "Equal",
    Greater -> "Greater"
  }
}

private fn show_bool(@Bool -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { "true" } else { "false" }
}
"""


def _render(op: str, args: tuple[Dec, ...], places: int = 0) -> str:
    """The Vera expression printing one cell's answer as a String."""
    xs = [expr(a) for a in args]
    if op == "decimal_div":
        return f"show_div(decimal_div({xs[0]}, {xs[1]}))"
    if op == "decimal_compare":
        return f"show_ord(decimal_compare({xs[0]}, {xs[1]}))"
    if op == "decimal_eq":
        return f"show_bool(decimal_eq({xs[0]}, {xs[1]}))"
    if op == "decimal_to_float":
        return f"float_to_string(decimal_to_float({xs[0]}))"
    if op == "decimal_round":
        n = str(places) if places >= 0 else f"0 - {-places}"
        return f"show(decimal_round({xs[0]}, {n}))"
    if op == "id":
        return f"show({xs[0]})"
    return f"show({op}({', '.join(xs)}))"


def expected(op: str, args: tuple[Dec, ...]) -> str:
    """The oracle's text for one cell; raises `Refused` where it stops."""
    if op == "decimal_add":
        return to_text(o_add(*args))
    if op == "decimal_sub":
        return to_text(o_sub(*args))
    if op == "decimal_mul":
        return to_text(o_mul(*args))
    if op == "decimal_div":
        q = o_div(*args)
        return "None" if q is None else to_text(q)
    if op == "decimal_neg":
        return to_text(o_neg(*args))
    if op == "decimal_abs":
        return to_text(o_abs(*args))
    if op == "decimal_compare":
        return o_compare(*args)
    if op == "decimal_eq":
        return "true" if o_compare(*args) == "Equal" else "false"
    if op == "id":
        return to_text(args[0])
    raise AssertionError(op)


_BINARY = ("decimal_add", "decimal_sub", "decimal_mul", "decimal_div",
           "decimal_compare", "decimal_eq")
_UNARY = ("decimal_neg", "decimal_abs", "id")

#: (cell id, operation, operands): every value cell of the pair matrix.
_CELLS: list[tuple[str, str, tuple[Dec, ...]]] = [
    *[(f"{op[8:]}:{a}|{b}", op, (_OPERANDS[a], _OPERANDS[b]))
      for op in _BINARY for a in _OPERANDS for b in _OPERANDS],
    *[(f"{op[8:] or op}:{a}", op, (_OPERANDS[a],))
      for op in _UNARY for a in _OPERANDS],
]


# ---------------------------------------------------------------------------
# The edge cells
# ---------------------------------------------------------------------------

_BIG = (0, 99, EMAX - 1)        # 9.9E+999999999999999999, the largest adjusted
_TINY = (0, 1, EMIN)            # 1E-999999999999999999, the smallest
_ONE = (0, 1, 0)
_MILLION = 10 ** 6 - 1          # 999999, the largest literal exponent
_MAX28 = (0, 10 ** 28 - 1, EMAX - 27)  # 9.99…9E+999999999999999999, 28 nines

#: Division's ties (spec §9.7.2): the quotient's 29th digit an exact 5 with
#: nothing after it, which rounds away from zero, where half-even, the rule
#: before, took each of these to the even neighbour, toward zero.
_DIV_TIES: list[tuple[str, str, tuple[Dec, ...]]] = [
    ("div_tie_after_even", "decimal_div", ((0, 10 ** 28 + 5, 0), (0, 10, 0))),
    ("div_tie_after_even_negative", "decimal_div", ((1, 10 ** 28 + 5, 0), (0, 10, 0))),
    ("div_tie_negative_divisor", "decimal_div", ((0, 10 ** 28 + 5, 0), (1, 10, 0))),
    ("div_tie_fraction", "decimal_div", ((0, 10 ** 28 + 5, -28), _ONE)),
    ("div_tie_fraction_negative", "decimal_div", ((1, 10 ** 28 + 5, -28), _ONE)),
    ("div_tie_..98.5", "decimal_div", ((0, 10 ** 29 - 15, 0), (0, 10, 0))),
    ("div_tie_-..98.5", "decimal_div", ((1, 10 ** 29 - 15, 0), (0, 10, 0))),
    # A tie that carries into a new digit: -9999999999999999999999999999.5.
    ("div_tie_-..99.5_carries", "decimal_div", ((1, 2 * 10 ** 28 - 1, 0), (0, 2, 0))),
]

#: Division at the bounds, decided by the rounded quotient (each in range).
_DIV_ROUNDS_INTO_RANGE: list[tuple[str, str, tuple[Dec, ...]]] = [
    ("div_tiny/1+1E-29_rounds_up_to_tiny", "decimal_div",
     (_TINY, (0, 10 ** 29 + 1, -29))),
    ("div_2tiny/2+1E-28_rounds_to_tiny", "decimal_div",
     ((0, 2, EMIN), (0, 2 * 10 ** 28 + 1, -28))),
    ("div_max28/1-4E-29_rounds_down", "decimal_div",
     (_MAX28, (0, 10 ** 29 - 4, -29))),
]

#: Division at the bounds, refused: the rounded quotient is outside.
_DIV_ROUNDS_OUT_OF_RANGE: list[tuple[str, str, tuple[Dec, ...]]] = [
    ("div_tiny/1+1E-27_rounds_down_below", "decimal_div",
     (_TINY, (0, 10 ** 27 + 1, -27))),
    ("div_max28/1-6E-29_rounds_up_past", "decimal_div",
     (_MAX28, (0, 10 ** 29 - 6, -29))),
    ("div_29nines_max/1_rounds_up_past", "decimal_div",
     ((0, 10 ** 29 - 1, EMAX - 28), _ONE)),
]

#: (cell id, operation, operands, expected text or None where it refuses).
#: The oracle decides each; the text is computed, never copied from a run.
_EDGES: list[tuple[str, str, tuple[Dec, ...]]] = [
    ("10^28+1", "decimal_add", ((0, 1, 28), _ONE)),
    ("10^28-1", "decimal_sub", ((0, 1, 28), _ONE)),
    ("28d*28d", "decimal_mul", (_OPERANDS["28d"], _OPERANDS["28d"])),
    ("28nines*28nines", "decimal_mul", (_OPERANDS["-28nines"], _OPERANDS["-28nines"])),
    ("1/3*3", "decimal_mul", ((0, 3333333333333333333333333333, -28), (0, 3, 0))),
    ("cancel_to_one_digit", "decimal_sub",
     ((0, 12345678901234567890123456789012345, -5),
      (0, 12345678901234567890123456789012344, -5))),
    ("1E+999999*1E+999999", "decimal_mul", ((0, 1, _MILLION), (0, 1, _MILLION))),
    ("1E-999999*1E-999999", "decimal_mul", ((0, 1, -_MILLION), (0, 1, -_MILLION))),
    ("big*1", "decimal_mul", (_BIG, _ONE)),
    ("tiny*1", "decimal_mul", (_TINY, _ONE)),
    ("div_0/1E+max", "decimal_div", ((0, 0, 0), (0, 1, EMAX))),
    ("near_max*1", "decimal_mul", ((0, 5, EMAX - 3), (0, 2, 2))),
    ("2^39_squarings", "decimal_mul",
     ((0, 1, 274877906944 * _MILLION), (0, 1, 274877906944 * _MILLION))),
    ("big_compare_1", "decimal_compare", (_BIG, _ONE)),
    ("1_compare_tiny", "decimal_compare", (_ONE, _TINY)),
    ("1E+10^17_compare_2", "decimal_compare", ((0, 1, 10 ** 17), (0, 2, 0))),
    ("-1E+10^17_compare_-2", "decimal_compare", ((1, 1, 10 ** 17), (1, 2, 0))),
    ("1E+10^17_eq_2", "decimal_eq", ((0, 1, 10 ** 17), (0, 2, 0))),
    ("0E+10^17_eq_0E-10^17", "decimal_eq", ((0, 0, 10 ** 17), (1, 0, -10 ** 17))),
    ("0E+10^17+1", "decimal_add", ((0, 0, 10 ** 17), _ONE)),
    ("0E-10^17+0", "decimal_add", ((0, 0, -10 ** 17), (0, 0, 0))),
    ("1-0E+10^17", "decimal_sub", (_ONE, (0, 0, 10 ** 17))),
    ("neg_29d", "decimal_neg", (_OPERANDS["29d"],)),
    ("abs_-29d", "decimal_abs", ((1, 12345678901234567890123456789, 0),)),
    ("neg_12345E+999999", "decimal_neg", ((0, 12345, _MILLION),)),
    ("abs_-12345E+999999", "decimal_abs", ((1, 12345, _MILLION),)),
    ("neg_big", "decimal_neg", (_BIG,)),
    ("abs_tiny", "decimal_abs", ((1, 1, EMIN),)),
    # Division: the 29th digit an exact 5 (a tie, away from zero), after an
    # even digit and after an odd one (half-even took the first down), of
    # either sign; just below and just above a tie; ties that carry; results
    # that do not round; and the bounds.
    *_DIV_TIES,
    ("div_tie_after_odd", "decimal_div", ((0, 10 ** 28 + 15, 0), (0, 10, 0))),
    ("div_tie_after_even_2", "decimal_div", ((0, 10 ** 28 + 25, 0), (0, 10, 0))),
    ("div_tie_negative_after_odd", "decimal_div", ((1, 10 ** 28 + 15, 0), (0, 10, 0))),
    ("div_just_below_tie", "decimal_div", ((0, 10 ** 29 + 49, 0), (0, 100, 0))),
    ("div_just_below_tie_negative", "decimal_div", ((0, 10 ** 29 + 49, 0), (1, 100, 0))),
    ("div_above_tie", "decimal_div", ((0, 10 ** 29 + 51, 0), (0, 100, 0))),
    ("div_1/3", "decimal_div", (_ONE, (0, 3, 0))),
    ("div_2/3", "decimal_div", ((0, 2, 0), (0, 3, 0))),
    ("div_2.00/4", "decimal_div", ((0, 200, -2), (0, 4, 0))),
    ("div_1/16", "decimal_div", (_ONE, (0, 16, 0))),
    ("div_9.99..9/9", "decimal_div", ((0, 10 ** 28 - 1, 0), (0, 9, 0))),
    ("div_round_to_10^28", "decimal_div", ((0, 2 * 10 ** 28 - 1, 0), (0, 2, 0))),
    ("div_500d/7", "decimal_div", (_OPERANDS["-500d"], (0, 7, 0))),
    ("div_tiny/1", "decimal_div", (_TINY, _ONE)),
    ("div_0/1E-999999", "decimal_div", ((0, 0, 0), (0, 1, -_MILLION))),
    # The range is tested on the ROUNDED quotient: an exact quotient just
    # below 10^EMIN that 28 digits round up to it is in range (natively the
    # library's division tested first, and refused it), and one just below
    # 10^(EMAX+1) that rounds down stays in range.
    *_DIV_ROUNDS_INTO_RANGE,
]

#: The edge cells each host refuses, with what both say.
_REFUSED: list[tuple[str, str, tuple[Dec, ...]]] = [
    ("big*10", "decimal_mul", (_BIG, (0, 1, 1))),
    ("big*big", "decimal_mul", (_BIG, _BIG)),
    ("tiny*tiny", "decimal_mul", (_TINY, _TINY)),
    ("tiny*0.1", "decimal_mul", (_TINY, (0, 1, -1))),
    ("0E+max*10", "decimal_mul", ((0, 0, EMAX), (0, 1, 1))),
    ("big+big", "decimal_add", (_BIG, _BIG)),
    ("big-(-big)", "decimal_sub", (_BIG, (1, 99, EMAX - 1))),
    ("2^40_squarings", "decimal_mul",
     ((0, 1, 549755813888 * _MILLION), (0, 1, 549755813888 * _MILLION))),
    ("1E+10^17+1", "decimal_add", ((0, 1, 10 ** 17), _ONE)),
    ("big+tiny", "decimal_add", (_BIG, _TINY)),
    ("0E-10^17+1", "decimal_add", ((0, 0, -10 ** 17), _ONE)),
    ("1-1E-10^17", "decimal_sub", (_ONE, (0, 1, -10 ** 17))),
    ("div_big/0.1", "decimal_div", (_BIG, (0, 1, -1))),
    ("div_tiny/10", "decimal_div", (_TINY, (0, 1, 1))),
    ("div_0.0/1E+max", "decimal_div", ((0, 0, -1), (0, 1, EMAX))),
    # The exact sum's exponent is the smaller operand's, here 0, so the
    # value written at it takes 10^18 digits: adding a zero is no exception.
    ("big+0", "decimal_add", (_BIG, (0, 0, 0))),
    *_DIV_ROUNDS_OUT_OF_RANGE,
]


def _edge(name: str) -> tuple[Dec, ...]:
    """An edge cell's operands, by its id."""
    return next(args for cid, _, args in _EDGES if cid == name)


def _refusal(op: str, args: tuple[Dec, ...]) -> str:
    try:
        expected(op, args)
    except Refused as r:
        return r.message
    raise AssertionError(("the oracle returns a value", op, args))


# ---------------------------------------------------------------------------
# Running the cells
# ---------------------------------------------------------------------------


def program(lines: list[str]) -> str:
    body = "".join(f'  IO.print(string_concat({line}, "\\n"));\n' for line in lines)
    return (_PRELUDE + "\npublic fn main(@Unit -> @Unit)\n  requires(true)\n"
            "  ensures(true)\n  effects(<IO>)\n{\n" + body + "  ()\n}\n")


def _node(wasm: Path) -> dict[str, object]:
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False,
    )
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert isinstance(out, dict)
    return out


@functools.cache
def _compiled(src: str, name: str) -> pipeline.Compiled:
    compiled = pipeline.compile(src, file=f"{name}.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def run_native(src: str, name: str) -> pipeline.Ran:
    return pipeline.run(_compiled(src, name))


def run_browser(src: str, name: str, tmp: Path) -> dict[str, object]:
    wasm = tmp / f"{name}.wasm"
    wasm.write_bytes(_compiled(src, name).wasm_bytes)
    return _node(wasm)


def _matrix_lines() -> list[str]:
    return [_render(op, args) for _, op, args in _CELLS]


@functools.cache
def _matrix_native() -> list[str]:
    ran = run_native(program(_matrix_lines()), "decimal_matrix")
    assert ran.trap is None, ran.trap
    return ran.stdout.splitlines()


@functools.cache
def _matrix_browser(tmp: Path) -> list[str]:
    out = run_browser(program(_matrix_lines()), "decimal_matrix", tmp)
    assert not out.get("error"), out.get("error")
    return str(out["stdout"]).splitlines()


def _edge_program(index: int) -> str:
    """One edge cell, alone: a cell that stops its program stops no other."""
    _, op, args = _EDGES[index]
    return program([_render(op, args)])


def edge_native(index: int) -> str:
    ran = run_native(_edge_program(index), "decimal_edge")
    assert ran.trap is None, ran.trap
    return ran.stdout


def edge_browser(index: int, tmp: Path) -> str:
    out = run_browser(_edge_program(index), "decimal_edge", tmp)
    assert not out.get("error"), out.get("error")
    return str(out["stdout"])


def refused_native(op: str, args: tuple[Dec, ...]) -> tuple[str, str]:
    """The trap's kind and message, natively, where the cell must refuse."""
    ran = run_native(program([_render(op, args)]), "decimal_refused")
    assert ran.trap is not None, ("returned", ran.stdout)
    assert ran.trap.stdout == "", ran.trap.stdout
    return ran.trap.kind, str(ran.trap)


def refused_browser(op: str, args: tuple[Dec, ...], tmp: Path) -> tuple[str, str]:
    out = run_browser(program([_render(op, args)]), "decimal_refused", tmp)
    assert out.get("error"), ("returned", out.get("stdout"))
    assert out.get("stdout") == "", out.get("stdout")
    return str(out.get("trapKind")), str(out.get("error"))


# ---------------------------------------------------------------------------
# The oracle states the definition
# ---------------------------------------------------------------------------


class TestTheOracle:
    """Checks on the oracle that run no compiler."""

    def test_the_reported_values(self) -> None:
        assert to_text(o_add((0, 1, 28), _ONE)) == "10000000000000000000000000001"
        assert to_text(o_mul((0, 3333333333333333333333333333, -28), (0, 3, 0))) == (
            "0.9999999999999999999999999999")

    def test_division_is_twenty_eight_digits_a_tie_away_from_zero(self) -> None:
        assert to_text(o_div(_ONE, (0, 3, 0)) or _ONE) == "0.3333333333333333333333333333"
        assert to_text(o_div((0, 2, 0), (0, 3, 0)) or _ONE) == "0.6666666666666666666666666667"
        assert to_text(o_div((0, 10 ** 28 + 5, 0), (0, 10, 0)) or _ONE) == (
            "1000000000000000000000000001")
        assert to_text(o_div((1, 10 ** 28 + 5, 0), (0, 10, 0)) or _ONE) == (
            "-1000000000000000000000000001")
        assert to_text(o_div((0, 10 ** 28 + 15, 0), (0, 10, 0)) or _ONE) == (
            "1000000000000000000000000002")
        assert to_text(o_div((0, 10 ** 29 + 49, 0), (0, 100, 0)) or _ONE) == (
            "1000000000000000000000000000")
        assert to_text(o_div((0, 200, -2), (0, 4, 0)) or _ONE) == "0.50"
        assert to_text(o_div(_ONE, (0, 16, 0)) or _ONE) == "0.0625"
        assert o_div(_ONE, (0, 0, 3)) is None

    def test_the_text_form(self) -> None:
        cases = {
            (0, 1, 1999998): "1E+1999998", (0, 0, -2): "0.00", (1, 0, 0): "0",
            (0, 1, -8): "1E-8", (0, 1, -6): "0.000001", (0, 123, 2): "1.23E+4",
            (1, 25, -1): "-2.5", (0, 0, 3): "0E+3",
        }
        for x, text in cases.items():
            assert to_text(x) == text
            assert parse(text)[1:] == x[1:] and (parse(text)[0] == x[0] or x[1] == 0)

    def test_the_bounds(self) -> None:
        assert to_text(o_mul(_BIG, _ONE)) == "9.9E+999999999999999999"
        with pytest.raises(Refused):
            o_mul(_BIG, (0, 1, 1))
        with pytest.raises(Refused):
            o_mul(_TINY, (0, 1, -1))
        assert adjusted((0, 0, 7)) == 7


# ---------------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("index", range(len(_CELLS)), ids=[c[0] for c in _CELLS])
def test_native(index: int) -> None:
    _, op, args = _CELLS[index]
    out = _matrix_native()
    assert len(out) == len(_CELLS)
    assert out[index] == expected(op, args), _CELLS[index][0]


@_needs_node
def test_browser_matches_native_and_the_oracle(
    tmp_path_factory: pytest.TempPathFactory,
) -> None:
    browser = _matrix_browser(tmp_path_factory.getbasetemp())
    native = _matrix_native()
    wrong = [(cid, got, expected(op, args))
             for (cid, op, args), got in zip(_CELLS, browser, strict=True)
             if got != expected(op, args)]
    assert not wrong, wrong[:20]
    assert browser == native


@pytest.mark.parametrize("index", range(len(_EDGES)), ids=[e[0] for e in _EDGES])
def test_edge_native(index: int) -> None:
    _, op, args = _EDGES[index]
    assert edge_native(index) == expected(op, args) + "\n"


@_needs_node
@pytest.mark.parametrize("index", range(len(_EDGES)), ids=[e[0] for e in _EDGES])
def test_edge_browser(index: int, tmp_path: Path) -> None:
    _, op, args = _EDGES[index]
    assert edge_browser(index, tmp_path) == expected(op, args) + "\n"


@pytest.mark.parametrize("index", range(len(_REFUSED)), ids=[r[0] for r in _REFUSED])
def test_refused_native(index: int) -> None:
    _, op, args = _REFUSED[index]
    kind, message = refused_native(op, args)
    assert (kind, message) == ("host_error", _refusal(op, args))


@_needs_node
@pytest.mark.parametrize("index", range(len(_REFUSED)), ids=[r[0] for r in _REFUSED])
def test_refused_browser(index: int, tmp_path: Path) -> None:
    _, op, args = _REFUSED[index]
    kind, message = refused_browser(op, args, tmp_path)
    assert (kind, message) == ("host_error", _refusal(op, args))


# --- conversions -------------------------------------------------------------

_INT_EXTREMES = [0, 1, -1, 2 ** 63 - 1, -(2 ** 63), 10 ** 18]


def _from_int_lines() -> list[str]:
    return [f"show(decimal_from_int({n}))" if n >= 0 else
            f"show(decimal_from_int(0 - {-(n + 1)} - 1))" for n in _INT_EXTREMES]


_FLOAT_OPERANDS: dict[str, Dec] = {
    **_OPERANDS, "big": _BIG, "tiny": _TINY, "-big": (1, 99, EMAX - 1),
    "1E+308": (0, 1, 308), "1.8E+308": (0, 18, 307), "5E-324": (0, 5, -324),
    "2E-324": (0, 2, -324), "1E-1000": (0, 1, -1000),
    # Both ends decided by the one rounding to the nearest double, a tie to
    # even: below the smallest positive double is not always zero (3E-324
    # rounds to 5e-324); 2^-1075, halfway to it, goes to zero, a hair above
    # to 5e-324.  2^1024 - 2^970, halfway past the largest double, goes to
    # an infinity, a hair below it to the largest.
    "3E-324": (0, 3, -324),
    "2^-1075": (0, 5 ** 1075, -1075),
    "2^-1075+": (0, 5 ** 1075 * 10 + 1, -1076),
    "2^-1075-": (0, 5 ** 1075 * 10 - 1, -1076),
    "-(2^-1075+)": (1, 5 ** 1075 * 10 + 1, -1076),
    "2^1024-2^970": (0, 2 ** 1024 - 2 ** 970, 0),
    "2^1024-2^970-1": (0, 2 ** 1024 - 2 ** 970 - 1, 0),
    "2^1024-2^970+1": (0, 2 ** 1024 - 2 ** 970 + 1, 0),
    "-(2^1024-2^970)": (1, 2 ** 1024 - 2 ** 970, 0),
}

#: What the one rounding gives at each boundary cell, written here rather
#: than computed, so the oracle is held to it too.
_FLOAT_BOUNDARY_WANT = {
    "3E-324": 5e-324, "2^-1075": 0.0, "2^-1075+": 5e-324, "2^-1075-": 0.0,
    "-(2^-1075+)": -5e-324, "2^1024-2^970": float("inf"),
    "2^1024-2^970-1": 1.7976931348623157e308, "2^1024-2^970+1": float("inf"),
    "-(2^1024-2^970)": float("-inf"),
}


def _float_lines() -> list[str]:
    return [_render("decimal_to_float", (x,)) for x in _FLOAT_OPERANDS.values()]


def test_conversions_native() -> None:
    """`decimal_from_int` is exact at the `Int` extremes; `decimal_to_float`
    is the nearest double (it is a conversion that rounds, by its
    signature), an infinity past the doubles' range and a zero below it."""
    ran = run_native(program(_from_int_lines()), "decimal_from_int")
    assert ran.stdout.splitlines() == [str(n) for n in _INT_EXTREMES]
    ran = run_native(program(_float_lines()), "decimal_to_float")
    # `float` reads every spelling `float_to_string` prints, an infinity's
    # too; a zero prints without its sign, and `0.0 == -0.0`.
    got = [float(t) for t in ran.stdout.splitlines()]
    want = [o_to_float(x) for x in _FLOAT_OPERANDS.values()]
    assert got == want, list(zip(_FLOAT_OPERANDS, got, want))
    for name, value in _FLOAT_BOUNDARY_WANT.items():
        assert o_to_float(_FLOAT_OPERANDS[name]) == value, name
        assert got[list(_FLOAT_OPERANDS).index(name)] == value, name


@_needs_node
def test_conversions_browser_match_native(tmp_path: Path) -> None:
    for lines, name in ((_from_int_lines(), "decimal_from_int"),
                        (_float_lines(), "decimal_to_float")):
        out = run_browser(program(lines), name, tmp_path)
        assert not out.get("error"), out.get("error")
        assert str(out["stdout"]) == run_native(program(lines), name).stdout


# --- the exponent token of decimal_from_string --------------------------------

_STRINGS = {
    "1e+5000zeros": ("1e" + "0" * 5000, "1"),
    "1e-5000zeros": ("1e-" + "0" * 5000, "1"),
    "1e5000zeros1": ("1e" + "0" * 5000 + "1", "1E+1"),
    "1e999999": ("1e" + "0" * 4400 + "999999", "1E+999999"),
    "1e1000000": ("1e" + "0" * 4400 + "1000000", "None"),
    "1e-1000000": ("1e-" + "0" * 4400 + "1000000", "None"),
    "1e4400nines": ("1e" + "9" * 4400, "None"),
}


def _string_lines() -> list[str]:
    return [f'show_div(decimal_from_string("{text}"))' for text, _ in _STRINGS.values()]


def test_from_string_exponent_token_native() -> None:
    """The exponent token is bounded by its value, read from its digits,
    whatever its length: `1e` and 5,000 zeros is `1` on both hosts, where
    the Python host converted the token with `int()` and stopped at its
    4,300-digit limit (#1502's `decimal_from_string` row)."""
    ran = run_native(program(_string_lines()), "decimal_from_string")
    assert ran.trap is None, ran.trap
    assert ran.stdout.splitlines() == [want for _, want in _STRINGS.values()]


@_needs_node
def test_from_string_exponent_token_browser(tmp_path: Path) -> None:
    out = run_browser(program(_string_lines()), "decimal_from_string", tmp_path)
    assert not out.get("error"), out.get("error")
    assert str(out["stdout"]).splitlines() == [want for _, want in _STRINGS.values()]


# --- a million digits ---------------------------------------------------------

_MILLION_SRC = program([
    'show(decimal_add(d("1e999999"), d("1")))',
    'show(decimal_sub(d("1e999999"), d("1e-999999")))',
])
_MILLION_WANT = [
    "1" + "0" * 999998 + "1",
    "9" * 999999 + "." + "9" * 999999,
]


def test_a_million_digits_native() -> None:
    """A sum spanning a million digits holds every one (the oracle's text
    is built as text: Python will not print an integer that long)."""
    assert run_native(_MILLION_SRC, "decimal_million").stdout.splitlines() == _MILLION_WANT


@_needs_node
def test_a_million_digits_browser(tmp_path: Path) -> None:
    out = run_browser(_MILLION_SRC, "decimal_million", tmp_path)
    assert not out.get("error"), out.get("error")
    assert str(out["stdout"]).splitlines() == _MILLION_WANT


# --- inside a contract: the run-time check, and the verifier's verdict -------

_CONTRACT_SRC = _PRELUDE + """
private fn add_checked(@Decimal, @Decimal -> @Decimal)
  requires(true)
  ensures(decimal_eq(decimal_sub(@Decimal.result, @Decimal.0), @Decimal.1))
  effects(pure)
{
  decimal_add(@Decimal.1, @Decimal.0)
}

private fn mul_checked(@Decimal, @Decimal -> @Decimal)
  requires(true)
  ensures(decimal_eq(decimal_mul(@Decimal.1, @Decimal.0), @Decimal.result))
  effects(pure)
{
  decimal_mul(@Decimal.1, @Decimal.0)
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
""" + "".join(
    f"  IO.print(string_concat(show(add_checked({expr(_OPERANDS[a])}, "
    f'{expr(_OPERANDS[b])})), "\\n"));\n'
    for a in _OPERANDS for b in _OPERANDS
) + '  IO.print(show(mul_checked(d("1e28"), d("1.0000000000000000000000000001"))));\n' + """\
  ()
}
"""


def test_inside_a_postcondition_verifier_against_run() -> None:
    """`(a + b) - b == a` holds for every pair exactly where addition is
    exact: checked at run time, it passes every pair.  The verifier states
    nothing about a `Decimal` (an opaque handle to it), so the postcondition
    is Tier 3, never proved and never refuted: the run is its only judge."""
    verified = pipeline.verify(_CONTRACT_SRC, file="decimal_contract.vera")
    post = [o for o in verified.obligations
            if o.kind == "ensures" and "decimal_" in o.expr_text]
    assert post, [(o.kind, o.expr_text) for o in verified.obligations]
    assert {o.status for o in post} <= {"tier3", "timeout"}, [(o.kind, o.status) for o in post]
    ran = pipeline.run(_CONTRACT_SRC, file="decimal_contract.vera")
    assert ran.trap is None, ran.trap
    want = [to_text(o_add(_OPERANDS[b], _OPERANDS[a]))
            for a in _OPERANDS for b in _OPERANDS]
    want.append("10000000000000000000000000001")
    assert ran.stdout.splitlines() == want


#: The twin: a postcondition false at run time, which a sum rounded to 28
#: digits would have made true (`10^28 + 1` rounded is `10^28`).
_CONTRACT_FALSE_SRC = _PRELUDE + """
private fn add_absorbs(@Decimal, @Decimal -> @Decimal)
  requires(true)
  ensures(decimal_eq(@Decimal.result, @Decimal.1))
  effects(pure)
{
  decimal_add(@Decimal.1, @Decimal.0)
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(show(add_absorbs(d("1e28"), d("1"))));
  ()
}
"""


def test_inside_a_postcondition_a_false_one_stops_the_run() -> None:
    """The failing twin of the test above: the run-time check is compiled
    and fires, so the passing case's silence is the check holding, not the
    check missing.  Tier 3 again, and the run stops at the postcondition,
    before `main` prints."""
    verified = pipeline.verify(_CONTRACT_FALSE_SRC, file="decimal_contract_false.vera")
    post = [o for o in verified.obligations
            if o.kind == "ensures" and "decimal_eq" in o.expr_text]
    assert post and {o.status for o in post} <= {"tier3", "timeout"}, post
    ran = pipeline.run(_CONTRACT_FALSE_SRC, file="decimal_contract_false.vera")
    assert ran.trap is not None, ran.stdout
    assert ran.trap.kind == "contract_violation", ran.trap.kind
    message = str(ran.trap)
    assert "add_absorbs" in message and "ensures" in message.lower(), message
    assert "decimal_eq(@Decimal.result, @Decimal.1)" in message, message
    assert ran.stdout == ""


# --- routes ------------------------------------------------------------------


def test_no_route_folds_a_decimal() -> None:
    """Literal operands are not folded at compile time: every operation is
    a call to its host import, so the matrix's literal cells run on the
    hosts, the route the parameter cells take."""
    wat = _compiled(program(_matrix_lines()), "decimal_matrix").wat
    for op in ("decimal_add", "decimal_sub", "decimal_mul", "decimal_div",
               "decimal_neg", "decimal_abs", "decimal_compare", "decimal_eq"):
        assert f'(import "vera" "{op}"' in wat, op


def test_wasi_p2_hosts_no_decimal(tmp_path: Path) -> None:
    """`--target wasi-p2` hosts IO and Random alone: a program using
    `Decimal` is refused there (E908) rather than run with other rules."""
    src = tmp_path / "w.vera"
    src.write_text(program(['show(decimal_add(d("1e28"), d("1")))']), encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-m", "vera.cli", "compile", "--target", "wasi-p2",
         "-o", str(tmp_path / "w.wasm"), str(src)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert proc.returncode != 0
    assert "[E908]" in proc.stdout + proc.stderr
    assert "decimal_add" in proc.stdout + proc.stderr


# --- no Decimal is a NaN or an infinity --------------------------------------
#
# The hosts' branches for a non-finite Decimal (`round_places`' early return,
# the browser's `pyFloatRepr` NaN and infinity renderings, `decimalGet`'s
# refusal of a stored "NaN", `decimalAlloc` of raw text) are removed.  Their
# one producer was `decimal_from_float` of a NaN or an infinity, and the
# producers of a Decimal are these: `decimal_from_int` (an `Int`),
# `decimal_from_string` (the grammar refuses the special values),
# `decimal_from_float` (its precondition, checked in the module before the
# host is called), and the operations, each over finite operands.  The
# tests below show each producer refusing a non-finite input before a host
# makes one, on both hosts; were the removed branches reachable, one of them
# would return a value.

_NON_FINITE = {"nan": "nan()", "inf": "infinity()", "-inf": "0.0 - infinity()"}
_SPECIAL_TEXTS = ["NaN", "nan", "Infinity", "-Infinity", "inf", "sNaN", "-NaN"]


def _non_finite_program(f: str) -> str:
    return program([f"show(decimal_round(decimal_from_float({f}), 2))"])


@pytest.mark.parametrize("name", list(_NON_FINITE))
def test_no_decimal_is_made_from_a_non_finite_float_native(name: str) -> None:
    ran = run_native(_non_finite_program(_NON_FINITE[name]), "decimal_non_finite")
    assert ran.trap is not None, ran.stdout
    assert ran.trap.kind == "contract_violation", ran.trap.kind
    assert "decimal_from_float" in str(ran.trap)


@_needs_node
@pytest.mark.parametrize("name", list(_NON_FINITE))
def test_no_decimal_is_made_from_a_non_finite_float_browser(
    name: str, tmp_path: Path,
) -> None:
    out = run_browser(_non_finite_program(_NON_FINITE[name]), "decimal_non_finite", tmp_path)
    assert out.get("trapKind") == "contract_violation", out
    assert "decimal_from_float" in str(out.get("error"))
    assert out.get("stdout") == ""


def _special_lines() -> list[str]:
    return [f'show_div(decimal_from_string("{t}"))' for t in _SPECIAL_TEXTS]


def test_no_decimal_is_read_from_a_special_value_native() -> None:
    ran = run_native(program(_special_lines()), "decimal_special")
    assert ran.stdout.splitlines() == ["None"] * len(_SPECIAL_TEXTS)


@_needs_node
def test_no_decimal_is_read_from_a_special_value_browser(tmp_path: Path) -> None:
    out = run_browser(program(_special_lines()), "decimal_special", tmp_path)
    assert str(out["stdout"]).splitlines() == ["None"] * len(_SPECIAL_TEXTS)


# --- the native host past its memory, by a stand-in --------------------------
#
# Running a host out of memory in a test is not something a test can do
# cheaply or safely, so these replace the library's `Decimal` in the native
# runtime with a stand-in that raises `MemoryError` where the real one would
# when it cannot allocate the digits, and show the operation named, never a
# bare `host_error: MemoryError`.


class _OutOfMemory(decimal.Decimal):
    """A `Decimal` that cannot be printed, converted or compared: each
    raises `MemoryError`, as the library does when the digits do not fit."""

    def __str__(self) -> str:
        raise MemoryError

    def __float__(self) -> float:
        raise MemoryError

    def __lt__(self, other: object) -> bool:
        raise MemoryError

    def __eq__(self, other: object) -> bool:
        raise MemoryError

    __hash__ = decimal.Decimal.__hash__


def _cannot_construct(*_args: object) -> decimal.Decimal:
    raise MemoryError


@pytest.mark.parametrize("op, line", [
    ("decimal_to_string", "show(decimal_from_int(7))"),
    ("decimal_to_float", "float_to_string(decimal_to_float(decimal_from_int(7)))"),
    ("decimal_compare", "show_ord(decimal_compare(decimal_from_int(7), decimal_from_int(8)))"),
    ("decimal_eq", "show_bool(decimal_eq(decimal_from_int(7), decimal_from_int(8)))"),
    ("decimal_from_string", 'show_div(decimal_from_string("7"))'),
], ids=["to_string", "to_float", "compare", "eq", "from_string"])
def test_native_memory_error_is_named(
    op: str, line: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`decimal_from_int` builds the stand-in, which each operation then
    fails to read; `decimal_from_string` fails to construct."""
    stand_in = _cannot_construct if op == "decimal_from_string" else _OutOfMemory
    monkeypatch.setattr(native_decimal, "PyDecimal", stand_in)
    ran = pipeline.run(program([line]), file="decimal_memory.vera")
    assert ran.trap is not None, ran.stdout
    assert (ran.trap.kind, str(ran.trap)) == ("host_error", digits_message(op))


class _OutOfMemoryContext:
    """The exact context, past the host's memory: negation and absolute
    value copy their operand's digits, and raise `MemoryError` doing it."""

    def minus(self, _d: decimal.Decimal) -> decimal.Decimal:
        raise MemoryError

    def abs(self, _d: decimal.Decimal) -> decimal.Decimal:
        raise MemoryError


@pytest.mark.parametrize("op", ["decimal_neg", "decimal_abs"])
def test_native_memory_error_is_named_for_a_unary_operation(
    op: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A negation or an absolute value of a value the range holds is in
    the range, so the only refusal either has is the digits one, and it
    names the operation (`checked` is handed the name)."""
    monkeypatch.setattr(native_decimal, "_DECIMAL_EXACT_CTX", _OutOfMemoryContext())
    ran = pipeline.run(program([f"show({op}(decimal_from_int(7)))"]),
                       file="decimal_memory.vera")
    assert ran.trap is not None, ran.stdout
    assert (ran.trap.kind, str(ran.trap)) == ("host_error", digits_message(op))


def test_from_text_writes_a_long_exponent_token_as_its_value(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The library's pure-Python implementation (used where the C one is not
    built) converts an exponent token with `int()`, which stops at 4,300
    digits: `1e` and 5,000 zeros then `5` raised `ValueError` there.  The
    token is written as its value before the library reads the text."""
    import _pydecimal

    text = "1e" + "0" * 5000 + "5"
    assert native_decimal.from_text(text) == decimal.Decimal("1e5")
    monkeypatch.setattr(native_decimal, "PyDecimal", _pydecimal.Decimal)
    assert native_decimal.from_text(text) == _pydecimal.Decimal("1e5")
    assert native_decimal.from_text("-2.5E-" + "0" * 5000 + "3") == (
        _pydecimal.Decimal("-2.5E-3"))
    assert native_decimal.from_text("1e" + "0" * 5000 + "1000000") is None


# ---------------------------------------------------------------------------
# The reported instances and the edge cells that decide an answer
# ---------------------------------------------------------------------------


def _one(line: str) -> pipeline.Ran:
    return run_native(program([line]), "decimal_repro")


#: The upgrade note's example (changelog.d/+1978-decimal-exact.changed.md),
#: as written there.
_UPGRADE_NOTE_EXPR = ('decimal_to_string(decimal_add(option_unwrap_or('
                      'decimal_from_string("1e28"), decimal_from_int(0)), '
                      'decimal_from_int(1)))')


def test_repro_the_upgrade_note_example() -> None:
    """It printed `1.000000000000000000000000000E+28`."""
    assert _one(_UPGRADE_NOTE_EXPR).stdout == "10000000000000000000000000001\n"


def test_repro_ten_to_the_28_plus_one_is_exact() -> None:
    assert _one('show(decimal_add(d("1e28"), d("1")))').stdout == (
        "10000000000000000000000000001\n")


def test_repro_a_product_of_two_28_digit_values_has_every_digit() -> None:
    ran = _one('show(decimal_mul(d("1234567890123456789012345678"), '
               'd("1234567890123456789012345678")))')
    assert ran.stdout == f"{1234567890123456789012345678 ** 2}\n"


def test_repro_one_third_times_three() -> None:
    ran = _one('show(decimal_mul(d("0.3333333333333333333333333333"), d("3")))')
    assert ran.stdout == "0.9999999999999999999999999999\n"


def test_repro_neg_and_abs_are_exact() -> None:
    ran = run_native(program([
        'show(decimal_neg(d("12345678901234567890123456789")))',
        'show(decimal_abs(d("-12345678901234567890123456789")))',
        'show(decimal_neg(d("12345e999999")))',
        'show(decimal_abs(d("-12345e999999")))',
    ]), "decimal_repro")
    assert ran.trap is None, ran.trap
    assert ran.stdout.splitlines() == [
        "-12345678901234567890123456789", "12345678901234567890123456789",
        "-1.2345E+1000003", "1.2345E+1000003"]


#: The upgrade note's division example (changelog.d/+1978-decimal-exact.changed.md):
#: `10000000000000000000000000005 / 10`, and its negative, and the ties after
#: an odd digit and a carrying tie, which half-even rounded the same way.
_TIE_LINES = [_render("decimal_div", _edge(name)) for name in (
    "div_tie_after_even", "div_tie_negative_divisor", "div_tie_after_even_negative",
    "div_tie_after_odd",
    "div_tie_-..99.5_carries", "div_just_below_tie")]
_TIE_WANT = [
    "1000000000000000000000000001", "-1000000000000000000000000001",
    "-1000000000000000000000000001", "1000000000000000000000000002", "-1.000000000000000000000000000E+28",
    "1000000000000000000000000000"]


def test_repro_division_rounds_to_28_digits_a_tie_away_from_zero() -> None:
    """`10000000000000000000000000005 / 10` was `1000000000000000000000000000`
    (half-even); a tie goes away from zero now, as `round` and
    `decimal_round` take one."""
    assert run_native(program(_TIE_LINES), "decimal_repro").stdout.splitlines() == _TIE_WANT


@_needs_node
def test_repro_browser_division_rounds_a_tie_away_from_zero(tmp_path: Path) -> None:
    out = run_browser(program(_TIE_LINES), "decimal_repro", tmp_path)
    assert not out.get("error"), out.get("error")
    assert str(out["stdout"]).splitlines() == _TIE_WANT


def test_repro_an_exponent_past_the_range_is_named() -> None:
    """Natively this raised the library's `[<class 'decimal.Overflow'>]`."""
    assert refused_native("decimal_mul", (_BIG, (0, 1, 1))) == (
        "host_error", range_message("decimal_mul"))


def test_repro_an_underflow_is_named_not_a_zero() -> None:
    """Natively a product below the range went to `0E-…` without a sign."""
    assert refused_native("decimal_mul", (_TINY, (0, 1, -1))) == (
        "host_error", range_message("decimal_mul"))


def test_repro_a_sum_wider_than_a_host_holds_is_named() -> None:
    assert refused_native("decimal_add", ((0, 1, 10 ** 17), _ONE)) == (
        "host_error", digits_message("decimal_add"))


def test_repro_division_past_the_range_is_named() -> None:
    assert refused_native("decimal_div", (_BIG, (0, 1, -1))) == (
        "host_error", range_message("decimal_div"))


def test_repro_division_rounds_first_then_tests_the_range() -> None:
    """`1E-999999999999999999 / 1.00000000000000000000000000001`: the exact
    quotient is just below the range and rounds up into it.  Natively the
    library's division tested the range before it rounded and stopped the
    program; the browser returned the rounded value."""
    args = _DIV_ROUNDS_INTO_RANGE[0][2]
    ran = _one(_render("decimal_div", args))
    assert ran.trap is None, ran.trap
    assert ran.stdout == "1.000000000000000000000000000E-999999999999999999\n"
    assert ran.stdout == expected("decimal_div", args) + "\n"


@_needs_node
def test_repro_browser_division_rounds_first_then_tests_the_range(
    tmp_path: Path,
) -> None:
    args = _DIV_ROUNDS_INTO_RANGE[0][2]
    out = run_browser(program([_render("decimal_div", args)]), "decimal_repro", tmp_path)
    assert not out.get("error"), out.get("error")
    assert str(out["stdout"]) == "1.000000000000000000000000000E-999999999999999999\n"


#: `decimal_round` of `9.9E+999999999999999999`: to `-(EMAX - 1)` places it
#: is itself; to `-EMAX` places it carries to `1E+10^18`, past the range.
_ROUND_AT_THE_TOP = [
    _render("decimal_round", (_BIG,), -(EMAX - 1)),
    _render("decimal_round", (_BIG,), -EMAX),
]


def test_repro_decimal_round_can_carry_past_the_range() -> None:
    """Every `Int` is a place count `decimal_round` takes, and the rounding
    is exact; a result that carries past the range is refused by name."""
    assert _one(_ROUND_AT_THE_TOP[0]).stdout == "9.9E+999999999999999999\n"
    ran = _one(_ROUND_AT_THE_TOP[1])
    assert ran.trap is not None, ran.stdout
    assert (ran.trap.kind, str(ran.trap)) == ("host_error", range_message("decimal_round"))


@_needs_node
def test_repro_browser_decimal_round_can_carry_past_the_range(tmp_path: Path) -> None:
    out = run_browser(program([_ROUND_AT_THE_TOP[0]]), "decimal_repro", tmp_path)
    assert str(out["stdout"]) == "9.9E+999999999999999999\n"
    out = run_browser(program([_ROUND_AT_THE_TOP[1]]), "decimal_repro", tmp_path)
    assert (out.get("trapKind"), out.get("error")) == (
        "host_error", range_message("decimal_round"))


def test_repro_the_largest_exponent_holds() -> None:
    assert _one(_render("decimal_mul", (_BIG, _ONE))).stdout == "9.9E+999999999999999999\n"
    assert _one(_render("decimal_mul", (_TINY, _ONE))).stdout == "1E-999999999999999999\n"


def test_repro_a_long_exponent_token_reads() -> None:
    ran = _one(f'show_div(decimal_from_string("1e{"0" * 5000}"))')
    assert ran.trap is None, ran.trap
    assert ran.stdout == "1\n"


@_needs_node
def test_repro_browser_exponent_past_two_to_the_53(tmp_path: Path) -> None:
    """The browser held an exponent as a JS `Number`, so past 2^53 it lost
    the low digits: `10^(999999 * 2^38)` squared printed
    `1E+549755264132186100`, and `10^(999999 * 2^39)` squared, past the
    range, printed `1E+1099510528264372200` where the Python host raised
    the library's `Overflow`."""
    args = _edge("2^39_squarings")
    out = run_browser(program([_render("decimal_mul", args)]), "decimal_repro", tmp_path)
    assert str(out["stdout"]) == expected("decimal_mul", args) + "\n"
    assert str(out["stdout"]) == f"1E+{999999 * 2 ** 39}\n"


@_needs_node
def test_repro_browser_compare_across_a_wide_gap(tmp_path: Path) -> None:
    """The browser aligned the two coefficients before comparing, so
    `1E+10^17` against `2` asked for a BigInt of 10^17 digits and threw."""
    out = run_browser(program([
        _render("decimal_compare", ((0, 1, 10 ** 17), (0, 2, 0))),
        _render("decimal_add", ((0, 0, 10 ** 17), _ONE)),
    ]), "decimal_repro", tmp_path)
    assert not out.get("error"), out.get("error")
    assert str(out["stdout"]).splitlines() == ["Greater", "1"]


@_needs_node
def test_repro_browser_refusals_match_native(tmp_path: Path) -> None:
    for op, args in (("decimal_mul", (_BIG, (0, 1, 1))),
                     ("decimal_mul", (_TINY, (0, 1, -1))),
                     ("decimal_add", ((0, 1, 10 ** 17), _ONE))):
        assert refused_browser(op, args, tmp_path) == refused_native(op, args)


@_needs_node
def test_repro_browser_ten_to_the_28_plus_one(tmp_path: Path) -> None:
    out = run_browser(program(['show(decimal_add(d("1e28"), d("1")))']),
                      "decimal_repro", tmp_path)
    assert str(out["stdout"]) == "10000000000000000000000000001\n"
