"""Class instrument: the `decimal_*` built-ins are the module's own (#1731,
spec §9.7.2).

The class is every input on which a `Decimal` function could give a result
other than the one spec §9.7.2 decides, or a different one on one target than
on another.  The functions are Vera source in `vera/library/decimal.vera`,
compiled into the module, so no host holds a `Decimal`; the instrument holds
the one implementation to the spec on the native runtime, in Node (the browser
runtime) and as a WASI 0.2 component.

Every value cell runs through one driver program, compiled once, and the
outputs are compared byte for byte with `tests/decimal_spec_oracle.py`, the
section's rules in Python integers and fractions.  Each `Decimal` a cell makes
is printed with its sign beside it, read through `decimal_to_float`, because
the text of a zero drops it.  The cells:

* **pairs**: the six binary operations over every ordered pair of
  `_OPERANDS` (zeros of both signs and of a scale, one digit, 28, 29, 60 and
  500 digits, exponents of both signs), and the unary ones over each;
* **limb edges**: all-nines and powers of ten either side of each multiple of
  nine digits, where a carry, a borrow or a trimmed limb would show;
* **scaling**: exponents 0 to 19 apart, so a coefficient is written across
  two limb boundaries;
* **rounding**: values against place counts from -40 to 40 and the two ends
  of `Int`;
* **texts**: the grammar's edges, its six white-space characters and no
  others, and the exponent token by value;
* **conversions** at the placement thresholds and at `Float64`'s two ends;
* **edges**: exponents at the range's ends, and division's ties;
* **generated** arithmetic, rounding, reading and printing, seeded.

A refusal stops its program, so each runs alone: the range's, which is one
contract stated in one place, and a result wider than memory, which is
`heap_exhausted`.  The cost gates count work, never time.
"""

from __future__ import annotations

import base64
import functools
import json
import random
import re
import struct
import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

from tests import decimal_spec_oracle as oracle
from tests import pipeline
from tests.decimal_spec_oracle import EMAX, EMIN, Dec, OutOfRange, TooManyDigits
from tests.kept import kept
from tests.node_helpers import needs_node, run_harness
from tests.test_html_in_module_1731 import (
    _compiled, _hosts, _stdin, _wasi_proc,
)

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/decimal.vera",
    "vera/abilities.py",
    "vera/prelude.py",
    "vera/typed.py",
    "vera/wasm/calls_handlers.py",
])

# ---------------------------------------------------------------------------
# The driver
# ---------------------------------------------------------------------------

_HELPERS = """
private fn d(@String -> @Decimal)
  requires(true)
  ensures(true)
  effects(pure)
{
  option_unwrap_or(decimal_from_string(@String.0), decimal_from_int(999))
}

private fn num(@String -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  result_unwrap_or(parse_int(@String.0), 999)
}

-- 10 to the @Nat.0, or to minus it (@String.0 the sign of a literal's
-- exponent), by squaring: every factor is one a literal writes.
private fn power(@String, @Nat -> @Decimal)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 <= 999999 then {
    d(string_join(["1e", @String.0, nat_to_string(@Nat.0)], ""))
  } else {
    let @Decimal = power(@String.0, @Nat.0 / 2);
    decimal_mul(decimal_mul(@Decimal.0, @Decimal.0),
      d(string_join(["1e", @String.0, nat_to_string(@Nat.0 % 2)], "")))
  }
}

-- The value @String.1 (a signed coefficient) times 10 to the @String.0.
private fn mk(@String, @String -> @Decimal)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = num(@String.0);
  if @Int.0 >= -999999 && @Int.0 <= 999999 then {
    d(string_join([@String.1, "e", @String.0], ""))
  } else {
    decimal_mul(d(@String.1), power(if @Int.0 < 0 then { "-" } else { "" }, abs(@Int.0)))
  }
}

private fn float_sign(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Float64.0 < 0.0 || (@Float64.0 == 0.0 && 1.0 / @Float64.0 < 0.0) then { " -" } else { " +" }
}

-- The text and the sign, which a zero's text drops.
private fn sd(@Decimal -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat(decimal_to_string(@Decimal.0), float_sign(decimal_to_float(@Decimal.0)))
}

private fn so(@Option<Decimal> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Option<Decimal>.0 {
    Some(@Decimal) -> sd(@Decimal.0),
    None -> "None"
  }
}

private fn sf(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat(float_to_string(@Float64.0), float_sign(@Float64.0))
}

private fn finite(@Float64 -> @Float64)
  requires(true)
  ensures(!float_is_nan(@Float64.result) && !float_is_infinite(@Float64.result))
  effects(pure)
{
  if float_is_nan(@Float64.0) || float_is_infinite(@Float64.0) then { 999.0 } else { @Float64.0 }
}

private fn unary(@String, @Decimal, @Int -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @String.0 {
    "neg" -> sd(decimal_neg(@Decimal.0)),
    "abs" -> sd(decimal_abs(@Decimal.0)),
    "round" -> sd(decimal_round(@Decimal.0, @Int.0)),
    "to_float" -> sf(decimal_to_float(@Decimal.0)),
    "show" -> string_concat(show(@Decimal.0), show(Some([@Decimal.0]))),
    _ -> sd(@Decimal.0)
  }
}

private fn binary(@String, @Decimal, @Decimal -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @String.0 {
    "add" -> sd(decimal_add(@Decimal.1, @Decimal.0)),
    "sub" -> sd(decimal_sub(@Decimal.1, @Decimal.0)),
    "mul" -> sd(decimal_mul(@Decimal.1, @Decimal.0)),
    "div" -> so(decimal_div(@Decimal.1, @Decimal.0)),
    "compare" -> show(decimal_compare(@Decimal.1, @Decimal.0)),
    _ -> show(decimal_eq(@Decimal.1, @Decimal.0))
  }
}

-- `op coefficient exponent [coefficient exponent | places]`, or
-- `text <base64>`, `int <n>`, `float <digits>`.
private fn one(@Array<String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if array_length(@Array<String>.0) == 2 then {
    match @Array<String>.0[0] {
      "text" -> so(decimal_from_string(result_unwrap_or(base64_decode(@Array<String>.0[1]), "bad"))),
      "int" -> sd(decimal_from_int(num(@Array<String>.0[1]))),
      _ -> sd(decimal_from_float(finite(result_unwrap_or(parse_float64(@Array<String>.0[1]), 999.0))))
    }
  } else {
    if array_length(@Array<String>.0) == 4 then {
      unary(@Array<String>.0[0], mk(@Array<String>.0[1], @Array<String>.0[2]), num(@Array<String>.0[3]))
    } else {
      if array_length(@Array<String>.0) == 5 then {
        binary(@Array<String>.0[0], mk(@Array<String>.0[1], @Array<String>.0[2]), mk(@Array<String>.0[3], @Array<String>.0[4]))
      } else {
        "bad line"
      }
    }
  }
}
"""

DRIVER = _HELPERS + """
private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    IO.print(string_concat(one(string_split(result_unwrap_or(IO.read_line(()), ""), " ")), "\\n"));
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

#: One cell: the operation, its operands, and `decimal_round`'s places or the
#: text, `Int` or `Float64` a construction takes.
Cell = tuple[str, tuple[Dec, ...], object]


def _dec(x: Dec) -> str:
    return f"{'-' if x[0] else ''}{x[1]} {x[2]}"


def _line(cell: Cell) -> str:
    op, args, extra = cell
    if op == "text":
        assert isinstance(extra, str)
        return "text " + base64.b64encode(extra.encode("utf-8")).decode("ascii")
    if op == "int":
        return f"int {extra}"
    if op == "float":
        return f"float {extra!r}"
    if len(args) == 1:
        return f"{op} {_dec(args[0])} {extra if op == 'round' else 0}"
    return f"{op} {_dec(args[0])} {_dec(args[1])}"


def _shown(x: Dec | None) -> str:
    return "None" if x is None else f"{oracle.to_text(x)} {'-' if x[0] else '+'}"


def _expected(cell: Cell) -> str:
    """The section's answer; raises `Refused` where the program stops."""
    op, args, extra = cell
    if op == "text":
        assert isinstance(extra, str)
        return _shown(oracle.o_from_string(extra))
    if op == "int":
        assert isinstance(extra, int)
        return _shown(oracle.o_from_int(extra))
    if op == "float":
        assert isinstance(extra, float)
        return _shown(oracle.o_from_float(extra))
    if op == "round":
        assert isinstance(extra, int)
        return _shown(oracle.o_round(args[0], extra))
    if op == "compare":
        return oracle.o_compare(*args)
    if op == "eq":
        return "true" if oracle.o_compare(*args) == "Equal" else "false"
    if op == "show":
        text = oracle.to_text(args[0])
        return f"{text}Some([{text}])"
    if op == "id":
        return _shown(args[0])
    made = {"add": oracle.o_add, "sub": oracle.o_sub, "mul": oracle.o_mul,
            "div": oracle.o_div, "neg": oracle.o_neg, "abs": oracle.o_abs}[op]
    return _shown(made(*args))  # type: ignore[operator]


def _agrees(cell: Cell, got: str) -> bool:
    """Whether *got* is the section's answer.  A `Float64` is compared by its
    value and its sign, since how one prints is spec §9.6.11's."""
    if cell[0] != "to_float":
        return got == _expected(cell)
    value, sign = got.split(" ")
    want = oracle.o_to_float(cell[1][0])
    return (float(value) == want
            and (sign == "-") == (struct.pack(">d", want)[0] >= 0x80))


# ---------------------------------------------------------------------------
# The cells
# ---------------------------------------------------------------------------

_OPERANDS: dict[str, Dec] = {
    "0": (0, 0, 0),
    "-0": (1, 0, 0),
    "0.00": (0, 0, -2),
    "-0.00": (1, 0, -2),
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
    "-500d": (1, int("1234567890" * 50), -250),
}

_BINARY = ("add", "sub", "mul", "div", "compare", "eq")

_BIG = (0, 99, EMAX - 1)        # 9.9E+999999999999999999, the largest adjusted
_TINY = (0, 1, EMIN)            # 1E-999999999999999999, the smallest
_ONE = (0, 1, 0)
_MILLION = 10 ** 6 - 1          # 999999, the largest literal exponent
_MAX28 = (0, 10 ** 28 - 1, EMAX - 27)  # 9.99…9E+999999999999999999, 28 nines
_D28 = _OPERANDS["28d"]
_FAR = 10 ** 17

#: (id, operation, operands): the exponents at the range's ends, and
#: division's ties, carries, exact quotients and bounds.
_EDGES: list[tuple[str, str, tuple[Dec, ...]]] = [
    ("10^28+1", "add", ((0, 1, 28), _ONE)),
    ("10^28-1", "sub", ((0, 1, 28), _ONE)),
    ("28d*28d", "mul", (_D28, _D28)),
    ("a third times three", "mul", ((0, 3333333333333333333333333333, -28), (0, 3, 0))),
    ("cancel to one digit", "sub", ((0, 12345678901234567890123456789012345, -5),
                                    (0, 12345678901234567890123456789012344, -5))),
    ("1E+999999*1E+999999", "mul", ((0, 1, _MILLION), (0, 1, _MILLION))),
    ("1E-999999*1E-999999", "mul", ((0, 1, -_MILLION), (0, 1, -_MILLION))),
    ("big*1", "mul", (_BIG, _ONE)),
    ("tiny*1", "mul", (_TINY, _ONE)),
    ("0 over 1E+max", "div", ((0, 0, 0), (0, 1, EMAX))),
    ("near max*1", "mul", ((0, 5, EMAX - 3), (0, 2, 2))),
    ("2^39 squarings", "mul", ((0, 1, 2 ** 38 * _MILLION), (0, 1, 2 ** 38 * _MILLION))),
    ("big against 1", "compare", (_BIG, _ONE)),
    ("1 against tiny", "compare", (_ONE, _TINY)),
    ("big against tiny", "compare", (_BIG, _TINY)),
    ("1E+10^17 against 2", "compare", ((0, 1, _FAR), (0, 2, 0))),
    ("-1E+10^17 against -2", "compare", ((1, 1, _FAR), (1, 2, 0))),
    ("1E+10^17 is 2", "eq", ((0, 1, _FAR), (0, 2, 0))),
    ("0E+10^17 is 0E-10^17", "eq", ((0, 0, _FAR), (1, 0, -_FAR))),
    ("0E+10^17+1", "add", ((0, 0, _FAR), _ONE)),
    ("0E-10^17+0", "add", ((0, 0, -_FAR), (0, 0, 0))),
    ("1-0E+10^17", "sub", (_ONE, (0, 0, _FAR))),
    ("neg 12345E+999999", "neg", ((0, 12345, _MILLION),)),
    ("abs -12345E+999999", "abs", ((1, 12345, _MILLION),)),
    ("neg big", "neg", (_BIG,)),
    ("abs tiny", "abs", ((1, 1, EMIN),)),
    ("big to float", "to_float", (_BIG,)),
    ("tiny to float", "to_float", (_TINY,)),
    # The quotient's 29th digit an exact 5: after an even digit, after an odd
    # one, of either sign, and carrying into a new digit.
    ("tie after even", "div", ((0, 10 ** 28 + 5, 0), (0, 10, 0))),
    ("tie after even, negative", "div", ((1, 10 ** 28 + 5, 0), (0, 10, 0))),
    ("tie, negative divisor", "div", ((0, 10 ** 28 + 5, 0), (1, 10, 0))),
    ("tie in a fraction", "div", ((0, 10 ** 28 + 5, -28), _ONE)),
    ("tie ..98.5", "div", ((0, 10 ** 29 - 15, 0), (0, 10, 0))),
    ("tie ..99.5 carries", "div", ((1, 2 * 10 ** 28 - 1, 0), (0, 2, 0))),
    ("tie after odd", "div", ((0, 10 ** 28 + 15, 0), (0, 10, 0))),
    ("just below a tie", "div", ((0, 10 ** 29 + 49, 0), (0, 100, 0))),
    ("just above a tie", "div", ((0, 10 ** 29 + 51, 0), (0, 100, 0))),
    ("1/3", "div", (_ONE, (0, 3, 0))),
    ("2/3", "div", ((0, 2, 0), (0, 3, 0))),
    ("2.00/4", "div", ((0, 200, -2), (0, 4, 0))),
    ("1/16", "div", (_ONE, (0, 16, 0))),
    ("100/1", "div", ((0, 100, 0), _ONE)),
    ("1E+40/1", "div", ((0, 10 ** 40, 0), _ONE)),
    ("9.99..9/9", "div", ((0, 10 ** 28 - 1, 0), (0, 9, 0))),
    ("tiny/1", "div", (_TINY, _ONE)),
    ("0/1E-999999", "div", ((0, 0, 0), (0, 1, -_MILLION))),
    # The range is tested on the rounded quotient.
    ("tiny over a hair more than 1", "div", (_TINY, (0, 10 ** 29 + 1, -29))),
    ("2 tiny over a hair more than 2", "div", ((0, 2, EMIN), (0, 2 * 10 ** 28 + 1, -28))),
    ("max28 over a hair less than 1", "div", (_MAX28, (0, 10 ** 29 - 4, -29))),
    # A divisor whose first limb is 1 and a dividend that makes the quotient
    # digit's first estimate too large.
    ("estimate too large", "div", ((0, 10 ** 45 - 1, 0), (0, 10 ** 18 + 999999999, 0))),
    ("estimate too large, wide", "div",
     ((0, 5 * 10 ** 62, 0), (0, 5 * 10 ** 35 - 1, 0))),
]

#: The cells whose result is past the range (spec §9.7.2, Bounds).
_PAST_RANGE: list[tuple[str, str, tuple[Dec, ...], object]] = [
    ("big*10", "mul", (_BIG, (0, 1, 1)), None),
    ("big*big", "mul", (_BIG, _BIG), None),
    ("tiny*tiny", "mul", (_TINY, _TINY), None),
    ("tiny*0.1", "mul", (_TINY, (0, 1, -1)), None),
    ("0E+max*10", "mul", ((0, 0, EMAX), (0, 1, 1)), None),
    ("big+big", "add", (_BIG, _BIG), None),
    ("big-(-big)", "sub", (_BIG, (1, 99, EMAX - 1)), None),
    ("2^40 squarings", "mul", ((0, 1, 2 ** 39 * _MILLION), (0, 1, 2 ** 39 * _MILLION)), None),
    ("big/0.1", "div", (_BIG, (0, 1, -1)), None),
    ("tiny/10", "div", (_TINY, (0, 1, 1)), None),
    ("0.0/1E+max", "div", ((0, 0, -1), (0, 1, EMAX)), None),
    ("tiny over a bit more than 1", "div", (_TINY, (0, 10 ** 27 + 1, -27)), None),
    ("max28 over a bit less than 1", "div", (_MAX28, (0, 10 ** 29 - 6, -29)), None),
    ("29 nines at the top over 1", "div", ((0, 10 ** 29 - 1, EMAX - 28), _ONE), None),
    ("rounding carries past the top", "round", (_BIG,), -EMAX),
]

#: The cells whose exact result is wider than any memory.
_TOO_WIDE: list[tuple[str, str, tuple[Dec, ...], object]] = [
    ("1E+10^17+1", "add", ((0, 1, _FAR), _ONE), None),
    ("big+tiny", "add", (_BIG, _TINY), None),
    ("0E-10^17+1", "add", ((0, 0, -_FAR), _ONE), None),
    ("1-1E-10^17", "sub", (_ONE, (0, 1, -_FAR)), None),
    # Adding a zero is no exception: the sum is written at the smaller
    # exponent, here 0, where the value takes 10^18 digits.
    ("big+0", "add", (_BIG, (0, 0, 0)), None),
]

_TEXTS = [
    "0", "-0", "+0", "0.00", "-0.00", "00012", "1.", ".5", "-.5", "+.5", ".",
    "1e5", "1E5", "1e+5", "1e-5", "1e", "1e+", "e5", "1.5e-7", "-1.5E+7",
    "1_000", "NaN", "nan", "sNaN", "Infinity", "inf", "-Infinity", "+", "-",
    "", " ", " 1", "1 ", "\t1\n", "\x0b1\x0c", "\r1", "\u00a01", "1\u00a0",
    "\u20031", "\ufeff1", "\u00851", "1\u2028", "\u0661", "1\u0662", "\uff11",
    "\x1c1", "1\x1f", "\x081", "1\x0e", "1e999999", "1e-999999", "1e1000000",
    "1e-1000000", "1e0000000000000000999999", "1e00000000000000001000000",
    "123456789012345678901234567890.123456789", "0e999999", "0e-999999",
    "-0e5", "1.0", "1.000", "100", "1e2", "0.000001", "0.0000001",
    "1234.5e-3", "12 34", "1..2", "1.2.3", "--1", "+-1", "0x10", "1e5.5",
    "1d5", "1,5", "1e+-5", "\x001", "1\x00", " \t\n\x0b\x0c\r1\r\x0c\x0b\n\t ",
    ".e5", "+.e1", "5.e1", "1e 5", "1 e5", "- 1", "000000000000000000001",
    "0." + "0" * 30 + "1", "1" + "0" * 30, "/", ":", "1:", "1/", "1e/", "1e:",
    "1f5", "1D5",
    # A space some library's trim takes and the grammar does not.
    *(chr(c) + "1.5" for c in (0x1D, 0x1E, 0x85, 0xA0, 0x1680, 0x2000, 0x2029,
                               0x202F, 0x205F, 0x3000, 0xFEFF)),
    *("1.5" + chr(c) for c in (0x1C, 0x1D, 0x1E, 0x85, 0x1680, 0x2000, 0x2029,
                               0x202F, 0x205F, 0x3000, 0xFEFF)),
    "1e" + "0" * 5000, "1e-" + "0" * 5000, "1e" + "0" * 5000 + "1",
    "1e" + "0" * 4400 + "999999", "1e" + "0" * 4400 + "1000000",
    "1e-" + "0" * 4400 + "1000000", "1e" + "9" * 4400,
]

_FLOATS = [
    0.0, -0.0, 0.1, 0.5, 1.0, 100.0, 1e15, 1.5e15, 9999999999999998.0, 1e16,
    1.5e16, 1e17, 1e21, 1e22, 1e-3, 1e-4, 1.5e-4, 9.99e-5, 1e-5, 1e-7, 5e-324,
    2.2250738585072014e-308, 1.7976931348623157e308, 123456.789,
    0.30000000000000004, -2.5, 1e100, 1.234e-300, -1e16, 1e23,
    1234567890123456.0,
]

_TO_FLOAT: dict[str, Dec] = {
    "1.8E+308": (0, 18, 307), "1E+308": (0, 1, 308), "5E-324": (0, 5, -324),
    "3E-324": (0, 3, -324), "2E-324": (0, 2, -324), "1E-1000": (0, 1, -1000),
    "-1E-1000": (1, 1, -1000), "-1E+1000": (1, 1, 1000),
    # 2^-1075 is halfway from zero to the smallest double, and 2^1024 - 2^970
    # halfway past the largest: each tie, and a hair either side.
    "2^-1075": (0, 5 ** 1075, -1075),
    "2^-1075+": (0, 5 ** 1075 * 10 + 1, -1076),
    "2^-1075-": (0, 5 ** 1075 * 10 - 1, -1076),
    "-(2^-1075+)": (1, 5 ** 1075 * 10 + 1, -1076),
    "2^1024-2^970": (0, 2 ** 1024 - 2 ** 970, 0),
    "2^1024-2^970-1": (0, 2 ** 1024 - 2 ** 970 - 1, 0),
    "-(2^1024-2^970)": (1, 2 ** 1024 - 2 ** 970, 0),
    "2^53+1": (0, 2 ** 53 + 1, 0), "2^53+0.5": (0, 2 ** 53 * 10 + 5, -1),
}

_INTS = [0, 1, -1, 42, 10 ** 9 - 1, 10 ** 9, -(10 ** 9), 10 ** 18,
         2 ** 63 - 1, -(2 ** 63 - 1), -(2 ** 63)]

_ROUNDED: dict[str, Dec] = {
    text: value for text in (
        "2.5", "-2.5", "0.125", "15", "1250", "1.5", "1E+30", "0", "-0",
        "-0.4", "0.4", "0.5", "0.00000001", "123.456", "-999.995", "9.995",
        "1E-30", "0.0", "0E+5", "0E-40", "9.99", "99999999.95", "999999999.5",
        "1.000", "-9045.884547569222070466385482544540", "1.23E+20",
        "4999999999999999999999999999.5", "50", "49", "1E-28", "5E-28",
    ) if (value := oracle.o_from_string(text)) is not None}

_PLACES = (-(2 ** 63), -EMAX - 1, -40, -30, -28, -27, -9, -3, -1, 0, 1, 2, 3, 8, 9,
           27, 28, 29, 40, EMAX + 1, 2 ** 63 - 1)

_LIMB_DIGITS = (8, 9, 10, 17, 18, 19, 26, 27, 28)
_LIMB_EDGES: dict[str, Dec] = {
    **{f"{k} nines": (0, 10 ** k - 1, 0) for k in _LIMB_DIGITS},
    **{f"10^{k}": (0, 10 ** k, 0) for k in _LIMB_DIGITS},
}


def _generated(seed: int) -> dict[str, Cell]:
    rng = random.Random(seed)

    def dec(top: int = 40) -> Dec:
        k = rng.choice([0, 1, 2, 5, 9, 10, 18, 27, 28, 29, 36, 40, 90])
        c = 0 if k == 0 else rng.randint(10 ** (k - 1), 10 ** k - 1)
        if rng.random() < 0.2:
            c *= 10 ** rng.randint(1, 12)
        if rng.random() < 0.1:  # a zero limb inside
            c = c * 10 ** 18 + rng.randint(0, 10 ** 9 - 1)
        return (rng.randint(0, 1), c, rng.randint(-top, top))

    cells: dict[str, Cell] = {}
    for i in range(700):
        a, b = dec(), dec()
        if rng.random() < 0.1:
            b = (rng.randint(0, 1), a[1] * 10 ** 3, a[2] - 3)
        cells[f"generated {seed}.{i} arithmetic"] = (rng.choice(_BINARY), (a, b), None)
    for i in range(300):
        cells[f"generated {seed}.{i} rounding"] = ("round", (dec(),), rng.randint(-45, 45))
    for i in range(150):
        cells[f"generated {seed}.{i} printing"] = (rng.choice(("id", "show", "neg", "abs")), (dec(9),), None)
        cells[f"generated {seed}.{i} to float"] = ("to_float", (dec(330),), None)
    for i in range(150):
        bits = rng.getrandbits(64)
        if (bits >> 52) & 0x7FF == 0x7FF:
            bits ^= 1 << 62
        cells[f"generated {seed}.{i} from float"] = (
            "float", (), struct.unpack("<d", struct.pack("<Q", bits))[0])
    alphabet = "0123456789.eE+- \t_"
    for i in range(200):
        text = "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 8)))
        cells[f"generated {seed}.{i} text"] = ("text", (), text)
    return cells


@functools.cache
def _cells() -> dict[str, Cell]:
    cells: dict[str, Cell] = {}
    for op in _BINARY:
        for a, x in _OPERANDS.items():
            for b, y in _OPERANDS.items():
                cells[f"{op} of {a} and {b}"] = (op, (x, y), None)
    for op in ("neg", "abs", "id", "show", "to_float"):
        for a, x in _OPERANDS.items():
            cells[f"{op} of {a}"] = (op, (x,), None)
    for op in ("add", "sub", "mul", "div", "compare"):
        for a, x in _LIMB_EDGES.items():
            for b, y in _LIMB_EDGES.items():
                cells[f"limb edge, {op} of {a} and {b}"] = (op, (x, y), None)
    for k in range(20):
        for c in (1, 10 ** 18 - 1):
            for op in ("add", "sub", "compare"):
                cells[f"scaling by {k}, {op} of {c}"] = (op, ((0, c, k), (0, 987654321, 0)), None)
    for a, x in _ROUNDED.items():
        for n in _PLACES:
            cells[f"round of {a} to {n}"] = ("round", (x,), n)
    for c in (0, 1, 12, 123456789, 10 ** 27 + 7):
        for e in (-30, -10, -8, -7, -6, -5, -1, 0, 1, 2, 5, 20, 40):
            for s in (0, 1):
                cells[f"print of {'-' * s}{c}e{e}"] = ("id", ((s, c, e),), None)
    for i, text in enumerate(_TEXTS):
        cells[f"text {i}"] = ("text", (), text)
    for f in _FLOATS:
        cells[f"from float {f!r}"] = ("float", (), f)
    for name, x in _TO_FLOAT.items():
        cells[f"to float {name}"] = ("to_float", (x,), None)
    for n in _INTS:
        cells[f"from int {n}"] = ("int", (), n)
    for name, op, args in _EDGES:
        cells[f"edge, {name}"] = (op, args, None)
    for seed in (1, 2, 3):
        cells.update(_generated(seed))
    return cells


@kept
def _outputs(tmp: str) -> dict[str, dict[str, str]]:
    cells = _cells()
    lines = [_line(c) for c in cells.values()]
    hosts = _hosts(DRIVER, "decimal_driver.vera", _stdin(lines), len(lines), Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(cells)}


@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _outputs(str(tmp_path_factory.mktemp("decimal_in_module")))


@pytest.mark.parametrize("name", list(_cells()))
def test_cell(name: str, outputs: dict[str, dict[str, str]]) -> None:
    """Every target gives the section's answer, and the same bytes."""
    got = outputs[name]
    cell = _cells()[name]
    assert len(set(got.values())) == 1, (name, got)
    assert all(_agrees(cell, text) for text in got.values()), (name, got)


@needs_node
def test_the_browser_leg_ran(outputs: dict[str, dict[str, str]]) -> None:
    assert all(set(got) == {"native", "browser", "wasi"} for got in outputs.values())


# ---------------------------------------------------------------------------
# The refusals
# ---------------------------------------------------------------------------

#: The range, as the one contract that states it prints it (spec §9.7.2,
#: Bounds): the same text whichever operation the program called.
RANGE_VIOLATION = (
    "Precondition violation in vera_decimal_in_range(@Decimal, @VeraDecimalExponent -> @Decimal)\n"
    "  requires(@VeraDecimalExponent.0 >= -999999999999999999 && "
    "@VeraDecimalExponent.0 <= 999999999999999999) failed")

_REFUSED = {
    **{name: ("contract_violation", OutOfRange, (op, args, extra))
       for name, op, args, extra in _PAST_RANGE},
    **{name: ("heap_exhausted", TooManyDigits, (op, args, extra))
       for name, op, args, extra in _TOO_WIDE},
}


def _stops(cell: Cell, tmp: Path, host: str) -> tuple[str, str]:
    """The trap's kind and message where the cell, alone, stops its program."""
    stdin = _stdin([_line(cell)])
    if host == "native":
        ran = pipeline.run(_compiled(DRIVER, "decimal_driver.vera"), stdin=stdin, budget_s=300)
        assert ran.trap is not None, ("returned", ran.stdout)
        return ran.trap.kind, str(ran.trap)
    if host == "browser":
        wasm = tmp / "decimal_driver.wasm"
        wasm.write_bytes(_compiled(DRIVER, "decimal_driver.vera").wasm_bytes)
        out = json.loads(run_harness(wasm, stdin=stdin).stdout)
        assert out.get("error"), ("returned", out.get("stdout"))
        return str(out["trapKind"]), str(out["error"])
    proc = _wasi_proc(DRIVER, "decimal_driver.vera", stdin, tmp, "--json")
    [diag] = json.loads(proc.stdout)["diagnostics"]
    return str(diag.get("trap_kind")), str(diag["description"])


@pytest.mark.parametrize("host", ["native", pytest.param("browser", marks=needs_node), "wasi"])
@pytest.mark.parametrize("name", list(_REFUSED))
def test_refusal(name: str, host: str, tmp_path: Path) -> None:
    kind, why, cell = _REFUSED[name]
    with pytest.raises(why):
        _expected(cell)
    got_kind, message = _stops(cell, tmp_path, host)
    assert got_kind == kind, (name, host, message)
    if why is OutOfRange:
        assert message.startswith(RANGE_VIOLATION), message


def _stops_alone(cell: Cell, tmp: Path, host: str, kind: str) -> str:
    got, message = _stops(cell, tmp, host)
    assert got == kind, (host, got, message)
    return message


# ---------------------------------------------------------------------------
# Values past what a host's own library held
# ---------------------------------------------------------------------------

_NINES = {k: (0, 10 ** k - 1, 0) for k in (9_999, 10_000)}

#: The operands #1502 broke a host with: numerals of thousands of digits and
#: exponents at the literal's bounds.
_ADVERSARIAL: dict[str, Cell] = {
    "10,000 digits read and printed": ("id", (_NINES[10_000],), None),
    "10,000 digits + 1": ("add", (_NINES[10_000], _ONE), None),
    "10,000 digits / 3": ("div", (_NINES[10_000], (0, 3, 0)), None),
    "10,000 digits against 9,999": ("compare", (_NINES[10_000], _NINES[9_999]), None),
    "10,000 digits squared": ("mul", (_NINES[10_000], _NINES[10_000]), None),
    "12345E+999999 - 1E+999999": ("sub", ((0, 12345, _MILLION), (0, 1, _MILLION)), None),
    "12345E+999999 squared": ("mul", ((0, 12345, _MILLION), (0, 12345, _MILLION)), None),
    "1E+999999 / 1E-999999": ("div", ((0, 1, _MILLION), (0, 1, -_MILLION)), None),
    "1E+999999 is 10E+999998": ("eq", ((0, 1, _MILLION), (0, 10, _MILLION - 1)), None),
    "12345E+999999 against -1E-999999": (
        "compare", ((0, 12345, _MILLION), (1, 1, -_MILLION)), None),
    "12345E+999999 to Int's smallest places": (
        "round", ((0, 12345, _MILLION),), -(2 ** 63)),
    "12345E+999999 to float": ("to_float", ((0, 12345, _MILLION),), None),
    "-1E-999999 to float": ("to_float", ((1, 1, -_MILLION),), None),
}


@pytest.fixture(scope="module")
def adversarial(tmp_path_factory: pytest.TempPathFactory) -> Iterator[dict[str, list[str]]]:
    """Every target's answers.  The oracle writes these numerals with `str`,
    which Python stops at 4,300 digits unless it is told otherwise."""
    limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        lines = [_line(c) for c in _ADVERSARIAL.values()]
        yield _hosts(DRIVER, "decimal_driver.vera", _stdin(lines), len(lines),
                     tmp_path_factory.mktemp("decimal_adversarial"))
    finally:
        sys.set_int_max_str_digits(limit)


@pytest.mark.parametrize("name", list(_ADVERSARIAL))
def test_adversarial(name: str, adversarial: dict[str, list[str]]) -> None:
    i = list(_ADVERSARIAL).index(name)
    got = {host: out[i] for host, out in adversarial.items()}
    assert len(set(got.values())) == 1, name
    assert _agrees(_ADVERSARIAL[name], got["native"]), (name, got["native"][:200])


# ---------------------------------------------------------------------------
# The reported instances, and the cells that kill a mutant
# ---------------------------------------------------------------------------


def _on_every_host(cells: list[Cell], tmp: Path) -> list[str]:
    """The cells' answers, the same on every target."""
    lines = [_line(c) for c in cells]
    hosts = _hosts(DRIVER, "decimal_driver.vera", _stdin(lines), len(lines), tmp)
    assert all(out == hosts["native"] for out in hosts.values()), hosts
    return hosts["native"]


def test_repro_arithmetic_is_exact(tmp_path: Path) -> None:
    """A host rounded every operation to its library's 28 digits."""
    long = 12345678901234567890123456789
    assert _on_every_host([
        ("add", ((0, 1, 28), _ONE), None),
        ("mul", (_D28, _D28), None),
        ("mul", ((0, 3333333333333333333333333333, -28), (0, 3, 0)), None),
        ("neg", ((0, long, 0),), None),
        ("abs", ((1, long, 0),), None),
        ("neg", ((0, 12345, _MILLION),), None),
    ], tmp_path) == [
        "10000000000000000000000000001 +",
        f"{_D28[1] ** 2} +",
        "0.9999999999999999999999999999 +",
        f"-{long} -", f"{long} +", "-1.2345E+1000003 -"]


def test_repro_a_carry_and_a_borrow_cross_a_limb(tmp_path: Path) -> None:
    """A coefficient is held nine digits to a limb."""
    eighteen = 10 ** 18
    assert _on_every_host([
        ("add", ((0, 999999999, 0), _ONE), None),
        ("add", ((0, eighteen - 1, 0), _ONE), None),
        ("sub", ((0, eighteen, 0), _ONE), None),
        ("sub", ((0, eighteen, 0), (0, eighteen - 1, 0)), None),
        # A sum that is zero is negative only where both operands are.
        ("add", (_ONE, (1, 1, 0)), None),
        ("add", ((1, 0, 0), (1, 0, 0)), None),
        # Either zero's negation is a positive zero.
        ("neg", ((0, 0, 0),), None), ("neg", ((1, 0, 0),), None),
    ], tmp_path) == [
        "1000000000 +", "1000000000000000000 +", "999999999999999999 +",
        "1 +", "0 +", "0 -", "0 +", "0 +"]


def test_repro_a_quotient_limb_is_corrected(tmp_path: Path) -> None:
    """Divisions whose estimate of a limb of the quotient is one too many,
    two too many and past a limb, and one that leaves a remainder below a
    quotient of zeros."""
    assert _on_every_host([
        ("div", ((0, 7, 0), (0, 9999972919, 0)), None),
        ("div", ((0, 2, 0), (0, 5000033624, 0)), None),
        ("div", ((0, 9999999997, 0), (0, 4999999999, 0)), None),
        ("div", ((0, 5000027935941024345, 0), (0, 5000027936, 0)), None),
        ("div", ((0, 10 ** 40 + 1, 0), (0, 10 ** 40, 0)), None),
    ], tmp_path) == [
        "7.000018956751336778295129301E-10 +",
        "3.999973100980890523707406172E-10 +",
        "1.999999999799999999960000000 +",
        "999999999.9882049349013877190 +",
        "1.000000000000000000000000000 +"]


def test_repro_the_ends_of_each_rule(tmp_path: Path) -> None:
    """Where a value stops being printed positionally, where a `Float64`
    stops being, and the white space the grammar takes."""
    assert _on_every_host([
        ("id", ((0, 1, -6),), None), ("id", ((0, 1, -7),), None),
        ("id", ((0, 12, -7),), None), ("id", ((0, 12, -8),), None),
        ("float", (), 1e15), ("float", (), 1e16),
        ("float", (), 0.0001), ("float", (), 1e-7),
        ("text", (), "\t\n\x0b\x0c\r 1 \r\x0c\x0b\n\t"),
        ("text", (), "\x1c1"), ("text", (), "1\x1f"), ("text", (), "\x851"),
        ("to_float", ((1, 0, 0),), None), ("abs", ((1, 0, 0),), None),
    ], tmp_path) == [
        "0.000001 +", "1E-7 +", "0.0000012 +", "1.2E-7 +",
        "1000000000000000.0 +", "1E+16 +", "0.0001 +", "1E-7 +",
        "1 +", "None", "None", "None", "0.0 -", "0 +"]


def test_repro_division_rounds_to_28_digits_a_tie_away_from_zero(tmp_path: Path) -> None:
    cells: list[Cell] = [(op, args, None) for name, op, args in _EDGES if name in (
        "tie after even", "tie after even, negative", "tie after odd",
        "tie ..99.5 carries", "just below a tie", "just above a tie", "2.00/4", "1/3")]
    assert _on_every_host(cells, tmp_path) == [
        "1000000000000000000000000001 +",
        "-1000000000000000000000000001 -",
        "-1.000000000000000000000000000E+28 -",
        "1000000000000000000000000002 +",
        "1000000000000000000000000000 +",
        "1000000000000000000000000001 +",
        "0.3333333333333333333333333333 +",
        "0.50 +"]


def test_repro_a_rounding_that_changes_nothing_keeps_the_exponent(tmp_path: Path) -> None:
    """Rounded to `n` places the value would take more than 28 digits, and
    every digit dropped is a zero: the operand is its own answer.  Both hosts
    wrote it at `-n`: `0E-28`, `0E-29`, `-9045.88454756922207046638548254454`
    and `31328.3075710747795447410200020000`."""
    assert _on_every_host([
        ("round", ((0, 0, -40),), 28),
        ("round", ((0, 0, -40),), 29),
        ("round", ((1, 9045884547569222070466385482544540, -30),), 29),
        ("round", ((0, 31328307571074779544741020002000000, -30),), 28),
        # One that fits takes `n` places, and one that is changed is at -n.
        ("round", ((0, 0, -40),), 27),
        ("round", ((0, 12345678901234567890123456789015, -2),), 1),
    ], tmp_path) == [
        "0E-40 +", "0E-40 +",
        "-9045.884547569222070466385482544540 -",
        "31328.307571074779544741020002000000 +",
        "0E-27 +", "123456789012345678901234567890.2 +"]


def test_repro_round_takes_every_int(tmp_path: Path) -> None:
    """The place count's two ends, whose negation or sum is outside `Int`."""
    low, high = -(2 ** 63), 2 ** 63 - 1
    assert _on_every_host([
        ("round", ((0, 15, -1),), low), ("round", ((0, 15, -1),), high),
        ("round", (_BIG,), low), ("round", ((1, 1, EMIN),), high),
        ("round", (_BIG,), -(EMAX - 1)),
    ], tmp_path) == [
        "0 +", "1.5 +", "0 +", "-1E-999999999999999999 -",
        "9.9E+999999999999999999 +"]


def test_repro_a_long_exponent_token_is_read_by_its_value(tmp_path: Path) -> None:
    """The Python host read the token with `int()`, which stops at 4,300
    digits."""
    zeros = "0" * 5000
    texts = [f"1e{zeros}", f"1e-{zeros}", f"1e{zeros}1", f"1e{zeros}999999",
             f"1e{zeros}1000000", "1e" + "9" * 5000, "NaN", "Infinity", "\x851", "\u00a01"]
    assert _on_every_host([("text", (), t) for t in texts], tmp_path) == [
        "1 +", "1 +", "1E+1 +", "1E+999999 +", *["None"] * 6]


def test_repro_a_wide_gap_is_compared_not_scaled(tmp_path: Path) -> None:
    """The browser wrote both operands at one exponent first, and asked for
    10^17 digits."""
    assert _on_every_host([
        ("compare", ((0, 1, _FAR), (0, 2, 0)), None),
        ("compare", ((1, 1, _FAR), (1, 2, 0)), None),
        ("eq", ((0, 0, _FAR), (1, 0, -_FAR)), None),
        ("add", ((0, 0, _FAR), _ONE), None),
    ], tmp_path) == ["Greater", "Less", "true", "1 +"]


def test_repro_an_exponent_past_two_to_the_53(tmp_path: Path) -> None:
    """The browser held an exponent as a JavaScript number."""
    half = (0, 1, _MILLION * 2 ** 38)
    assert _on_every_host([("mul", (half, half), None)], tmp_path) == [
        f"1E+{_MILLION * 2 ** 39} +"]


@pytest.mark.parametrize("host", ["native", pytest.param("browser", marks=needs_node), "wasi"])
def test_repro_a_sum_wider_than_memory_stops(host: str, tmp_path: Path) -> None:
    """`1E+100000000000000000 + 1` has 10^17 digits: the heap refuses it as
    it refuses any value, before it writes one."""
    cell: Cell = ("add", ((0, 1, _FAR), _ONE), None)
    _stops_alone(cell, tmp_path, host, "heap_exhausted")


@pytest.mark.parametrize("host", ["native", pytest.param("browser", marks=needs_node), "wasi"])
def test_repro_past_the_range_states_the_range(host: str, tmp_path: Path) -> None:
    """Above it and below it, by each operation that can leave it: the one
    contract that states the range, the same words on every target."""
    for cell in (("mul", (_BIG, (0, 1, 1)), None),
                 ("mul", (_TINY, (0, 1, -1)), None),
                 ("round", (_BIG,), -EMAX)):
        message = _stops_alone(cell, tmp_path, host, "contract_violation")  # type: ignore[arg-type]
        assert message.startswith(RANGE_VIOLATION), message


#: `show` of a `Decimal` inside another value, every allocation collecting.
SHOWN_INSIDE = """\
private data Pair { Pair(Decimal, Decimal) }

private fn shown(@Int -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Decimal = decimal_from_int(@Int.0);
  string_join([show([@Decimal.0]), show(Some([@Decimal.0])), show(Tuple(@Decimal.0, @Decimal.0)), show(Pair(@Decimal.0, @Decimal.0))], " ")
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(shown(1234567))
}
"""


def test_repro_show_of_a_decimal_in_a_value_survives_a_collection(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The host's text was not rooted while the text around it was built:
    `show([d])` printed `[[`, three NUL bytes and `567]` after a collection
    at the wrong moment.  Silent, on the native and browser runtimes."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    assert pipeline.run(SHOWN_INSIDE, file="shown_inside.vera").stdout == (
        "[1234567] Some([1234567]) (1234567, 1234567) Pair(1234567, 1234567)")


def _program(line: str) -> str:
    return _HELPERS + (
        "\npublic fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        f"  effects(<IO>)\n{{\n  IO.print({line})\n}}\n")


@pytest.mark.parametrize("host", ["native", pytest.param("browser", marks=needs_node), "wasi"])
@pytest.mark.parametrize("value", ["nan()", "infinity()", "0.0 - infinity()"])
def test_repro_no_decimal_is_made_from_a_non_finite_float(
        value: str, host: str, tmp_path: Path) -> None:
    source = _program(f"show(decimal_from_float({value}))")
    if host == "native":
        trap = pipeline.run(source, file="non_finite.vera").trap
        assert trap is not None
        kind, message = trap.kind, str(trap)
    elif host == "browser":
        wasm = tmp_path / "non_finite.wasm"
        wasm.write_bytes(_compiled(source, "non_finite.vera").wasm_bytes)
        out = json.loads(run_harness(wasm).stdout)
        kind, message = str(out["trapKind"]), str(out["error"])
    else:
        proc = _wasi_proc(source, "non_finite.vera", "", tmp_path, "--json")
        [diag] = json.loads(proc.stdout)["diagnostics"]
        kind, message = str(diag["trap_kind"]), str(diag["description"])
    assert kind == "contract_violation"
    assert "Precondition violation in decimal_from_float(" in message
    assert "!float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0)" in message


def test_repro_no_host_holds_a_decimal(tmp_path: Path) -> None:
    """The module imports no `decimal_*`, so no host can decide one, and the
    WASI target builds a program of them (it was E908)."""
    compiled = _compiled(DRIVER, "decimal_driver.vera")
    assert not re.findall(r'\(import "vera" "decimal_\w*"', compiled.wat)
    assert "(func $:decimal_div " in compiled.wat
    source = tmp_path / "decimals.vera"
    source.write_text(DRIVER, encoding="utf-8")
    built = pipeline.cli("compile", "--target", "wasi-p2", source,
                         "-o", tmp_path / "decimals.wasm")
    assert built.returncode == 0, built.stderr


# ---------------------------------------------------------------------------
# In a contract
# ---------------------------------------------------------------------------


def _checked(ensures: str) -> str:
    return _HELPERS + f"""
private fn checked(@Decimal, @Decimal -> @Decimal)
  requires(true)
  ensures({ensures})
  effects(pure)
{{
  decimal_add(@Decimal.1, @Decimal.0)
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  IO.print(show(checked(d("1e28"), d("1"))))
}}
"""


def test_a_postcondition_is_checked_where_it_runs() -> None:
    """`(a + b) - b == a` is Tier 3, since a program reads a library function
    by its signature, and it holds; `a + b == a`, which a sum rounded to 28
    digits makes true, stops the run."""
    for ensures, holds in (
            ("decimal_eq(decimal_sub(@Decimal.result, @Decimal.0), @Decimal.1)", True),
            ("decimal_eq(@Decimal.result, @Decimal.1)", False)):
        source = _checked(ensures)
        verified = pipeline.verify(source, file="checked.vera", reconcile=True)
        [post] = [o for o in verified.obligations
                  if o.kind == "ensures" and o.expr_text == ensures]
        assert post.status == "tier3", ensures
        assert verified.ok, verified.errors
        ran = pipeline.run(source, file="checked.vera")
        if holds:
            assert ran.trap is None, ran.trap
            assert ran.stdout == "10000000000000000000000000001"
        else:
            assert ran.trap is not None
            assert ran.trap.kind == "contract_violation"
            assert ensures in str(ran.trap)


# ---------------------------------------------------------------------------
# A `Decimal` is opaque (spec §9.7.2)
# ---------------------------------------------------------------------------


def _uses(body: str, result: str = "Int", head: str = "@Decimal") -> str:
    return (f"public fn f({head} -> @{result})\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}\n")


_OPAQUE: dict[str, tuple[str, str]] = {
    "construct": (_uses("VeraDecimal(true, [1], 0)", "Decimal"), "E210"),
    "match its constructor": (
        _uses("match @Decimal.0 { VeraDecimal(_, _, _) -> 1 }"), "E320"),
    "match it as a nullary": (
        _uses("match @Decimal.0 { VeraDecimal -> 1, _ -> 2 }"), "E322"),
    "take it apart in a let": (
        _uses("let VeraDecimal<@Bool, @Array<Nat>, @Int> = @Decimal.0;\n  1"), "E320"),
    "take the type apart in a let": (
        _uses("let Decimal<@Bool, @Array<Nat>, @Int> = @Decimal.0;\n  @Int.0"), "E313"),
    # The count of bindings is no clue to the fields either.
    "take the type apart in a let, two bindings": (
        _uses("let Decimal<@Bool, @Int> = @Decimal.0;\n  @Int.0"), "E313"),
    "==": (_uses("@Decimal.0 == @Decimal.0", "Bool"), "E243"),
    "hash": (_uses("hash(@Decimal.0)"), "E244"),
    "match it against a literal": (_uses("match @Decimal.0 { 1 -> 1 }"), "E314"),
    "an argument": (_uses("1", head="@Decimal<Int>"), "E135"),
}


@pytest.mark.parametrize("name", list(_OPAQUE))
def test_no_program_reads_the_representation(name: str) -> None:
    source, code = _OPAQUE[name]
    checked = pipeline.check(source, file="opaque.vera")
    assert [d.error_code for d in checked.errors] == [code], checked.errors
    if "VeraDecimal" not in source:
        # The library's own name for it is no message's to give.
        text = "\n".join(d.format() for d in checked.diagnostics)
        assert "VeraDecimal" not in text


def test_a_constructor_in_the_library_s_namespace_is_refused_for_what_is_there() -> None:
    """`Decimal`'s constructor is in the reserved namespace, so E154 gives a
    program's constructor there that reason."""
    source = "private data Own {\n  VeraDecimal(Int)\n}\n\n" + _uses("1")
    [error] = pipeline.check(source, file="own.vera").errors
    assert error.error_code == "E154"
    assert "standard library's own constructors are declared there" in error.rationale


def test_a_missing_arm_is_not_written_as_the_constructor() -> None:
    source = _uses("match Tuple(@Decimal.0, @Bool.0) { Tuple(_, true) -> 1 }",
                   head="@Decimal, @Bool")
    [error] = pipeline.check(source, file="opaque.vera").errors
    assert error.error_code == "E311"
    assert "Tuple(_, false)" in error.description
    assert "VeraDecimal" not in error.format()


# ---------------------------------------------------------------------------
# Costs, in work and not in time
# ---------------------------------------------------------------------------


def _cost(op: str, n: int) -> int:
    """The bytes the operation allocates over two *n*-digit operands, less
    what reading them takes."""
    source = _HELPERS + f"""
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  let @Decimal = d(result_unwrap_or(IO.read_line(()), ""));
  let @Decimal = d(result_unwrap_or(IO.read_line(()), ""));
  IO.print(nat_to_string({_COSTED[op]}))
}}
"""
    stdin = "7" * n + "\n" + "3" * (n - 1) + "4\n"
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(source, file=f"cost_{op}.vera")
    ran = pipeline.run(compiled, stdin=stdin, budget_s=300)
    assert ran.trap is None, ran.trap
    return int(ran.execution.work["alloc_bytes"])


#: Each operation over the two operands, its result dropped but for a digit.
_COSTED = {
    "nothing": "0",
    "add": "if decimal_eq(decimal_add(@Decimal.1, @Decimal.0), @Decimal.0) then { 1 } else { 0 }",
    "mul": "if decimal_eq(decimal_mul(@Decimal.1, @Decimal.0), @Decimal.0) then { 1 } else { 0 }",
    "compare": "if decimal_eq(@Decimal.1, @Decimal.0) then { 1 } else { 0 }",
    "print": "string_length(decimal_to_string(@Decimal.1)) + string_length(decimal_to_string(@Decimal.0))",
    "div": "match decimal_div(@Decimal.1, @Decimal.0) { Some(@Decimal) -> 1, None -> 0 }",
    "round": "if decimal_eq(decimal_round(@Decimal.1, -7), @Decimal.0) then { 1 } else { 0 }",
}
#: At 10,000 digits, about twice what each takes, `decimal_eq` included.
_COST_BOUND = {"add": 300_000, "mul": 350_000, "compare": 100_000,
               "print": 500_000, "div": 1_000_000, "round": 150_000}


@pytest.mark.parametrize("op", list(_COST_BOUND))
def test_an_operation_costs_what_its_digits_do(op: str) -> None:
    """What an operation allocates is linear in the digits: a limb kept a
    step, where a copy a step would be quadratic."""
    cost = {n: _cost(op, n) - _cost("nothing", n) for n in (5_000, 10_000)}
    assert 0 < cost[10_000] <= _COST_BOUND[op], cost
    assert cost[10_000] <= 2.3 * cost[5_000], cost


def test_a_million_digits(tmp_path: Path) -> None:
    """A sum of a million digits holds every one, on every target.  The
    expected text is written, not computed: Python prints no integer that
    long."""
    [total] = _on_every_host([("add", ((0, 1, _MILLION), _ONE), None)], tmp_path)
    assert total == "1" + "0" * 999_998 + "1 +"


def test_a_hundred_thousand_digits_multiply(tmp_path: Path) -> None:
    """All nines squared: `(10^k - 1)^2` is `k-1` nines, 8, `k-1` zeros, 1."""
    k = 100_000
    nines = base64.b64encode(("9" * k).encode("ascii")).decode("ascii")
    source = _HELPERS + """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Decimal = d(result_unwrap_or(base64_decode(result_unwrap_or(IO.read_line(()), "")), ""));
  IO.print(string_concat(decimal_to_string(decimal_mul(@Decimal.0, @Decimal.0)), "\\n"))
}
"""
    want = "9" * (k - 1) + "8" + "0" * (k - 1) + "1"
    for host, out in _hosts(source, "decimal_wide.vera", nines + "\n", 1, tmp_path).items():
        assert out == [want], host


def test_what_recurses_without_a_loop() -> None:
    """A tail call compiles to a loop's jump, so a depth grows only where a
    recursive call is a plain one: the zeros a shift pads with, which halve
    at each call, and the two walks of one limb's nine digits (spec
    §9.7.2, Cost)."""
    wat = pipeline.compile(_program_of_every_operation()).wat
    bodies = dict(re.findall(
        r"\n  \(func \$(\S+)(.*?)(?=\n  \(func |\Z)", wat, re.DOTALL))
    plain = {name: set(re.findall(r"(?<!return_)\bcall \$([^\s)]+)", body))
             for name, body in bodies.items()}
    every = {name: set(re.findall(r"\b(?:return_)?call \$([^\s)]+)", body))
             for name, body in bodies.items()}

    def reached(name: str) -> set[str]:
        seen: set[str] = set()
        todo = [name]
        while todo:
            for callee in every.get(todo.pop(), set()) - seen:
                seen.add(callee)
                todo.append(callee)
        return seen

    below = {name: reached(name) for name in bodies}
    recursive = {(name.rpartition("$")[2], callee.rpartition("$")[2])
                 for name, callees in plain.items() for callee in callees
                 if callee in below and name in below[callee]}
    assert recursive == {("vn_zeros", "vn_zeros"),
                         ("vn_limb_digits", "vn_limb_digits"),
                         ("vn_limb_zeros", "vn_limb_zeros")}


def _program_of_every_operation() -> str:
    return """\
public fn f(@String, @Decimal, @Decimal, @Int -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Decimal = decimal_add(@Decimal.0, decimal_mul(@Decimal.1, decimal_sub(@Decimal.0, decimal_neg(@Decimal.1))));
  let @Decimal = decimal_round(decimal_abs(@Decimal.0), @Int.0);
  let @Option<Decimal> = decimal_div(@Decimal.0, @Decimal.1);
  let @Option<Decimal> = decimal_from_string(@String.0);
  let @Bool = decimal_eq(@Decimal.0, decimal_from_int(3));
  let @Ordering = decimal_compare(@Decimal.0, @Decimal.1);
  let @Decimal = decimal_add(@Decimal.0, decimal_from_float(1.5));
  let @Float64 = decimal_to_float(@Decimal.0);
  decimal_to_string(@Decimal.0)
}
"""
