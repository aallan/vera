"""The `Decimal` oracle: spec §9.7.2, written in Python from its text.

A value is `(sign, coefficient, exponent)`, `(-1)^sign * coefficient *
10^exponent`, the spec's own triple.  Arithmetic, comparison and rounding are
Python integers and `fractions.Fraction`, which are exact and are the
definition; the printed form, the grammar of `decimal_from_string` and the
placement of `decimal_from_float` are transcribed from the section's
sentences.  Python's `decimal` is not used: it was the engine of the host
this family replaced, and is no one's definition here.
"""

from __future__ import annotations

import re
from fractions import Fraction

Dec = tuple[int, int, int]

#: The adjusted-exponent range a `Decimal` holds (spec §9.7.2, Bounds).
EMAX = 999999999999999999
EMIN = -999999999999999999

#: The digits a sum may span in the cells: below the first every target
#: holds the value; past the second no memory does.  No cell goes between.
WIDE_OK = 10 ** 7
WIDE_FAIL = 10 ** 12

#: What a line of white space may be round a literal: this grammar's six.
SPACE = "\t\n\x0b\x0c\r "

#: The largest exponent token a literal may write (spec §9.7.2).
TOKEN_MAX = 999999

#: Division's digits, and what `decimal_round` writes at most in place form.
DIGITS = 28


class Refused(Exception):
    """The operation stops the program."""


class OutOfRange(Refused):
    """The result's adjusted exponent is outside the range."""


class TooManyDigits(Refused):
    """The exact result has more digits than any memory holds."""


def ndigits(c: int) -> int:
    return len(str(c))


def adjusted(x: Dec) -> int:
    """The exponent of the first digit: `e + digits - 1` (`e` for a zero)."""
    return x[2] + ndigits(x[1]) - 1


def _in_range(x: Dec) -> Dec:
    if not EMIN <= adjusted(x) <= EMAX:
        raise OutOfRange
    return x


def o_add(a: Dec, b: Dec) -> Dec:
    lo = min(a[2], b[2])
    width = max([x[2] + ndigits(x[1]) for x in (a, b) if x[1]] or [lo + 1]) - lo
    if width > WIDE_FAIL:
        raise TooManyDigits
    assert width <= WIDE_OK, ("a cell in the band no target decides fast", a, b)
    total = sum((-1) ** x[0] * x[1] * 10 ** (x[2] - lo) for x in (a, b) if x[1])
    if total:
        return _in_range((int(total < 0), abs(total), lo))
    # A zero sum is negative only where both operands are negative zeros.
    return _in_range((int(a[0] == 1 and b[0] == 1 and a[1] == b[1] == 0), 0, lo))


def o_sub(a: Dec, b: Dec) -> Dec:
    return o_add(a, (1 - b[0], b[1], b[2]))


def o_mul(a: Dec, b: Dec) -> Dec:
    return _in_range((a[0] ^ b[0], a[1] * b[1], a[2] + b[2]))


def o_neg(a: Dec) -> Dec:
    return (0, 0, a[2]) if a[1] == 0 else (1 - a[0], a[1], a[2])


def o_abs(a: Dec) -> Dec:
    return (0, a[1], a[2])


def _half_away(num: int, den: int) -> tuple[int, bool]:
    """`num / den` (a magnitude) to the nearest integer, a tie away from
    zero, and whether it was exact."""
    q, r = divmod(num, den)
    if 2 * r >= den:
        q += 1
    return q, r == 0


def o_div(a: Dec, b: Dec) -> Dec | None:
    """The quotient to 28 significant digits, a tie away from zero; an exact
    one written with the exponent nearest the ideal `ea - eb` it can take."""
    if b[1] == 0:
        return None
    sign = a[0] ^ b[0]
    ideal = a[2] - b[2]
    if a[1] == 0:
        return _in_range((sign, 0, ideal))
    num, den = a[1], b[1]
    # p: the place of the first digit of num/den, 10^p <= num/den < 10^(p+1).
    p = ndigits(num) - ndigits(den)
    if num < den * 10 ** p if p >= 0 else num * 10 ** -p < den:
        p -= 1
    shift = DIGITS - 1 - p  # scale so the integer part has 28 digits
    n, d = (num * 10 ** shift, den) if shift >= 0 else (num, den * 10 ** -shift)
    c, exact = _half_away(n, d)
    e = ideal - shift
    if c == 10 ** DIGITS:
        c, e = c // 10, e + 1
    if exact:
        while e < ideal and c % 10 == 0:
            c, e = c // 10, e + 1
    return _in_range((sign, c, e))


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


def o_round(x: Dec, n: int) -> Dec:
    """`decimal_round(x, n)`, from the section's sentences: the multiple of
    `10^-n` nearest the value, a tie away from zero; written with `n` places
    (none where `n < 0`) where that takes at most 28 digits, else at the
    operand's exponent where the value is the operand's and at `-n` where
    rounding changed it."""
    s, c, e = x
    if e >= -n:
        m, exact = c, True          # already a multiple of 10^-n
        at = e
    elif -n - e > ndigits(c):
        m, exact, at = 0, c == 0, -n    # below half of 10^-n
    else:
        m, exact = _half_away(c, 10 ** (-n - e))
        at = -n
    target = -n if n >= 0 else 0
    # `m * 10^at` is the value.  At the target exponent it takes these digits.
    wide = (max(0, -target) + 1) if m == 0 else ndigits(m) + at - target
    if wide <= DIGITS:
        return _in_range((s, m * 10 ** (at - target) if m else 0, target))
    return _in_range((s, c, e) if exact else (s, m, at))


def o_from_int(n: int) -> Dec:
    return (int(n < 0), abs(n), 0)


def o_from_float(f: float) -> Dec:
    """The shortest decimal that reads back as `f` (which `float.__repr__`
    also prints; its placement is not read), placed by the section's rule."""
    text = float.__repr__(f)
    sign = int(text.startswith("-"))
    mant, _, exp = text.lstrip("-").partition("e")
    whole, _, frac = mant.partition(".")
    c, e = int(whole + frac), int(exp or 0) - len(frac)
    if c == 0:
        return (sign, 0, -1)
    while c % 10 == 0:
        c, e = c // 10, e + 1
    if -4 <= adjusted((0, c, e)) <= 15:
        at = min(e, -1)
        return (sign, c * 10 ** (e - at), at)
    return (sign, c, e)


_GRAMMAR = re.compile(
    r"([+-]?)(?:([0-9]+)(?:\.([0-9]*))?|\.([0-9]+))(?:[eE]([+-]?)([0-9]+))?")


def o_from_string(text: str) -> Dec | None:
    m = _GRAMMAR.fullmatch(text.strip(SPACE))
    if m is None:
        return None
    whole, frac = m.group(2) or "", m.group(3) or m.group(4) or ""
    # A token of any length is read by its value.
    token = (m.group(6) or "").lstrip("0") or "0"
    if len(token) > len(str(TOKEN_MAX)) or int(token) > TOKEN_MAX:
        return None
    exp = -int(token) if m.group(5) == "-" else int(token)
    return (int(m.group(1) == "-"), int(whole + frac), exp - len(frac))


def to_text(x: Dec) -> str:
    """General Decimal Arithmetic's to-scientific-string, a zero printed
    without a sign."""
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


def o_to_float(x: Dec) -> float:
    """The `Float64` nearest the value, a tie to even; past the doubles'
    range an infinity or a zero of the sign."""
    s, c, e = x
    if c == 0:
        return -0.0 if s else 0.0
    if adjusted(x) > 309:
        v = float("inf")
    elif adjusted(x) < -400:
        v = 0.0
    else:
        try:
            # Python rounds a ratio of integers to the nearest double once,
            # and raises only where that is past the largest.
            q = Fraction(c) * Fraction(10) ** e
            v = q.numerator / q.denominator
        except OverflowError:
            v = float("inf")
    return -v if s else v
