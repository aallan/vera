"""The rules of spec §9.7.1 for `json_parse` and `json_stringify`, written
in Python from the spec's text alone, as the oracle the class instrument
(`tests/test_json_in_module_1731.py`) holds the three runtimes to.

Nothing here reads the library's source or calls the compiler: the reader is
a recursive descent over the text's UTF-8 bytes in the order the spec's
grammar states, the numbers are Python's own `float()` (correctly rounded,
ties to even), and the printer places Python's shortest `repr` digits as
ECMA-262 Number::toString places them.  Python's `json` module is the second
opinion the generated documents are checked against
(:func:`python_json_agrees`).
"""

from __future__ import annotations

import json
import math
from typing import Union

JsonValue = Union[None, bool, float, str, list["JsonValue"], dict[str, "JsonValue"]]

_WS = b" \t\n\r"
_SIMPLE_ESCAPES = {
    ord('"'): '"', ord("\\"): "\\", ord("/"): "/", ord("b"): "\b",
    ord("f"): "\f", ord("n"): "\n", ord("r"): "\r", ord("t"): "\t",
}
_HEX = b"0123456789abcdefABCDEF"
_EOF = 256


class Refused(Exception):
    """A document the spec refuses: the message is the `Err` it gives."""


def _msg(what: str, at: int) -> str:
    return f"json_parse: {what} at byte {at}"


def constant_message(name: str, at: int) -> str:
    return (f"json_parse: {name} at byte {at} is not valid JSON — RFC 8259 has "
            "no NaN or Infinity.  json_parse accepts RFC 8259 text only, not the "
            "JavaScript constants: quote the value as a string, or write null.")


def overflow_message(negative: bool, at: int) -> str:
    name = "-Infinity" if negative else "Infinity"
    return (f"json_parse: the number at byte {at} overflows to {name}, which JSON "
            "cannot represent — RFC 8259 §6 lets an implementation set "
            "limits on the range of numbers it accepts, and Vera's accepted range "
            "is the finite Float64 values.  Keep the magnitude at or below "
            "1.7976931348623157e308, or carry the value as a string.")


def lone_message(unit: int, at: int) -> str:
    return (f"json_parse: \\u{unit:04X} at byte {at} decodes to a lone surrogate, "
            "which is not a Unicode scalar value — a Vera string is a sequence "
            "of scalar values, so this text has no representable decoding.  Write "
            "the character as a matched high-then-low surrogate escape pair, or "
            "remove the escape.")


class _Reader:
    def __init__(self, data: bytes) -> None:
        self.data = data

    def at(self, i: int) -> int:
        return self.data[i] if i < len(self.data) else _EOF

    def ws(self, i: int) -> int:
        while self.at(i) != _EOF and self.at(i) in _WS:
            i += 1
        return i

    def value(self, i: int) -> tuple[JsonValue, int]:
        c = self.at(i)
        if c == ord("["):
            return self.array(i)
        if c == ord("{"):
            return self.obj(i)
        if c == ord('"'):
            return self.string(i)
        for word, val in ((b"true", True), (b"false", False), (b"null", None)):
            if c == word[0]:
                m = 0
                while m < len(word) and self.at(i + m) == word[m]:
                    m += 1
                if m < len(word):
                    raise Refused(_msg("invalid literal", i + m))
                return val, i + len(word)
        for word in (b"NaN", b"Infinity", b"-Infinity"):
            if self.data[i:i + len(word)] == word:
                raise Refused(constant_message(word.decode(), i))
        if c == ord("-") or ord("0") <= c <= ord("9"):
            return self.number(i)
        raise Refused(_msg("expected a value", i))

    def digits(self, i: int) -> int:
        while ord("0") <= self.at(i) <= ord("9"):
            i += 1
        return i

    def number(self, start: int) -> tuple[JsonValue, int]:
        i = start + 1 if self.at(start) == ord("-") else start
        c = self.at(i)
        if c == ord("0"):
            if ord("0") <= self.at(i + 1) <= ord("9"):
                raise Refused(_msg("invalid number", i + 1))
            i += 1
        elif ord("0") <= c <= ord("9"):
            i = self.digits(i + 1)
        else:
            raise Refused(_msg("invalid number", i))
        if self.at(i) == ord("."):
            if not ord("0") <= self.at(i + 1) <= ord("9"):
                raise Refused(_msg("invalid number", i + 1))
            i = self.digits(i + 2)
        if self.at(i) in (ord("e"), ord("E")):
            j = i + 2 if self.at(i + 1) in (ord("+"), ord("-")) else i + 1
            if not ord("0") <= self.at(j) <= ord("9"):
                raise Refused(_msg("invalid number", j))
            i = self.digits(j + 1)
        value = float(self.data[start:i].decode("ascii"))
        if math.isinf(value):
            raise Refused(overflow_message(self.at(start) == ord("-"), start))
        return value, i

    def hex4(self, i: int) -> int | None:
        chunk = self.data[i:i + 4]
        if len(chunk) < 4 or any(b not in _HEX for b in chunk):
            return None
        return int(chunk.decode("ascii"), 16)

    def string(self, quote: int) -> tuple[str, int]:
        out: list[str] = []
        i = quote + 1
        run = i
        while True:
            c = self.at(i)
            if c == _EOF:
                raise Refused(_msg("the text ends inside a string", len(self.data)))
            if c == ord('"'):
                out.append(self.data[run:i].decode("utf-8"))
                return "".join(out), i + 1
            if c < 0x20:
                raise Refused(_msg("control character in a string", i))
            if c != ord("\\"):
                i += 1
                continue
            out.append(self.data[run:i].decode("utf-8"))
            e = self.at(i + 1)
            if e in _SIMPLE_ESCAPES:
                out.append(_SIMPLE_ESCAPES[e])
                i += 2
            elif e == ord("u"):
                unit = self.hex4(i + 2)
                if unit is None:
                    raise Refused(_msg("invalid escape", i))
                if 0xD800 <= unit <= 0xDBFF:
                    if self.at(i + 6) == ord("\\") and self.at(i + 7) != ord("u") \
                            and self.at(i + 7) not in _SIMPLE_ESCAPES:
                        # "A high surrogate escape followed by a backslash
                        # whose escape is malformed reports `invalid escape`
                        # at that second backslash."
                        raise Refused(_msg("invalid escape", i + 6))
                    if self.at(i + 6) != ord("\\") or self.at(i + 7) != ord("u"):
                        raise Refused(lone_message(unit, i))
                    low = self.hex4(i + 8)
                    if low is None:
                        raise Refused(_msg("invalid escape", i + 6))
                    if not 0xDC00 <= low <= 0xDFFF:
                        raise Refused(lone_message(unit, i))
                    out.append(chr(0x10000 + ((unit - 0xD800) << 10) + (low - 0xDC00)))
                    i += 12
                elif 0xDC00 <= unit <= 0xDFFF:
                    raise Refused(lone_message(unit, i))
                else:
                    out.append(chr(unit))
                    i += 6
            else:
                raise Refused(_msg("invalid escape", i))
            run = i

    def array(self, i: int) -> tuple[JsonValue, int]:
        items: list[JsonValue] = []
        i = self.ws(i + 1)
        if self.at(i) == ord("]"):
            return items, i + 1
        while True:
            item, i = self.value(i)
            items.append(item)
            i = self.ws(i)
            c = self.at(i)
            if c == ord(","):
                i = self.ws(i + 1)
            elif c == ord("]"):
                return items, i + 1
            else:
                raise Refused(_msg("expected ',' or ']'", i))

    def obj(self, i: int) -> tuple[JsonValue, int]:
        members: dict[str, JsonValue] = {}
        i = self.ws(i + 1)
        if self.at(i) == ord("}"):
            return members, i + 1
        while True:
            if self.at(i) != ord('"'):
                raise Refused(_msg("expected a string key", i))
            key, i = self.string(i)
            i = self.ws(i)
            if self.at(i) != ord(":"):
                raise Refused(_msg("expected ':'", i))
            item, i = self.value(self.ws(i + 1))
            # A repeated key keeps its first position and takes its last
            # value: what a Python dict does on a second assignment.
            members[key] = item
            i = self.ws(i)
            c = self.at(i)
            if c == ord(","):
                i = self.ws(i + 1)
            elif c == ord("}"):
                return members, i + 1
            else:
                raise Refused(_msg("expected ',' or '}'", i))


def parse(text: str) -> JsonValue:
    """The value spec §9.7.1 gives *text*, or :class:`Refused` with the
    `Err` message it gives.  Recursive: for the documents the matrix
    generates, whose depth is small (the depth cells have their own
    oracle)."""
    reader = _Reader(text.encode("utf-8"))
    value, i = reader.value(reader.ws(0))
    i = reader.ws(i)
    if i < len(reader.data):
        raise Refused(_msg("unexpected text after the value", i))
    return value


def number_text(value: float) -> str:
    """ECMA-262 Number::toString(value, 10) of a finite *value*."""
    if math.isnan(value) or math.isinf(value):
        raise ValueError("not representable")
    if value == 0.0:
        return "0"
    if value < 0.0:
        return "-" + number_text(-value)
    mantissa, _, exponent = repr(value).partition("e")
    int_part, _, frac_part = mantissa.partition(".")
    digits = (int_part + frac_part).lstrip("0").rstrip("0") or "0"
    # The position of the decimal point after the first significant digit.
    lead = len(int_part.lstrip("0")) if int_part.strip("0") else -(
        len(frac_part) - len(frac_part.lstrip("0")))
    n = lead + (int(exponent) if exponent else 0)
    k = len(digits)
    if k <= n <= 21:
        return digits + "0" * (n - k)
    if 0 < n <= 21:
        return digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return "0." + "0" * (-n) + digits
    e = n - 1
    head = digits if k == 1 else digits[0] + "." + digits[1:]
    return f"{head}e{'+' if e >= 0 else '-'}{abs(e)}"


def string_text(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif o < 0x20:
            out.append({8: "\\b", 12: "\\f", 10: "\\n", 13: "\\r", 9: "\\t"}.get(o, f"\\u{o:04x}"))
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def dumps(value: JsonValue) -> str:
    """The text spec §9.7.1 gives *value* (recursive, as :func:`parse`)."""
    if value is None:
        return "null"
    if value is True:
        return "true"
    if value is False:
        return "false"
    if isinstance(value, float):
        return number_text(value)
    if isinstance(value, str):
        return string_text(value)
    if isinstance(value, list):
        return "[" + ",".join(dumps(v) for v in value) + "]"
    return "{" + ",".join(string_text(k) + ":" + dumps(v) for k, v in value.items()) + "}"


def python_json_agrees(text: str, value: JsonValue) -> bool:
    """Python `json`, at the spec's strict settings, decodes *text* to
    *value* (numbers as floats, constants and lone surrogates refused)."""
    def constant(name: str) -> float:
        raise ValueError(name)
    try:
        theirs = json.loads(text, parse_float=float, parse_int=float, parse_constant=constant)
    except ValueError:
        return False
    return dumps(theirs) == dumps(value)
