"""What each text built-in returns by spec §9.6.14 and §9.6.22, in Python.

The oracle of `tests/test_unicode_text_509.py`.  The rules are written here
from the standard, and share no code with `vera/library/unicode.vera`: the
final sigma from Table 3-17 of the core specification, whose `*` takes every
character it can and gives none back, and the cluster boundaries from the
rules of Unicode Standard Annex #29, each tested at each position by looking
back through the text, where the library carries a state forward.

The properties are the ones the library's tables hold, read by
`scripts/unicode_tables.py`, which compares their digests with the digests of
the data files' values: the oracle asks whether a function answers by its
properties, and that check whether the properties are Unicode's.  The tables
say nothing of ASCII, so this file states it.  Python's own tables are not
read here, since their version is the interpreter's.
"""

from __future__ import annotations

import functools
import importlib.util
import re
import string
import sys
from pathlib import Path
from types import ModuleType
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent


@functools.cache
def tables() -> ModuleType:
    """`scripts/unicode_tables.py`, which reads the library's tables."""
    path = ROOT / "scripts" / "unicode_tables.py"
    spec = importlib.util.spec_from_file_location("unicode_tables", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


#: ASCII's values, where a property has any: the rest are "N", "None",
#: "Other/None/N" or, for a mapping, the character itself.
_ASCII: dict[str, dict[str, str]] = {
    "Nd": dict.fromkeys(string.digits, "Y"),
    "Alphabetic": dict.fromkeys(string.ascii_letters, "Y"),
    "Case": (dict.fromkeys(string.ascii_uppercase, "Uppercase")
             | dict.fromkeys(string.ascii_lowercase, "Lowercase")),
    "Case_Ignorable": dict.fromkeys("'.:^`", "Y"),
    "Uppercase_Mapping": dict(zip(string.ascii_lowercase, string.ascii_uppercase, strict=True)),
    "Lowercase_Mapping": dict(zip(string.ascii_uppercase, string.ascii_lowercase, strict=True)),
    "Titlecase_Mapping": dict(zip(string.ascii_lowercase, string.ascii_uppercase, strict=True)),
    "Grapheme": ({chr(c): "Control/None/N" for c in (*range(32), 127)}
                 | {"\r": "CR/None/N", "\n": "LF/None/N"}),
}


@functools.cache  # kept-exempt: the properties of the Unicode tables
def values(name: str) -> list[str]:
    """The value of the property *name* at every code point."""
    held = list(_tables()[name])
    for char, value in _ASCII.get(name, {}).items():
        held[ord(char)] = value
    return held


@functools.cache
def _tables() -> dict[str, list[str]]:
    module = tables()
    decoded: dict[str, list[str]] = module.decode(module.block_of(ROOT))
    return decoded


def _has(name: str, char: str) -> bool:
    return values(name)[ord(char)] == "Y"


# ---------------------------------------------------------------------------
# The classifiers (§9.6.22)
# ---------------------------------------------------------------------------


def string_is_digit(s: str) -> bool:
    return s != "" and all(_has("Nd", c) for c in s)


def string_is_alpha(s: str) -> bool:
    return s != "" and all(_has("Alphabetic", c) for c in s)


def string_is_alphanumeric(s: str) -> bool:
    return s != "" and all(_has("Alphabetic", c) or _has("Nd", c) for c in s)


def string_is_whitespace(s: str) -> bool:
    return s != "" and all(_has("White_Space", c) for c in s)


def _cases(s: str) -> set[str]:
    return {values("Case")[ord(c)] for c in s} - {"None"}


def string_is_upper(s: str) -> bool:
    return _cases(s) == {"Uppercase"}


def string_is_lower(s: str) -> bool:
    return _cases(s) == {"Lowercase"}


# ---------------------------------------------------------------------------
# The case mappings (§9.6.14)
# ---------------------------------------------------------------------------


#: Table 3-17's two expressions for Final_Sigma, read away from the sigma: a
#: letter is cased (`c`), case-ignorable (`i`), both (`b`) or neither (`o`).
_CASED_BEYOND = re.compile(r"[ib]*+[cb]")


def _letter(char: str) -> str:
    cased = values("Case")[ord(char)] != "None"
    ignorable = _has("Case_Ignorable", char)
    return {(True, True): "b", (True, False): "c", (False, True): "i"}.get(
        (cased, ignorable), "o")


def _final_sigma(s: str, at: int) -> bool:
    before = "".join(_letter(c) for c in reversed(s[:at]))
    after = "".join(_letter(c) for c in s[at + 1:])
    return (_CASED_BEYOND.match(before) is not None
            and _CASED_BEYOND.match(after) is None)


def _lowered(s: str, at: int) -> str:
    """The lower case of the character of *s* at *at*, read in the whole of it."""
    if s[at] == "Σ" and _final_sigma(s, at):
        return "ς"
    return values("Lowercase_Mapping")[ord(s[at])]


def string_upper(s: str) -> str:
    return "".join(values("Uppercase_Mapping")[ord(c)] for c in s)


def string_lower(s: str) -> str:
    return "".join(_lowered(s, at) for at in range(len(s)))


def string_capitalize(s: str) -> str:
    if s == "":
        return ""
    return (values("Titlecase_Mapping")[ord(s[0])]
            + "".join(_lowered(s, at) for at in range(1, len(s))))


# ---------------------------------------------------------------------------
# White space (§9.6.14, §9.6.22)
# ---------------------------------------------------------------------------


@functools.cache
def _space() -> str:
    return "[" + "".join(re.escape(chr(cp)) for cp, value in enumerate(values("White_Space"))
                         if value == "Y") + "]"


def string_trim_start(s: str) -> str:
    return re.sub(rf"\A{_space()}+", "", s)


def string_trim_end(s: str) -> str:
    return re.sub(rf"{_space()}+\Z", "", s)


def string_strip(s: str) -> str:
    return string_trim_start(string_trim_end(s))


def string_words(s: str) -> list[str]:
    return [word for word in re.split(f"{_space()}+", s) if word]


# ---------------------------------------------------------------------------
# Grapheme clusters (§9.6.22)
# ---------------------------------------------------------------------------


class Kind(NamedTuple):
    """The properties the rules read."""

    cluster: str
    conjunct: str
    pictograph: bool


@functools.cache  # kept-exempt: the values the cluster rules read, nineteen of them
def _kind(value: str) -> Kind:
    cluster, conjunct, pictograph = value.split("/")
    return Kind(cluster, conjunct, pictograph == "Y")


def _no_boundary(kinds: list[Kind], at: int) -> bool:
    """Whether the rules keep the character at *at* with the one before."""
    before, after = kinds[at - 1].cluster, kinds[at].cluster
    if (before, after) == ("CR", "LF"):  # GB3
        return True
    if {before, after} & {"CR", "LF", "Control"}:  # GB4, GB5
        return False
    if before == "L" and after in ("L", "V", "LV", "LVT"):  # GB6
        return True
    if before in ("LV", "V") and after in ("V", "T"):  # GB7
        return True
    if before in ("LVT", "T") and after == "T":  # GB8
        return True
    if after in ("Extend", "ZWJ", "SpacingMark"):  # GB9, GB9a
        return True
    if before == "Prepend":  # GB9b
        return True
    if kinds[at].conjunct == "Consonant":  # GB9c
        back = at - 1
        while back >= 0 and kinds[back].conjunct == "Extend":
            back -= 1
        if back >= 0 and kinds[back].conjunct == "Linker":
            return True
    if before == "ZWJ" and kinds[at].pictograph:  # GB11
        back = at - 2
        while back >= 0 and kinds[back].cluster == "Extend":
            back -= 1
        if back >= 0 and kinds[back].pictograph:
            return True
    if before == after == "Regional_Indicator":  # GB12, GB13
        back = at
        while back > 0 and kinds[back - 1].cluster == "Regional_Indicator":
            back -= 1
        return (at - back) % 2 == 1
    return False  # GB999


def string_graphemes(s: str) -> list[str]:
    kinds = [_kind(values("Grapheme")[ord(c)]) for c in s]
    out: list[str] = []
    for at, char in enumerate(s):
        if at > 0 and _no_boundary(kinds, at):
            out[-1] += char
        else:
            out.append(char)
    return out
