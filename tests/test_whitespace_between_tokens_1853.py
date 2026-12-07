"""Whitespace between tokens is the space, the tab and the newline (#1853).

Spec 1.2: "Whitespace (spaces, tabs, newlines) separates tokens".  The
grammar ignored ``/\\s+/``, and on text Python's ``\\s`` is Unicode's: 29
code points separated tokens, a no-break space among them, so a program the
sentence does not describe checked, verified and ran as the same program
with spaces.  The lexer now takes the space, the tab and the newline, and
the carriage return the reader's rule needs (spec 1.8 rule 10: a file's
carriage returns are read as line ends; a text handed to ``parse`` whole,
stdin off Windows among them, keeps them, and they separate tokens there as
before).  Every other code point ``\\s`` matches is refused where it stands
between tokens, with E006, which names it.  Inside a string literal and
inside a comment it is content, as before.

The class: every code point Python's ``\\s`` matches, at every place the
lexer can meet one.  The instrument crosses the set, computed from ``re``,
with each such place and both routes a text reaches the lexer by (a file,
read by ``read_source``; a text handed to ``parse``), and decides each cell
by one rule.
"""

from __future__ import annotations

import json
import re
import sys
import unicodedata
from pathlib import Path
from typing import Callable

import pytest

from tests import pipeline
from vera.ast import Program
from vera.errors import Diagnostic
from vera.parser import read_source

pytestmark = pytest.mark.matrix(decides=["vera/grammar.lark", "vera/errors.py"])

#: Every code point Python's ``\s`` matches on text, computed, not typed.
SPACES = tuple(chr(c) for c in range(sys.maxunicode + 1)
               if re.fullmatch(r"\s", chr(c)))

#: The set the issue measured: U+0009 to U+000D, U+001C to U+001F, U+0020,
#: U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F,
#: U+205F, U+3000.
_ISSUE_SET = frozenset(chr(c) for c in (
    *range(0x09, 0x0E), *range(0x1C, 0x20), 0x20, 0x85, 0xA0, 0x1680,
    *range(0x2000, 0x200B), 0x2028, 0x2029, 0x202F, 0x205F, 0x3000))

#: What separates tokens: the spec's three, and the carriage return the
#: reader reads as a line end (and a text handed in whole keeps).
KEPT = frozenset(" \t\n\r")

_FN = ("public fn main(@Unit -> @Int)\n  requires(true)\n  ensures(true)\n"
       "  effects(pure)\n{\n  0\n}\n")
_FN2 = ("public fn two(@Unit -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  2\n}\n")
_PRINT = ("public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
          "  effects(<IO>)\n{\n  IO.print(\"a{c}b\")\n}\n")
#: `old(` and `new(` take an effect reference, and a failure at their
#: argument is diagnosed by a pattern of its own (E030, E031) ahead of E006.
_STATE = ("public fn bump(@Unit -> @Unit)\n  requires(true)\n"
          "  ensures(new(State<Int>) == old(State<Int>) + 1)\n"
          "  effects(<State<Int>>)\n{\n  let @Int = get(());\n"
          "  put(@Int.0 + 1);\n  ()\n}\n")

#: Each place the lexer can meet a code point, as the source holding *c*
#: there.  The structural places are between tokens; the content places are
#: inside a token or a comment.
STRUCTURAL: dict[str, Callable[[str], str]] = {
    "between-tokens": lambda c: _FN.replace("fn main", "fn" + c + "main"),
    "file-start": lambda c: c + _FN,
    "file-end": lambda c: _FN + c,
    "for-a-newline-between-declarations": lambda c: _FN[:-1] + c + _FN2,
    "a-blank-line-of-it-alone": lambda c: _FN + c + "\n" + _FN2,
    "after-old-paren": lambda c: _STATE.replace("old(", "old(" + c),
    "after-new-paren": lambda c: _STATE.replace("new(", "new(" + c),
}
CONTENT: dict[str, Callable[[str], str]] = {
    "string-literal": lambda c: _PRINT.replace("{c}", c),
    "line-comment": lambda c: _FN.replace("  0\n", "  0 -- a" + c + "\n"),
    "block-comment": lambda c: _FN + "/* a" + c + "b */\n",
}
ROUTES = ("file", "text")


def _id(c: str) -> str:
    return f"U+{ord(c):04X}"


def _name(c: str) -> str:
    return f"U+{ord(c):04X} ({unicodedata.name(c, '').lower() or 'control character'})"


def _read(source: str, route: str, tmp_path: Path) -> tuple[str, str]:
    """The text the lexer reads for *source* by *route*, and its label."""
    if route == "text":
        return source, "x.vera"
    path = tmp_path / "x.vera"
    path.write_bytes(source.encode("utf-8"))
    return read_source(path), str(path)


def _where(text: str, c: str) -> tuple[int, int]:
    """The line and column of *c*'s first occurrence in *text*."""
    at = text.index(c)
    return text.count("\n", 0, at) + 1, at - text.rfind("\n", 0, at)


def _program(source: str, route: str, tmp_path: Path) -> Program:
    text, label = _read(source, route, tmp_path)
    return pipeline.parse(text, file=label).program


def _e006(source: str, route: str, tmp_path: Path) -> tuple[str, Diagnostic]:
    text, label = _read(source, route, tmp_path)
    parsed = pipeline.parse(text, file=label)
    assert not parsed.ok, "accepted"
    [d] = parsed.diagnostics
    return text, d


def test_the_set_is_the_29_the_issue_lists() -> None:
    """A Python whose ``\\s`` matches another set fails here, loudly."""
    assert len(SPACES) == 29
    assert frozenset(SPACES) == _ISSUE_SET


# --- The reported instance --------------------------------------------------


def test_repro_a_no_break_space_between_fn_and_main_is_e006(
    tmp_path: Path,
) -> None:
    path = tmp_path / "nbsp.vera"
    path.write_bytes(_FN.replace("fn main", "fn main").encode("utf-8"))
    run = pipeline.cli("check", "--json", path)
    assert run.returncode == 1, run
    envelope = json.loads(run.stdout)
    [d] = envelope["diagnostics"]
    assert d["error_code"] == "E006", d
    assert (d["location"]["line"], d["location"]["column"]) == (1, 10), d
    assert d["description"] == (
        "Unexpected character U+00A0 (no-break space). This character is "
        "not valid in Vera source code at this position."), d
    assert d["fix"] == (
        "Replace it with a space: only the space, the tab and the newline "
        "separate tokens. Text copied from a rendered page often carries a "
        "no-break space."), d


def test_repro_a_no_break_space_after_old_is_e006_and_a_dollar_stays_e030(
) -> None:
    """The contract-state pattern (E030 for `old(`, E031 for `new(`) is
    tried first; a refused whitespace character is no argument, so it
    reaches E006, while `old($x)` keeps its own diagnosis."""
    for keyword, at in (("old", 3), ("new", 3)):
        parsed = pipeline.parse(
            _STATE.replace(keyword + "(", keyword + "( "), file="x.vera")
        [d] = parsed.diagnostics
        assert d.error_code == "E006", d
        assert d.location.line == at, d
        assert "U+00A0 (no-break space)" in d.description, d
    for keyword, code in (("old", "E030"), ("new", "E031")):
        parsed = pipeline.parse(
            _STATE.replace(keyword + "(", keyword + "($"), file="x.vera")
        [d] = parsed.diagnostics
        assert d.error_code == code, d


# --- The class instrument ---------------------------------------------------


@pytest.mark.parametrize("route", ROUTES)
@pytest.mark.parametrize("place", list(STRUCTURAL))
@pytest.mark.parametrize("c", SPACES, ids=_id)
def test_between_tokens_only_the_kept_characters_separate(
    c: str, place: str, route: str, tmp_path: Path,
) -> None:
    """Kept: the program is the one with a space there.  Any other: E006 at
    the character, naming it."""
    source = STRUCTURAL[place](c)
    if c in KEPT:
        assert (_program(source, route, tmp_path)
                == _program(STRUCTURAL[place](" "), route, tmp_path))
        return
    text, d = _e006(source, route, tmp_path)
    assert d.error_code == "E006", d
    assert (d.location.line, d.location.column) == _where(text, c), d
    assert _name(c) in d.description, d.description


@pytest.mark.parametrize("route", ROUTES)
@pytest.mark.parametrize("place", ["line-comment", "block-comment"])
@pytest.mark.parametrize("c", SPACES, ids=_id)
def test_inside_a_comment_every_character_is_content(
    c: str, place: str, route: str, tmp_path: Path,
) -> None:
    """The comment is not in the program: the program is the one whose
    comment holds a letter there."""
    assert (_program(CONTENT[place](c), route, tmp_path)
            == _program(CONTENT[place]("x"), route, tmp_path))


@pytest.mark.parametrize("route", ROUTES)
@pytest.mark.parametrize("c", SPACES, ids=_id)
def test_inside_a_string_literal_every_character_is_content(
    c: str, route: str, tmp_path: Path,
) -> None:
    """The string's value is the literal's text as the route reads it (a
    file's carriage return is a line end, spec 1.8 rule 10)."""
    text, label = _read(CONTENT["string-literal"](c), route, tmp_path)
    ran = pipeline.run(text, file=label)
    expected = "a" + c + "b"
    if route == "file":
        expected = expected.replace("\r", "\n")
    assert ran.stdout == expected, (ran.stdout, expected)


_INTERPOLATED = ("public fn main(@Unit -> @Unit)\n  requires(true)\n"
                 "  ensures(true)\n  effects(<IO>)\n{\n  let @Int = 1;\n"
                 "  IO.print(\"v=\\(@Int.0{c}+ 1)\")\n}\n")


@pytest.mark.parametrize("route", ROUTES)
@pytest.mark.parametrize("c", SPACES, ids=_id)
def test_inside_an_interpolation_only_the_kept_characters_separate(
    c: str, route: str, tmp_path: Path,
) -> None:
    """An interpolation's expression is between tokens too, and is parsed on
    its own: a character no token takes there is E009, located at the
    interpolation's ``\\(``, as any other is (``$`` among them)."""
    text, label = _read(_INTERPOLATED.replace("{c}", c), route, tmp_path)
    checked = pipeline.check(text, file=label)
    if c in KEPT:
        assert checked.ok, checked.errors
        return
    [d] = checked.errors
    assert d.error_code == "E009", d
    assert (d.location.line, d.location.column) == _where(text, "\\("), d


# --- vera fmt ---------------------------------------------------------------


@pytest.mark.parametrize("args", [(), ("--check",), ("--write",)],
                         ids=["fmt", "check", "write"])
def test_fmt_refuses_a_no_break_space_with_e006(
    args: tuple[str, ...], tmp_path: Path,
) -> None:
    """Before #1853 ``--check`` called the file not canonical and ``--write``
    rewrote it; now the file does not parse, and each mode says so and
    leaves it as it was."""
    path = tmp_path / "nbsp.vera"
    raw = _FN.replace("fn main", "fn main").encode("utf-8")
    path.write_bytes(raw)
    run = pipeline.cli("fmt", *args, path)
    assert run.returncode == 1, run
    assert "[E006]" in run.stderr, run
    assert "U+00A0 (no-break space)" in run.stderr, run
    assert "line 1, column 10" in run.stderr, run
    assert "Would reformat" not in run.stdout + run.stderr, run
    assert path.read_bytes() == raw
