"""Class instrument: the `regex_*` built-ins are the module's own (#1731,
spec §9.6.20).

The class is every pattern, input and replacement on which one of the four
functions could give a result other than the one spec §9.6.20 decides, or a
different one on one target than on another.  The functions are Vera source in
`vera/library/regex.vera`, compiled into the module, so no host matches
anything; the instrument holds the one implementation to the section on the
native runtime, in Node (the browser runtime) and as a WASI 0.2 component.

Every cell is a pattern, the inputs that witness it and a replacement that
shows every group.  One driver program, compiled once, prints what the four
functions give each, and the outputs are compared byte for byte with
`tests/regex_spec_oracle.py`, the section in Python.  The cells:

* **pairs**: every atom form before every other, over inputs with characters
  of one, two and four bytes around the match;
* **repetition**: every quantifier form on every atom it can follow, and on a
  group whose body can match the empty span;
* **the preference order**: alternation, greed, and the copies that match
  nothing, which no other engine decides as the section does;
* **set edges**: the characters either side of each shorthand's ranges;
* **refusals**: every row of the table at five places in a pattern, and
  every row of the replacement's;
* **stepping**: `regex_find_all`'s empty matches, first, last, beside a match
  and after a character of several bytes;
* **generated** patterns over the whole grammar, seeded, valid and broken.

Two enumerations run natively, one program each: every pattern of up to three
tokens from an alphabet chosen so that a place meets several rows of the table,
and nested repetitions either side of the weight limit, with ties between
atoms and an atom inside two repetitions.

The class has a second half: a call whose results are right and whose cost is
not in step.  The matcher asks who has been at a step only at
`VeraRegexMeet`, so a join the program writer misses changes no answer.  The
cost gates count work, never time: some by hand, and 300 generated patterns,
each with its input growing and with its copies growing.
"""

from __future__ import annotations

import base64
import functools
import itertools
import random
import re
from collections import Counter
from collections.abc import Callable
from pathlib import Path

import pytest

from tests import pipeline
from tests import regex_spec_oracle as oracle
from tests.kept import kept
from tests.node_helpers import needs_node
from tests.test_html_in_module_1731 import _hosts, _native, _stdin
from tests.test_library_where_helpers_1731 import (
    LIBRARY,
    _declaration_span,
    edited_library,
)

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/regex.vera",
    "vera/library/string.vera",
    "vera/prelude.py",
])

# ---------------------------------------------------------------------------
# The driver
# ---------------------------------------------------------------------------

#: A line is an input, a pattern and a replacement, each "x" and its base64.
#: What comes back is four words: `regex_match`'s result, `regex_find`'s (`-`
#: for no match), `regex_find_all`'s in brackets and `regex_replace`'s, an
#: `Err` being "E" and its text.
_HELPERS = """
private fn unb(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if string_starts_with(@String.0, "x") then {
    result_unwrap_or(base64_decode(string_slice(@String.0, 1, string_length(@String.0))), "bad base64")
  } else {
    "bad token"
  }
}

private fn enc(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat("x", base64_encode(@String.0))
}

private fn err(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat("E", enc(@String.0))
}

private fn matched(@String, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match regex_match(@String.1, @String.0) {
    Ok(@Bool) -> bool_to_string(@Bool.0),
    Err(@String) -> err(@String.0)
  }
}

private fn found(@String, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match regex_find(@String.1, @String.0) {
    Ok(@Option<String>) -> match @Option<String>.0 {
      Some(@String) -> enc(@String.0),
      None -> "-"
    },
    Err(@String) -> err(@String.0)
  }
}

private fn all_found(@String, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match regex_find_all(@String.1, @String.0) {
    Ok(@Array<String>) -> string_join(["[", string_join(array_map(@Array<String>.0, fn(@String -> @String) effects(pure) { enc(@String.0) }), ","), "]"], ""),
    Err(@String) -> err(@String.0)
  }
}

private fn replaced(@String, @String, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match regex_replace(@String.2, @String.1, @String.0) {
    Ok(@String) -> enc(@String.0),
    Err(@String) -> err(@String.0)
  }
}

private fn one(@Array<String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if array_length(@Array<String>.0) == 3 then {
    let @String = unb(@Array<String>.0[0]);
    let @String = unb(@Array<String>.0[1]);
    let @String = unb(@Array<String>.0[2]);
    string_join([matched(@String.2, @String.1), found(@String.2, @String.1), all_found(@String.2, @String.1), replaced(@String.2, @String.1, @String.0)], " ")
  } else {
    if array_length(@Array<String>.0) == 1 then {
      matched("a", unb(@Array<String>.0[0]))
    } else {
      "bad line"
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

#: An input, a pattern and a replacement.
Call = tuple[str, str, str]


def _x(text: str) -> str:
    return "x" + base64.b64encode(text.encode("utf-8")).decode("ascii")


def _line(call: Call) -> str:
    return " ".join(map(_x, call))


def _said(make: object) -> str:
    try:
        return make()  # type: ignore[operator, no-any-return]
    except oracle.Refused as refused:
        return "E" + _x(str(refused))


def _expected(call: Call) -> str:
    s, pattern, replacement = call

    def found() -> str:
        text = oracle.o_find(s, pattern)
        return "-" if text is None else _x(text)

    return " ".join((
        _said(lambda: "true" if oracle.o_match(s, pattern) else "false"),
        _said(found),
        _said(lambda: "[" + ",".join(map(_x, oracle.o_find_all(s, pattern))) + "]"),
        _said(lambda: _x(oracle.o_replace(s, pattern, replacement)))))


def _read(output: str) -> str:
    """An output line with its base64 read, for a failure's message."""
    return re.sub(r"x([A-Za-z0-9+/=]*)",
                  lambda m: repr(base64.b64decode(m[1]).decode("utf-8")), output)


# ---------------------------------------------------------------------------
# The cells
# ---------------------------------------------------------------------------

#: Every atom form, each with a text it matches.
_ATOMS: dict[str, tuple[str, str]] = {
    "1-byte literal": ("a", "a"), "2-byte literal": ("é", "é"),
    "3-byte literal": ("€", "€"), "4-byte literal": ("😀", "😀"),
    **{f"escaped {name}": ("\\" + c, c) for name, c in zip(
        ("backslash", "dot", "caret", "dollar", "bar", "question", "star", "plus", "open",
         "close", "open bracket", "close bracket", "open brace", "close brace"),
        oracle.META, strict=True)},
    "dot": (".", "\u2028"),
    "class": ("[ab]", "b"), "negated class": ("[^ab]", "é"), "range": ("[b-y]", "y"),
    **{f"shorthand {c}": ("\\" + c, text) for c, text in zip("dDwWsS", "7a_-\ty", strict=True)},
    **{f"class of shorthand {c}": (f"[\\{c}]", text)
       for c, text in zip("dDwWsS", "0é9 \x0b\x85", strict=True)},
    "start": ("^", ""), "end": ("$", ""), "boundary": ("\\b", "a"), "no boundary": ("\\B", "aa"),
    "group": ("(a|b)", "a"),
}
_ASSERTIONS = ("start", "end", "boundary", "no boundary")
_QUANTIFIERS = {"star": "*", "plus": "+", "question": "?", "two": "{2}", "two or more": "{2,}",
                "one to three": "{1,3}"}



def _shown(pattern: str) -> str:
    try:
        groups = oracle.read(pattern)[1]
    except oracle.Refused:
        groups = 0
    return "<" + "|".join(f"\\{g}" for g in range(min(groups, 9) + 1)) + ">"


#: The table's rows for a pattern, each as what stands where it is met.
_REFUSED = {
    "extension": "(?:a)", "extension at the end": "(?", "backslash last": "\\",
    "open class": "[ab", "open class in a range": "[a-", "backslash last in a class": "[a\\",
    "open group": "(ab", "two open groups": "((a", "open group after a bar": "(a|",
    "close": ")", "close after a bar": "a|)", "empty class": "[]", "empty negated class": "[^]",
    "empty group": "()", "empty first side": "(|a)", "empty last side": "(a|)", "empty middle": "(a||b)",
    "bar last": "a|", "star first in a group": "(*a)", "count first in a group": "({2}a)",
    "star after a bar": "(a|*)", "lazy": "a*?", "possessive": "a++", "counted twice": "a{2}{3}",
    "star of the start": "^*", "count of a boundary": "\\b{1}", "brace": "a{", "brace with a comma": "a{,3}",
    "brace not closed": "a{2", "leading zero": "a{01}", "second leading zero": "a{1,02}",
    "large": "a{1001}", "large with no end": "a{1001,}", "large and reversed": "a{1001,2}",
    "larger count large": "a{2,1001}", "weight, one over": "(a{143}){7}",
    "larger than an integer": "a{99999999999999999999}", "reversed": "a{3,2}", "zero": "a{0}",
    "zero to zero": "a{0,0}", "one": "a{1}", "one to one": "a{1,1}", "zero to one": "a{0,1}",
    "zero or more": "a{0,}", "one or more": "a{1,}", "equal counts": "a{7,7}",
    "weight": "(a{100}){11}", "weight of the second atom": "(a{2}b{501}){2}",
    "weight, a tie": "((ab){40}){26}", "backreference": "(a)\\1", "backreference in a class": "[\\9]",
    "letter escape": "\\n", "zero escape": "\\0", "boundary in a class": "[\\b]",
    "needless": "\\-", "needless in a class": "[\\.]", "needless, two bytes": "\\é",
    "needless control": "\\\t", "set first in a range": "[\\d-z]", "set last in a range": "[a-\\d]",
    "two sets in a range": "[\\d-\\w]", "backwards": "[z-a]", "backwards, escaped": "[\\]-\\[]",
    "bare bracket in a class": "[[]", "bare caret in a class": "[a^]", "bare hyphen first": "[-a]",
    "bare hyphen last": "[a-]", "bare hyphen after a range": "[a-c-e]", "bare hyphen ends a range": "[a--]",
    "bare bracket ends a range": "[a-[]", "hyphen after a set": "[\\d-]", "bad escape ends a range": "[a-\\n]",
    "set and a bare bracket": "[\\d-[]", "close bracket": "]", "close brace": "}",
}
_PLACES = {"first": "", "after text": "ab", "after two bytes": "é", "after four bytes": "😀",
           "in a group": "(x"}

_ORDER: list[tuple[str, tuple[str, ...]]] = [
    ("a|ab", ("ab", "xab")), ("ab|a", ("ab", "a")), ("(a|ab)(c|bcd)", ("abcd",)),
    ("a*", ("aaa", "baaa", "")), ("a*a", ("aaa",)), ("(a*)(a*)", ("aaa",)), ("(a+)(a?)", ("aa", "a")),
    ("(a?)(a+)", ("aa", "a")), ("x*", ("abc", "axb")), ("(a?|b)+", ("b", "ab", "bab")),
    ("(a|b?){1,2}", ("a", "ab", "b")), ("((a)|b?){2,3}", ("aa", "ab", "ba")), ("(a*)*", ("b", "aab", "")),
    ("(a*)+", ("b", "aa", "")), ("((a*)*)*", ("b", "aab")), ("((a?)+)+b", ("aab", "aaa")),
    ("a|(^|b){1,3}", ("b", "a", "bb")), ("(a|b)*", ("abba", "c")), ("((a)|(b))+", ("ab", "ba", "aab")),
    ("(a{2}|a)+", ("aaa", "aaaaa")), ("(^a|b)+", ("ab", "aab", "ba")), ("(a?){3}", ("a", "aaaa", "")),
    ("(a?){2,}", ("a", "aaaa", "b")), ("(a|b|ab)*c", ("abc", "ababc", "ab")),
    ("^(a+)+$", ("aaaa", "aaab")), ("(a?$)+", ("a", "aa")), ("(a$|a)*", ("aaa", "ab")),
    ("(\\b|a)*", ("aa", " a")), ("(\\B|a)+b", ("aab", "ab")), ("(a|b){2}(c|d){1,2}", ("abcd", "bac")),
]

_STEPPED: list[tuple[str, tuple[str, ...]]] = [
    ("a*", ("aaa", "baaa", "baaab", "éaé", "")), ("a?", ("aab", "ba")), ("^", ("abc", "")),
    ("$", ("abc", "a\n", "")), ("\\b", ("ab cd", "é", " a ")), ("\\B", ("ab cd", "é", "")),
    ("a|$", ("aba", "ab")), ("(a*b)|a", ("aaaa", "aabaa")), ("a*b|a", ("aaaa", "aabaaa")),
    ("a|(a*b)", ("aab",)), ("(a*)*b|a*", ("aaaa", "aabaa", "caac")), ("(a{0,2})|.{0,2}", ("ab", "abc")),
    ("b{0,2}|.", ("bab", "abbbab")), ("x*|é", ("ééx", "😀é")), ("^a|b", ("aab", "ab")),
    ("ab|b|a", ("aabb",)), ("(a+)?|b", ("ab", "bab")), ("aa", ("aaaaa",)),
]

_REPLACEMENTS = [
    "\\0", "\\0\\0", "\\1", "\\2\\1", "\\3", "\\10", "\\\\", "\\\\1", "$1", "$&", "\\", "a\\", "é\\",
    "\\g<1>", "\\n", "é\\é", "\\4", "é\\9", "", "\n", "\\1é\\2", "😀\\x", "\\\\\\",
]

_EDGES = "/09:@AZ[^_`az{}~\x08\t\n\x0b\x0c\r\x0e\x1c\x1f !\x7f\x85\u00a0é\u0660\u1680\u2000\u2028\u3000\uff11\U0001d7d8\x00"


def _pattern(rng: random.Random, depth: int) -> str:
    """A pattern of the whole grammar; a drawn one may weigh too much."""
    def char(meta: str) -> str:
        c = rng.choice("abbé😀_ \n" + "-.,]^")
        return "\\" + c if c in meta else c

    def item() -> str:
        if rng.random() < 0.3:
            return "\\" + rng.choice("dDwWsS")
        x, y = char(oracle.CLASS_META), char(oracle.CLASS_META)
        if rng.random() < 0.4:
            return "-".join(sorted((x, y), key=lambda t: t[-1]))
        return x

    def atom(d: int) -> str:
        k = rng.random()
        if d > 0 and k < 0.35:
            return "(" + alternatives(d - 1) + ")"
        if k < 0.7:
            return char(oracle.META)
        if k < 0.78:
            return "."
        if k < 0.88:
            return "[" + rng.choice(("", "", "^")) + "".join(item() for _ in range(rng.randint(1, 3))) + "]"
        return "\\" + rng.choice("dDwWsS")

    def piece(d: int) -> str:
        if rng.random() < 0.12:
            return rng.choice(("^", "$", "\\b", "\\B"))
        quantifier = rng.choice(("*", "+", "?", "{2}", "{2,}", "{3,}", "{0,2}", "{1,2}", "{1,3}", "{2,3}"))
        return atom(d) + (quantifier if rng.random() < 0.45 else "")

    def alternatives(d: int) -> str:
        return "|".join("".join(piece(d) for _ in range(rng.choice((1, 1, 2, 2, 3))))
                        for _ in range(rng.choice((1, 1, 1, 2, 3))))

    return alternatives(depth)


def _generated(seed: int, count: int) -> list[Call]:
    rng = random.Random(seed)
    calls = []
    while len(calls) < count:
        pattern = _pattern(rng, 3)
        if rng.random() < 0.2:
            at = rng.randint(0, len(pattern))
            pattern = pattern[:at] + rng.choice(
                (")", "(", "*", "\\", "]", "{", "|", "-", "[", "{1}", "")) + pattern[at + rng.randint(0, 1):]
        s = "".join(rng.choice("aabbé😀_ \n-") for _ in range(rng.randint(0, 7)))
        calls.append((s, pattern, _shown(pattern) if rng.random() < 0.9 else rng.choice(_REPLACEMENTS)))
    return calls


@functools.cache
def _cells() -> dict[str, list[Call]]:
    cells: dict[str, list[Call]] = {}

    def add(name: str, pattern: str, inputs: tuple[str, ...]) -> None:
        cells[name] = [(s, pattern, _shown(pattern)) for s in dict.fromkeys(inputs)]

    for a, (x, w) in _ATOMS.items():
        add(f"atom, {a}", x, ("", w, "é" + w + "😀", "zz", w + w + "\n"))
        for b, (y, v) in _ATOMS.items():
            add(f"pair, {a} then {b}", x + y, (w + v, "é" + w + v + "😀", v + w, w + "\n" + v))
        if a in _ASSERTIONS:
            continue
        for q, form in _QUANTIFIERS.items():
            inputs = ("", w, w * 4, "é" + w * 2 + "😀" + w, "\n" + w * 3)
            add(f"{q} of {a}", x + form, inputs)
            add(f"{q} of an optional {a}", f"({x}?){form}", inputs)
    for i, (pattern, inputs) in enumerate(_ORDER):
        add(f"order {i}", pattern, inputs)
    for i, (pattern, inputs) in enumerate(_STEPPED):
        add(f"stepping {i}", pattern, inputs)
    for name in (*"dDwWsS", "dot", "b", "B"):
        pattern = {"dot": "."}.get(name, "\\" + name)
        for i, c in enumerate(_EDGES):
            add(f"set {name} at edge {i}", pattern, (c, "a" + c, c + "a"))
    for row, text in _REFUSED.items():
        for place, before in _PLACES.items():
            after = ")" if place == "in a group" else ""
            cells[f"refusal, {row}, {place}"] = [
                ("a", before + text, "\\0"), ("a", before + text + after, "\\0"),
                ("a", before + text + "z" + after, "\\0")]
    for i, replacement in enumerate(_REPLACEMENTS):
        cells[f"replacement {i}"] = [
            ("xaby", "(a)(b)(c)?", replacement), ("é", "(a)(b)(c)?", replacement),
            ("xaby", "(a", replacement), ("xaby", "ab", replacement)]
    for seed in (1, 2, 3):
        for i, call in enumerate(_generated(seed, 1200)):
            cells[f"generated {seed}.{i}"] = [call]
    return cells


@kept
def _outputs(tmp: str) -> dict[str, list[list[str]]]:
    calls = [call for calls in _cells().values() for call in calls]
    hosts = _hosts(DRIVER, "regex_driver.vera", _stdin([_line(c) for c in calls]), len(calls), Path(tmp))
    out: dict[str, list[list[str]]] = {}
    at = 0
    for name, cell in _cells().items():
        out[name] = [[lines[at + i] for lines in hosts.values()] for i in range(len(cell))]
        at += len(cell)
    return out


@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, list[list[str]]]:
    return _outputs(str(tmp_path_factory.mktemp("regex_in_module")))


@pytest.mark.parametrize("name", list(_cells()))
def test_cell(name: str, outputs: dict[str, list[list[str]]]) -> None:
    """Every target gives the section's answer, and the same bytes."""
    for call, got in zip(_cells()[name], outputs[name], strict=True):
        assert set(got) == {_expected(call)}, (call, [_read(x) for x in got], _read(_expected(call)))


@needs_node
def test_the_browser_leg_ran(outputs: dict[str, list[list[str]]]) -> None:
    assert all(len(got) == 3 for cell in outputs.values() for got in cell)


# ---------------------------------------------------------------------------
# The refusals, enumerated
# ---------------------------------------------------------------------------

_TOKENS = ("a", "z", "(", ")", "|", "*", "?", "^", "[", "]", "-", "\\", "d", "n", "é", "{", "}",
           "{0,0}", "{1,1}", "{1}", "{1001,1001}", "{1001,2}", "{01}", "{01001}", "{2,1}", "{2}")


def _nested() -> list[str]:
    """Repetitions nested two and three deep, their products on both sides of
    1000: the heaviest atom first, last, tied, and inside two groups."""
    counts = ("", "{4}", "{25}", "{2,10}", "{250,}", "{1000}", "*")
    inner = [f"a{p}" for p in counts] + [
        f"a{p}{bar}b{q}" for p in counts for q in counts for bar in ("", "|")]
    out = [f"({x}){r}" for x in inner for r in counts if r]
    for x in inner:
        for p, q, r in itertools.product(("{4}", "{25}", "+"), ("", "{10}", "{100}"), ("", "{2}", "{10}")):
            out.append(f"(é({x}){p}y{q}){r}")
    return out


def _answers(patterns: list[str]) -> list[str]:
    return _native(DRIVER, "regex_driver.vera", _stdin([_x(p) for p in patterns]), len(patterns))


def _short() -> list[str]:
    return ["".join(t) for k in range(4) for t in itertools.product(_TOKENS, repeat=k)]


def _answer(pattern: str) -> str:
    return _said(lambda: "true" if oracle.o_match("a", pattern) else "false")


def test_repro_every_short_pattern_gets_the_table_s_answer() -> None:
    """A place that meets several rows reports one of them: the same one."""
    patterns = _short()
    wrong = [(p, _read(got), _read(_answer(p)))
             for p, got in zip(patterns, _answers(patterns), strict=True) if got != _answer(p)]
    assert not wrong, (len(wrong), wrong[:10])


def test_repro_nested_repetitions_name_the_atom_repeated_most() -> None:
    patterns = _nested()

    def refusal(pattern: str) -> str | None:
        try:
            oracle.read(pattern)
        except oracle.Refused as refused:
            return "E" + _x(str(refused))
        return None

    want = [refusal(p) for p in patterns]
    # Both sides of the limit are here, and more than one byte is named.
    refused = {w for w in want if w is not None}
    assert None in want and len(refused) > 3
    wrong = [(p, _read(got), w and _read(w))
             for p, got, w in zip(patterns, _answers(patterns), want, strict=True)
             if (w is None and got not in ("true", "false")) or (w is not None and got != w)]
    assert not wrong, (len(wrong), wrong[:10])


# ---------------------------------------------------------------------------
# The decided points, written out: no oracle, every target
# ---------------------------------------------------------------------------

#: (input, pattern, replacement), and the four answers by hand: whether it
#: matches, the first match, every match, the replacement of the first.
_PINS: dict[str, tuple[Call, tuple[bool, str | None, list[str], str]]] = {
    # `find_all` starts its search afresh at a match, its visited set empty:
    # carried over, the second search finds the place after "a" taken.
    "fresh search after a match": (("ab", "(a+)?|b", "<\\0>"), (True, "a", ["a", ""], "<a>b")),
    "fresh search, counted": (("ba", "b{0,2}|.*|a|.", "<\\0>"), (True, "b", ["b", ""], "<b>a")),
    # An empty match where the last one ended is not reported.
    "no empty match beside a match": (("aaa", "a*", "-"), (True, "aaa", ["aaa"], "-")),
    "empty matches step by a character": (("é😀", "z*", "-"), (True, "", ["", "", ""], "-é😀")),
    # A copy beyond the required ones that matches nothing is not taken.
    "an empty optional copy, repeated": (("b", "(a?|b)+", "<\\1>"), (True, "b", ["b"], "<b>")),
    "an empty optional copy, counted": (("a", "(a|b?){1,2}", "<\\1>"), (True, "a", ["a"], "<a>")),
    "an assertion as the first copy": (("b", "a|(^|b){1,3}", "<\\1>"), (True, "b", ["b"], "<b>")),
    # The leftmost start, then the pattern's own preference, not the longest.
    "alternation prefers the left": (("ab", "a|ab", "-"), (True, "a", ["a"], "-b")),
    "a repetition is greedy": (("aab", "a{1,2}", "-"), (True, "aa", ["aa"], "-b")),
    # Assertions.
    "the end is not before a line feed": (("a\n", "a$", "-"), (False, None, [], "a\n")),
    "the shorthands are ASCII": (("é٣\u00a0", "\\w|\\d|\\s", "-"), (False, None, [], "é٣\u00a0")),
    "a dot is anything but a line feed": (("\n\r", ".", "-"), (True, "\r", ["\r"], "\n-")),
    # The groups: past the ninth they are not named, and one not taken is "".
    "ten groups": (("abcdefghij", "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)", "\\9\\1\\0"),
                   (True, "abcdefghij", ["abcdefghij"], "iaabcdefghij")),
    "a group not taken": (("b", "(a)|b", "<\\1>"), (True, "b", ["b"], "<>")),
    "a dollar is itself": (("ab", "a", "$1$&\\\\"), (True, "a", ["a"], "$1$&\\b")),
    # The largest counts and weight: `_REFUSED` holds the same, one over.
    **{f"at the limit, {pattern}": (("a" * 1001, pattern, "-"), (True, "a" * 1000, ["a" * 1000], "-a"))
       for pattern in ("a{1000}", "a{2,1000}", "(a{100}){10}")},
    "one short of the limit": (("a" * 999, "(a{100}){10}", "-"), (False, None, [], "a" * 999)),
}

#: Refusals by hand: a pattern, and `Err`'s text.
_REFUSALS = {
    "a{4294967296}": 'invalid regex: count "{4294967296}" at byte 1 is larger than 1000',
    "a{99999999999999999999999}": 'invalid regex: count "{99999999999999999999999}" at byte 1 is larger than 1000',
    "(a{100}){11}": "invalid regex: the repetitions around byte 1 repeat more than 1000 times together",
    "(?P=foo)b": 'invalid regex: "(?" at byte 0 begins a group extension; the only group is "( )"',
    "é[": 'invalid regex: "[" at byte 2 is not closed',
}


def _written(answers: tuple[bool, str | None, list[str], str]) -> str:
    matches, first, every, replaced = answers
    return " ".join(("true" if matches else "false", "-" if first is None else _x(first),
                     "[" + ",".join(map(_x, every)) + "]", _x(replaced)))


def test_repro_the_decided_points_hold_on_every_target(tmp_path: Path) -> None:
    calls = [call for call, _ in _PINS.values()] + [("a", p, "") for p in _REFUSALS]
    want = [_written(a) for _, a in _PINS.values()] + [
        " ".join(["E" + _x(text)] * 4) for text in _REFUSALS.values()]
    names = [*_PINS, *_REFUSALS]
    for host, lines in _hosts(DRIVER, "regex_pins.vera", _stdin(list(map(_line, calls))),
                              len(calls), tmp_path).items():
        wrong = [(n, _read(got), _read(w))
                 for n, got, w in zip(names, lines, want, strict=True) if got != w]
        assert not wrong, (host, wrong)


# ---------------------------------------------------------------------------
# Depth and size: the machine's stack is on the heap
# ---------------------------------------------------------------------------

_LARGE = """
private fn said(@Result<Bool, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<Bool, String>.0 {
    Ok(@Bool) -> bool_to_string(@Bool.0),
    Err(@String) -> @String.0
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @String = string_repeat("(", 100000);
  IO.print(string_concat(said(regex_match("a", string_join([@String.0, "a", string_repeat(")", 100000)], ""))), "\\n"));
  IO.print(string_concat(said(regex_match("a", @String.0)), "\\n"));
  IO.print(string_concat(said(regex_match(string_repeat("ab", 1000000), "^(a|b)*$")), "\\n"))
}
"""


def test_repro_a_deep_pattern_and_a_long_input_return_on_every_target(tmp_path: Path) -> None:
    """100,000 nested groups, the same unclosed, and two megabytes."""
    want = ["true", 'invalid regex: "(" at byte 99999 is not closed', "true"]
    assert set(map(tuple, _hosts(_LARGE, "regex_large.vera", "", 3, tmp_path).values())) == {tuple(want)}


# ---------------------------------------------------------------------------
# The cost gates: bytes, never time
# ---------------------------------------------------------------------------

_COST_HEAD = """
private fn size(@Result<Array<String>, String> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<Array<String>, String>.0 {
    Ok(@Array<String>) -> array_length(@Array<String>.0),
    Err(@String) -> 1000000000
  }
}

private fn hit(@Result<Bool, String> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<Bool, String>.0 {
    Ok(@Bool) -> if @Bool.0 then { 1 } else { 0 },
    Err(@String) -> 1000000000
  }
}

private fn width(@Result<String, String> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_length(@String.0),
    Err(@String) -> 1000000000
  }
}
"""

#: A call over an input or a replacement that grows with @Nat.0, the answer at
#: a size, and the bytes it may allocate for each one @Nat.0 counts: about half
#: as much again as it did when it was written.
_COSTS: dict[str, tuple[str, Callable[[int], int], int]] = {
    # A backtracking search takes 2^n steps to refuse these two.
    "nested": ('hit(regex_match(string_concat(string_repeat("a", @Nat.0), "b"), "^(a+)+$"))',
               lambda n: 0, 800),
    "optional": ('hit(regex_match(string_repeat("a", @Nat.0), '
                 'string_join([string_repeat("a?", 10), string_repeat("a", 10), "c"], "")))',
                 lambda n: 0, 5_800),
    "alternation": ('hit(regex_match(string_repeat("ab", @Nat.0 / 2), "(a|b)*c"))', lambda n: 0, 1_200),
    # Two ways through each copy: threads that did not meet after it would
    # double at every copy.
    "alternatives alike": ('hit(regex_match(string_repeat("a", @Nat.0), "(a|a){10}c"))', lambda n: 0, 6_000),
    # Each search of `find_all` reads to the end of the input before it knows
    # the "b" is not there: a search for each match would cost n * n.
    "every match, one pass": ('size(regex_find_all(string_repeat("a", @Nat.0), "a*b|a"))', lambda n: n, 1_900),
    "every match, nested": ('size(regex_find_all(string_repeat("a", @Nat.0), "(a*)*b|a*"))', lambda n: 1, 3_600),
    # The matches of a thread a better one replaces are garbage, once each.
    "replaced matches": ('size(regex_find_all(string_concat(string_repeat("a", @Nat.0), "b"), "a*b|a"))',
                         lambda n: 1, 1_900),
    "words": ('size(regex_find_all(string_repeat("ab ", @Nat.0 / 3), "\\\\w+"))', lambda n: n // 3, 900),
    "replace": ('width(regex_replace(string_repeat("a", @Nat.0), "([a-c]+)", "<\\\\1>"))',
                lambda n: n + 2, 900),
    # The first match alone is replaced, however many there are.
    "replace, many matches": ('width(regex_replace(string_repeat("a", @Nat.0), "a", "xy"))',
                              lambda n: n + 1, 5),
    # The replacement is read once, whether or not the pattern matches, and the
    # result is built once: a reader or a builder that copied what it had at
    # each part would cost n * n.
    "replacement text, no match": ('width(regex_replace("b", "a", string_repeat("x", @Nat.0)))', lambda n: 1, 3),
    "replacement text": ('width(regex_replace("a", "a", string_repeat("x", @Nat.0)))', lambda n: n, 5),
    "replacement parts, no match": ('width(regex_replace("b", "a", string_repeat("\\\\0", @Nat.0)))',
                                    lambda n: 1, 130),
    "replacement parts": ('width(regex_replace("a", "a", string_repeat("\\\\0", @Nat.0)))', lambda n: n, 210),
    "replacement backslashes": ('width(regex_replace("a", "a", string_repeat("\\\\\\\\", @Nat.0)))',
                                lambda n: n, 200),
    "replacement parts, no value": ('width(regex_replace("a", "a|(b)", string_repeat("\\\\1", @Nat.0)))',
                                    lambda n: 0, 220),
    # Each part copies the group's 1,000 bytes, so the result is 1,000 * n.
    "a long value, many parts": ('width(regex_replace(string_repeat("a", 1000), "(a+)", '
                                 'string_repeat("\\\\1", @Nat.0)))', lambda n: 1000 * n, 3_200),
    # 65 and 1,001 threads are live at each position of these two.
    "a class counted": ('hit(regex_match(string_repeat("a", @Nat.0), "[a-z]{1,64}@"))', lambda n: 0, 13_800),
    "a character counted": ('hit(regex_match(string_repeat("a", @Nat.0), "a{0,1000}b"))', lambda n: 0, 176_000),
    # A pattern as long as the input: two threads are live at a position, and
    # no step but theirs is looked at.
    "a literal, two threads": ('hit(regex_match(string_concat("z", string_repeat("a", @Nat.0)), '
                               'string_concat("z", string_repeat("a", @Nat.0))))', lambda n: 1, 900),
}

#: A pattern of 100 copies, which reads its whole input and does not match.
_HOLDS = 'hit(regex_match(string_repeat("a", @Nat.0), "(a|b){100}c"))'

#: A pattern of one character repeated, as long as its input.
_ITSELF = 'hit(regex_match(string_repeat("a", @Nat.0), string_repeat("a", @Nat.0)))'

#: A pattern that grows: how much more a pattern of twice the size may cost.
#: The section bounds a call by n * s * (d + 1): the counted atoms are d = 0,
#: and in a nest of repetitions s and d grow together.  The set of the steps
#: followed at a position adds the logarithm of its size.
_PATTERN_COSTS: dict[str, tuple[str, float]] = {
    "copies": ('hit(regex_match(string_repeat("a", 200), '
               'string_join([string_repeat("a?", @Nat.0), string_repeat("a", @Nat.0), "c"], "")))', 2.6),
    "count": ('hit(regex_match(string_repeat("a", 200), '
              'string_join(["(a|b){", nat_to_string(@Nat.0), "}c"], "")))', 2.6),
    "nest": ('hit(regex_match(string_repeat("a", 50), '
             'string_join([string_repeat("(", @Nat.0), "a?", string_repeat(")+", @Nat.0), "c"], "")))', 4.4),
}


def _counting(source: str, file: str) -> pipeline.Compiled:
    """The program with the runtime's work counters compiled in."""
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(source, file=file)
    assert compiled.ok, compiled.diagnostics
    return compiled


@functools.cache
def _cost_module() -> pipeline.Compiled:
    calls = [c[0] for c in _COSTS.values()] + [c[0] for c in _PATTERN_COSTS.values()] + [_HOLDS, _ITSELF]
    source = _COST_HEAD + "".join(
        f"\npublic fn c{i}(@Nat -> @Nat)\n  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  {call}\n}}\n" for i, call in enumerate(calls))
    return _counting(source, "regex_costs.vera")


def _work(name: str, n: int) -> tuple[object, dict[str, int]]:
    """What the call returns, and the work it does."""
    index = [*_COSTS, *_PATTERN_COSTS, "holds", "itself"].index(name)
    ran = pipeline.run(_cost_module(), f"c{index}", [n], budget_s=300)
    assert ran.trap is None, ran.trap
    return ran.execution.value, ran.execution.work


def _cost(name: str, n: int) -> tuple[object, int, int]:
    """What the call returns, and the bytes it allocates and copies."""
    value, work = _work(name, n)
    return value, work["alloc_bytes"], work["copied_bytes"]


@pytest.mark.parametrize("name", list(_COSTS))
def test_repro_a_call_costs_its_input_once(name: str) -> None:
    """Linear in what grows: twice the input or the replacement, twice the work."""
    _, answer, bound = _COSTS[name]
    small, large = _cost(name, 6000), _cost(name, 12000)
    assert (small[0], large[0]) == (answer(6000), answer(12000))
    assert large[1] <= bound * 12000, (name, large[1] / 12000)
    assert large[1] <= 2.2 * small[1], (name, small[1], large[1])
    assert large[2] <= bound * 12000 and large[2] <= 2.2 * small[2] + 1000, (name, small[2], large[2])


@pytest.mark.parametrize("name", list(_PATTERN_COSTS))
def test_repro_a_call_costs_its_pattern_as_the_section_says(name: str) -> None:
    ratio = _PATTERN_COSTS[name][1]
    small, large = _cost(name, 20), _cost(name, 40)
    assert small[0] == large[0] == 0
    assert large[1] <= ratio * small[1], (name, small[1], large[1])


def test_repro_a_character_repeated_costs_its_live_threads() -> None:
    """A literal of `n` times one character against itself.

    A match may start at each position, so the k-th has k threads live: the
    call costs n * n / 2, and a gate holds what each thread's step takes.
    """
    for n in (1000, 2000):
        value, allocated, _ = _cost("itself", n)
        assert value == 1
        assert allocated <= 160 * (n * n / 2), (n, allocated / (n * n / 2))


def test_repro_what_a_call_holds_does_not_grow_with_its_input() -> None:
    """The section bounds a call's memory by its pattern, never by its input.

    `alloc_bytes` cannot see this: what a collection marks is what is held.
    """
    held = {}
    for n in (500, 2000):
        value, work = _work("holds", n)
        assert value == 0 and work["collections"] > 0
        held[n] = work["marked_bytes"] / work["collections"]
    assert held[2000] <= 1.5 * held[500] and held[2000] <= 250_000, held


# ---------------------------------------------------------------------------
# The cost gates, generated
# ---------------------------------------------------------------------------

#: What a sample is made of.  "Z" is in none, so a pattern that ends in "Z"
#: matches no sample, and a call with it reads the whole input.
_SAMPLED = "ab_é😀 \n-.,]^0"

#: Two calls whose input and pattern come on a line, so that one module serves
#: every cell.  Reading the line costs the same at every size.
_COST_DRIVER = _HELPERS + _COST_HEAD + "".join(f"""
public fn {name}(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  let @Array<String> = string_split(result_unwrap_or(IO.read_line(()), ""), " ");
  if array_length(@Array<String>.0) == 2 then {{
    {read}({call}(string_repeat(unb(@Array<String>.0[0]), @Nat.0), unb(@Array<String>.0[1])))
  }} else {{
    1000000000
  }}
}}
""" for name, read, call in (("matches", "hit", "regex_match"), ("finds", "size", "regex_find_all")))


def _sample(node: oracle.Node, rng: random.Random) -> str:
    """A string *node* matches where its assertions hold."""
    kind = node[0]
    if kind == "lit":
        return str(node[1])
    if kind == "any":
        return "a"
    if kind == "set":
        held = [c for c in _SAMPLED if any(oracle._holds(x, c) for x in node[2]) != node[1]]
        return rng.choice(held or ["a"])
    if kind in ("start", "end", "word"):
        return ""
    if kind == "alt":
        return _sample(rng.choice(node[1:]), rng)
    if kind == "group":
        return _sample(node[2], rng)
    if kind == "cat":
        return "".join(_sample(x, rng) for x in node[1])
    _, x, low, high = node
    copies = rng.randint(low, low + 1 if high is None else high)
    return "".join(_sample(x, rng) for _ in range(copies))


@functools.cache
def _cost_cells() -> tuple[list[tuple[str, oracle.Node, str]], int]:
    """Patterns the language has, each with its tree and a sample of it, and
    how many drawn ones were refused."""
    rng = random.Random(1731)
    cells: list[tuple[str, oracle.Node, str]] = []
    refused = 0
    while len(cells) < 300:
        pattern = _pattern(rng, 3)
        if len(pattern) > 70:
            continue
        try:
            tree, _ = oracle.read(pattern)
        except oracle.Refused:
            refused += 1
            continue
        cells.append((pattern, tree, _sample(tree, rng) or "a"))
    return cells, refused


def _shapes(tree: oracle.Node) -> set[str]:
    """The constructs in *tree* that decide where two threads meet."""
    found: set[str] = set()

    def walk(node: oracle.Node, repeated: int, groups: int) -> None:
        kind = node[0]
        if kind == "group":
            found.add("a group" if groups == 0 else "a group in a group")
            walk(node[2], repeated, groups + 1)
        elif kind == "alt":
            found.add("alternatives" if repeated == 0 else "alternatives in a repetition")
            walk(node[1], repeated, groups)
            walk(node[2], repeated, groups)
        elif kind == "cat":
            for x in node[1]:
                walk(x, repeated, groups)
        elif kind == "rep":
            _, x, low, high = node
            found.add("a loop from none" if (low, high) == (0, None) else
                      "a loop after copies" if high is None else
                      "copies" if low == high else "optional copies")
            if repeated:
                found.add("a repetition in a repetition")
            if oracle.search(x, "", 0) is not None:
                found.add("a repetition of what may be empty")
            walk(x, repeated + 1, groups)
        elif kind in ("start", "end", "word"):
            found.add("an assertion")

    walk(tree, 0, 0)
    return found


@functools.cache
def _cost_driver() -> pipeline.Compiled:
    return _counting(_COST_DRIVER, "regex_generated_costs.vera")


def _bytes(name: str, n: int, s: str, pattern: str) -> int:
    """The bytes a call allocates and copies on *n* of *s*."""
    ran = pipeline.run(_cost_driver(), name, [n], stdin=f"{_x(s)} {_x(pattern)}\n", budget_s=60)
    assert ran.trap is None, (name, n, s, pattern, ran.trap)
    assert ran.execution.value != 1000000000, (name, pattern, "refused")
    work = ran.execution.work
    return int(work["alloc_bytes"] + work["copied_bytes"])


_CALLS = {"match": ("matches", "{}"), "every match": ("finds", "{}"), "no match": ("matches", "({})Z")}


@pytest.mark.parametrize("cell", range(300))
@pytest.mark.parametrize("call", list(_CALLS))
def test_a_generated_call_costs_its_input_once(call: str, cell: int) -> None:
    """The second doubling of the input adds twice what the first did.

    The input is a sample of the pattern repeated, and one character of it
    repeated.  2 is linear and 4 is quadratic.
    """
    name, form = _CALLS[call]
    pattern, _, sample = _cost_cells()[0][cell]
    for s in dict.fromkeys((sample, sample[0])):
        small, middle, large = (_bytes(name, n, s, form.format(pattern)) for n in (100, 200, 400))
        assert large - middle <= 2.6 * (middle - small), (pattern, s, small, middle, large)


@pytest.mark.parametrize("cell", range(300))
def test_a_generated_pattern_costs_its_copies_once(cell: int) -> None:
    """Twice the copies of a pattern is at most twice the work, and the
    logarithm of the set of steps.

    Threads that come to one step and are not asked who has been there double
    at every copy, whatever the length of the input, so no growth of the input
    shows them.
    """
    pattern, _, sample = _cost_cells()[0][cell]
    for s in dict.fromkeys((sample, sample[0])):
        n = -(-40 // len(s))
        small, large = (_bytes("matches", n, s, f"({pattern}){{{copies}}}Z") for copies in (6, 12))
        assert large <= 2.6 * small, (pattern, s, small, large)


def test_the_generated_costs_reach_every_shape() -> None:
    """The cells cannot pass by being refused, or by lacking a meeting."""
    cells, refused = _cost_cells()
    assert refused <= 0.05 * (len(cells) + refused), refused
    counts = Counter(shape for _, tree, _ in cells for shape in _shapes(tree))
    assert len(counts) == 11 and min(counts.values()) >= 20, counts


# ---------------------------------------------------------------------------
# What the library's loops rest on
# ---------------------------------------------------------------------------

#: A count, a size or a position the library computes: the function that
#: computes it, its text there, a wrong one, and what the trap says: the
#: function whose contract refuses the wrong one, or the assertion that does.
_WRONG: dict[str, tuple[str, str, str, str]] = {
    "threads to follow": ("vera_regex_search",
                          r"\b\d \* (array_length\(@Array<VeraRegexStep>\.0\) \* @VeraRegexWidth\.0) \+ \d",
                          r"0 * \1", "'vera_regex_reach'"),
    "tasks to take": ("vera_regex_program", r"\b8 \* ", "0 * ", "$rp_write'"),
    "steps of alternatives": ("vera_regex_join", r"(@Nat\.7 \+ @Nat\.4) \+ \d", r"\1 + 9",
                              "assert(array_length(@Array<VeraRegexStep>.0) == vera_regex_size(@VeraRegexNode.0) + 1)"),
    "after a quantifier": ("vera_regex_quantifier_end", r"@Nat\.1 \+ 1(?=\n  \} else)", "@Nat.1",
                           "vera_regex_quantifier_end("),
    "after a piece": ("vera_regex_piece", r"(shorthand\(119\)\), @Nat\.2) \+ 2", r"\1", "vera_regex_piece("),
    "after an item": ("vera_regex_class", r"(@Array<Nat>\.0, @Nat\.0) \+ 2", r"\1", "$rc_item("),
    "after a class": ("vera_regex_class", r"(@Array<Nat>\.0\), @Nat\.1) \+ 1", r"\1 % 5", "$rc_items("),
}

_WRONG_CALLER = """
public fn found(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  match regex_find_all("aab xab ab", "\\\\b(a|[\\\\wc-d]b)+") {
    Ok(@Array<String>) -> array_length(@Array<String>.0),
    Err(@String) -> 1000
  }
}
"""


@pytest.mark.parametrize("name", list(_WRONG))
def test_repro_a_wrong_count_in_the_library_traps(name: str) -> None:
    """What a loop of the library rests on is a contract, not a comment.

    With the count wrong the program stops at the contract that states it: it
    does not go on with part of the threads, the program or the texts.
    """
    assert pipeline.run(pipeline.compile(_WRONG_CALLER, file="wrong.vera"), "found").execution.value == 2
    function, right, wrong, holds = _WRONG[name]
    text = (LIBRARY / "regex.vera").read_text(encoding="utf-8")
    start, end = _declaration_span(text, function)
    declaration, count = re.subn(right, wrong, text[start:end])
    assert count == 1, (name, count)
    with edited_library({function: declaration}, f"regex_{list(_WRONG).index(name)}"):
        ran = pipeline.run(pipeline.compile(_WRONG_CALLER, file="wrong.vera"), "found")
    assert ran.trap is not None, ran.execution.value
    assert ran.trap.kind in ("contract_violation", "assertion_failed") and holds in str(ran.trap), ran.trap
