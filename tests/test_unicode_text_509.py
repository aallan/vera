"""Class instrument: the text built-ins read Unicode 18.0.0, the same on every
target (#509, spec §9.6.14 and §9.6.22).

The class is every string on which one of the fourteen functions of
`vera/library/unicode.vera` could give a result other than the one the spec
decides, or a different one on one target than on another.  They are Vera
source compiled into the module, so no host's own tables are read; the
instrument holds the one implementation to `tests/unicode_spec_oracle.py`,
which writes the spec's rules a second time.

**Every scalar value**, natively: all 1,112,064 go through the classifiers,
the white-space functions, the three mappings, a sigma in four positions
around each, and the number of clusters in nine contexts around each.  What
the functions are held to is the values the library's tables hold, and
`tests/test_unicode_tables_509.py` holds those to the data files' digests, so
the two together hold every answer to the Unicode Character Database.

**The strings**, on the native runtime, in Node (the browser runtime) and as a
WASI 0.2 component, each through all fourteen functions:

* every ASCII character, alone;
* **edges**: for each property and mapping, the characters either side of its
  first and last changes of value and of others between, which are its table's
  first and last rows, alone and beside a letter, a space and a sigma;
* **lengths**: for each mapping, a character of every pair of byte lengths and
  every number of characters it maps to;
* **classes**: every ordered pair of the classes the classifiers tell apart,
  in ASCII and outside it, and one of each at every position of a string of
  another;
* **sigma**: every string of up to five letters over the classes the final
  sigma rule tells apart;
* **clusters**: every string of up to three characters over the classes the
  cluster rules tell apart, seeded longer ones, and the 853 strings of the
  standard's own test of those rules;
* **spaces**: every string of up to four characters over white space of one,
  two and three bytes, letters, and a space that is not White_Space.

That test is `tests/fixtures/unicode/`'s file, a copy of the Unicode Character
Database's `GraphemeBreakTest.txt`, whose licence stands in
`THIRD_PARTY_LICENSES.md`.  Its boundaries are read from the file, not from the
oracle.

The rules that need a reader's eye are the unparametrised tests: each cluster
rule of the spec's table by a string of its own, and the examples the standard
gives of the final sigma.  `REMOVED`'s names are refused here too.
"""

from __future__ import annotations

import base64
import functools
import hashlib
import itertools
import json
import random
import unicodedata
from collections.abc import Iterable
from pathlib import Path

import pytest

from tests import pipeline
from tests import unicode_spec_oracle as oracle
from tests.kept import kept
from tests.node_helpers import needs_node
from tests.test_builtin_names_509 import REMOVED
from tests.test_html_in_module_1731 import _browser, _native, _stdin, _wasi

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/unicode.vera",
    "vera/library/string.vera",
    "vera/prelude.py",
])

BOOLS = ("string_is_digit", "string_is_alpha", "string_is_alphanumeric",
         "string_is_whitespace", "string_is_upper", "string_is_lower")
TEXTS = ("string_upper", "string_lower", "string_capitalize", "string_strip",
         "string_trim_start", "string_trim_end")
LISTS = ("string_words", "string_graphemes")
FUNCTIONS = (*BOOLS, *TEXTS, *LISTS)

# ---------------------------------------------------------------------------
# The driver: a string a line, in base 64, and its row of answers
# ---------------------------------------------------------------------------

_LOOP = """
private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    IO.print(string_concat(row(result_unwrap_or(base64_decode(result_unwrap_or(IO.read_line(()), "")), "bad line")), "\\n"));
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

#: How the driver prints a list: its length, a colon, then each element in
#: base64 with a comma between.  The length is there because the elements
#: alone print an empty list and a list of one empty string as the same text.
_LIST = """\
private fn list(@Array<String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat(nat_to_string(array_length(@Array<String>.0)), string_concat(":", string_join(array_map(@Array<String>.0, fn(@String -> @String) effects(pure) { base64_encode(@String.0) }), ",")))
}
"""

DRIVER = """\
private fn bit(@Bool -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { "Y" } else { "N" }
}

""" + _LIST + """\

private fn row(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_join([%s], " ")
}
""" % ", ".join([*(f"bit({f}(@String.0))" for f in BOOLS),
                 *(f"base64_encode({f}(@String.0))" for f in TEXTS),
                 *(f"list({f}(@String.0))" for f in LISTS)]) + _LOOP


def _b64(text: str) -> str:
    return base64.b64encode(text.encode("utf-8")).decode("ascii")


def _held(parts: Iterable[str]) -> str:
    """What the driver's `list` prints for *parts*."""
    encoded = list(map(_b64, parts))
    return f"{len(encoded)}:" + ",".join(encoded)


def _parts(held: str) -> list[str]:
    """The list the driver's `list` printed as *held*."""
    count, _, encoded = held.partition(":")
    parts = [base64.b64decode(part).decode("utf-8") for part in encoded.split(",")] if int(count) else []
    assert _held(parts) == held, held
    return parts


def expected(text: str) -> str:
    """The row the driver prints for *text*."""
    return " ".join([
        *("Y" if getattr(oracle, f)(text) else "N" for f in BOOLS),
        *(_b64(getattr(oracle, f)(text)) for f in TEXTS),
        *(_held(getattr(oracle, f)(text)) for f in LISTS)])


def _wrong(text: str, got: str) -> list[str]:
    """Each function whose answer on *text* is not the oracle's."""
    want = expected(text)
    if got == want:
        return []
    return [f"{f}({text!a}): got {g}, want {w}"
            for f, g, w in zip(FUNCTIONS, got.split(" "), want.split(" "), strict=True) if g != w]


# ---------------------------------------------------------------------------
# The strings
# ---------------------------------------------------------------------------

PROPERTIES = ("White_Space", "Nd", "Alphabetic", "Case", "Case_Ignorable",
              "Uppercase_Mapping", "Lowercase_Mapping", "Titlecase_Mapping", "Grapheme")
MAPPINGS = ("Uppercase_Mapping", "Lowercase_Mapping", "Titlecase_Mapping")


def _scalar(cp: int) -> bool:
    return 0 <= cp < 0x110000 and not 0xD800 <= cp < 0xE000


def _changes(name: str) -> list[int]:
    """The code points outside ASCII at which the value of *name* changes:
    for a mapping, whether the character is mapped, and where it is not the
    upper case for the title, which is what its table's rows hold."""
    held: list[object] = list(oracle.values(name))
    if name in MAPPINGS:
        rest = (oracle.values("Uppercase_Mapping") if name == "Titlecase_Mapping"
                else [chr(cp) for cp in range(0x110000)])
        held = [value != other for value, other in zip(held, rest, strict=True)]
    return [cp for cp in range(0x81, 0x110000) if held[cp] != held[cp - 1]]


def _edges(name: str) -> tuple[str, ...]:
    changes = _changes(name)
    chosen = {*changes[:2], *changes[-2:], *changes[::max(1, len(changes) // 40)]}
    chars = [chr(at) for cp in sorted(chosen) for at in (cp - 1, cp) if _scalar(at)]
    return tuple(t.format(c) for c in dict.fromkeys(chars)
                 for t in ("{}", "a{}", " {} ", "Α{}Σ", "{}Σ", "ΑΣ{}Α"))


def _lengths(name: str) -> tuple[str, ...]:
    """The first and the last character of each shape the mapping takes."""
    shapes: dict[tuple[int, int, int], list[str]] = {}
    for cp in filter(_scalar, range(0x110000)):
        to = oracle.values(name)[cp]
        if to != chr(cp):
            shape = (len(chr(cp).encode("utf-8")), len(to.encode("utf-8")), len(to))
            shapes.setdefault(shape, []).append(chr(cp))
    ends = [c for found in shapes.values() for c in (found[0], found[-1])]
    return tuple(t.format(c) for c in dict.fromkeys(ends) for t in ("{}", "x{}y", "{0}{0}"))


#: A character of each class the classifiers tell apart, in ASCII and not.
CLASSES = {
    "digit": "7", "upper": "Q", "lower": "q", "space": " ", "other": "!",
    "wide digit": "٣", "wide upper": "É", "wide lower": "ß", "title": "ǅ",
    "wide space": "\u3000", "caseless letter": "漢", "mark": "\u0301",
    "letter number": "Ⅷ", "wide other": "—",
}


def _classes() -> tuple[str, ...]:
    chars = list(CLASSES.values())
    out = [a + b for a in chars for b in chars]
    for base, other in itertools.permutations(chars, 2):
        out += [base * at + other + base * (2 - at) for at in range(3)]
    return tuple(dict.fromkeys(out))


#: A sigma, a cased letter, one that is only case-ignorable, one that is both
#: and one that is neither.
SIGMAS = "ΣΑ\u0301\u0345-"
SPACES = " \n\u0085\u2003aé\u200b"


def _words(alphabet: str, longest: int, first: str) -> tuple[str, ...]:
    return tuple(first + "".join(rest) for n in range(longest)
                 for rest in itertools.product(alphabet, repeat=n))


@functools.cache
def _cluster_letters() -> dict[str, str]:
    """A character of each value the cluster rules read: the middle one."""
    found: dict[str, list[int]] = {}
    for cp in filter(_scalar, range(0x110000)):
        found.setdefault(oracle.values("Grapheme")[cp], []).append(cp)
    return {value: chr(cps[len(cps) // 2]) for value, cps in sorted(found.items())}


#: The Unicode Character Database's test of the cluster rules, a copy of the
#: file of the version the tables are, byte for byte.
BREAK_TEST = (oracle.ROOT / "tests" / "fixtures" / "unicode"
              / f"GraphemeBreakTest-{oracle.tables().VERSION}.txt")
BREAK_TEST_SHA256 = "b0cf047ee94485bbdc846de2b902f5f8a815f6b674f9d04223cddadd91c9df31"


@functools.cache
def _break_test() -> tuple[tuple[str, ...], ...]:
    """The clusters of each line of the file: code points in hexadecimal,
    with a division sign at each boundary and a multiplication sign where
    there is none."""
    found = []
    for line in BREAK_TEST.read_text(encoding="utf-8").splitlines():
        marked = line.partition("#")[0].split()
        if marked:
            assert marked[0] == marked[-1] == "\u00f7", line
            clusters = " ".join(marked[1:-1]).split("\u00f7")
            found.append(tuple("".join(chr(int(cp, 16)) for cp in c.replace("\u00d7", " ").split())
                               for c in clusters))
    return tuple(found)


def _long_clusters() -> tuple[str, ...]:
    rnd = random.Random(509)
    letters = list(_cluster_letters().values())
    return tuple("".join(rnd.choices(letters, k=rnd.randint(4, 14))) for _ in range(3000))


GROUPS = {
    "ascii": lambda: ("", *map(chr, range(128))),
    **{f"edges of {name}": functools.partial(_edges, name) for name in PROPERTIES},
    **{f"lengths of {name}": functools.partial(_lengths, name) for name in MAPPINGS},
    "classes": _classes,
    **{f"sigma {ord(c):04X}": functools.partial(_words, SIGMAS, 5, c) for c in SIGMAS},
    **{f"spaces {ord(c):04X}": functools.partial(_words, SPACES, 4, c) for c in SPACES},
    "long clusters": _long_clusters,
    "the standard's break test": lambda: tuple(map("".join, _break_test())),
}
#: One group for each value the cluster rules read, named by its place, since
#: the values are the tables' own.
CLUSTERS = 19


@kept
def _strings(group: str) -> tuple[str, ...]:
    if group.startswith("clusters "):
        letters = list(_cluster_letters().values())
        return _words("".join(letters), 3, letters[int(group.split(" ")[1])])
    made: tuple[str, ...] = GROUPS[group]()
    return made


GROUP_NAMES = (*GROUPS, *(f"clusters {n}" for n in range(CLUSTERS)))


@kept
def _answers(host: str, tmp: str) -> dict[str, tuple[str, ...]]:
    """Every group's rows on *host*, from one run of the driver."""
    strings = [s for name in GROUP_NAMES for s in _strings(name)]
    stdin, count = _stdin(list(map(_b64, strings))), len(strings)
    if host == "native":
        rows = _native(DRIVER, "unicode_driver.vera", stdin, count)
    else:
        run = {"browser": _browser, "wasi": _wasi}[host]
        rows = run(DRIVER, "unicode_driver.vera", stdin, count, Path(tmp))
    left = iter(rows)
    return {name: tuple(itertools.islice(left, len(_strings(name)))) for name in GROUP_NAMES}


@pytest.fixture(scope="module")
def folder(tmp_path_factory: pytest.TempPathFactory) -> str:
    return str(tmp_path_factory.mktemp("unicode_text"))


HOSTS = ["native", pytest.param("browser", marks=needs_node), "wasi"]


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("group", GROUP_NAMES)
def test_each_string_through_each_function(group: str, host: str, folder: str) -> None:
    rows = _answers(host, folder)[group]
    wrong = [line for text, got in zip(_strings(group), rows, strict=True)
             for line in _wrong(text, got)]
    assert not wrong, f"{len(wrong)} answers, the first: " + "\n".join(wrong[:10])


def test_the_strings_hold_every_axis() -> None:
    """Each group holds what the docstring says of it."""
    assert set(_cluster_letters()) >= {"CR/None/N", "LV/None/N", "LVT/None/N", "Other/None/Y"}
    assert len(_cluster_letters()) == CLUSTERS
    letters = "".join(_cluster_letters().values())
    assert len({s for n in range(CLUSTERS) for s in _strings(f"clusters {n}")}) == 19 + 19 ** 2 + 19 ** 3
    assert "".join(letters[:3]) in _strings("clusters 0")
    assert "ΑΣ\u0345-" in _strings("sigma 0391")
    for name in PROPERTIES:
        changes = _changes(name)
        for cp in (changes[0], changes[-1]):
            assert chr(cp) in _strings(f"edges of {name}"), (name, hex(cp))
    grown = {len(oracle.string_upper(c)) for c in _strings("lengths of Uppercase_Mapping")
             if len(c) == 1}
    assert grown == {1, 2, 3}


# ---------------------------------------------------------------------------
# Every scalar value, on the native runtime
# ---------------------------------------------------------------------------

_AROUND = ("Α{}Σ", "{}Σ", "ΑΣ{}Α", "ΑΣ{}")
#: Contexts whose cluster counts differ for any two values the rules read.
_BESIDE = ("\u1161{}", "{}\u1161", "{}\u11a8", "{}🇦", "\u094d{}क", "{}क",
           "👶{}\u200d👶", "\r{}", "{}\n")

_SCALARS = """\
private fn bit(@Bool, @Nat -> @Nat)
  requires(@Nat.0 <= 32)
  ensures(@Nat.result <= 32)
  effects(pure)
{
  if @Bool.0 then { @Nat.0 } else { 0 }
}

private fn all(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_join([
    nat_to_string(bit(string_is_digit(@String.0), 1) + bit(string_is_alpha(@String.0), 2) + bit(string_is_alphanumeric(@String.0), 4) + bit(string_is_whitespace(@String.0), 8) + bit(string_is_upper(@String.0), 16) + bit(string_is_lower(@String.0), 32)),
    nat_to_string(bit(string_strip(@String.0) == "", 1) + bit(string_trim_start(@String.0) == "", 2) + bit(string_trim_end(@String.0) == "", 4) + bit(array_length(string_words(string_join(["x", @String.0, "x"], ""))) == 2, 8)),
    string_upper(@String.0), string_lower(@String.0), string_capitalize(@String.0),
%s
%s
  ], "\\u{0}")
}

private fn row(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  base64_encode(string_join(array_map(string_chars(@String.0), fn(@String -> @String) effects(pure) { all(@String.0) }), "\\u{0}"))
}
""" % ("\n".join(f'    string_lower(string_replace("{t}", "{{}}", @String.0)),' for t in _AROUND),
       ",\n".join(f'    nat_to_string(array_length(string_graphemes(string_replace("{t}", "{{}}", @String.0))))'
                  for t in (t.replace("\r", "\\r").replace("\n", "\\n") for t in _BESIDE))) + _LOOP


@functools.cache  # kept-exempt: the values the cluster rules read, one member of each
def _beside(value: str, a_member: str) -> tuple[str, ...]:
    return tuple(str(len(oracle.string_graphemes(t.replace("{}", a_member)))) for t in _BESIDE)


@functools.cache  # kept-exempt: the values the cluster rules read, nineteen of them
def _member(value: str) -> str:
    return _cluster_letters()[value]


def _all(c: str) -> list[str]:
    classes = sum(1 << n for n, f in enumerate(BOOLS) if getattr(oracle, f)(c))
    space = oracle.string_is_whitespace(c)
    value = oracle.values("Grapheme")[ord(c)]
    return [str(classes), "15" if space else "0",
            oracle.string_upper(c), oracle.string_lower(c), oracle.string_capitalize(c),
            *(oracle.string_lower(t.replace("{}", c)) for t in _AROUND),
            *_beside(value, _member(value))]


@pytest.mark.parametrize("plane", range(17))
def test_every_scalar_value(plane: int) -> None:
    """Every function's answer for every character of the plane."""
    chars = [chr(cp) for cp in range(plane << 16, (plane + 1) << 16) if _scalar(cp)]
    # A part of a plane a line, so that no line is a megabyte.
    parts = [chars[at:at + 0x2000] for at in range(0, len(chars), 0x2000)]
    rows = _native(_SCALARS, "unicode_scalars.vera",
                   _stdin([_b64("".join(part)) for part in parts]), len(parts))
    assert sum(map(len, parts)) == (0xF800 if plane == 0 else 0x10000)
    for part, line in zip(parts, rows, strict=True):
        want = [_all(c) for c in part]
        got = base64.b64decode(line).decode("utf-8")
        if got != "\0".join(field for row in want for field in row):
            # The NUL is itself a character of plane 0; its row is first.
            fields = got.split("\0")
            for c, row in zip(part, want, strict=True):
                if c != "\0":
                    assert fields[:len(row)] == row, (hex(ord(c)), fields[:len(row)], row)
                fields = fields[len("\0".join(row).split("\0")):]
            pytest.fail(f"plane {plane}: the rows differ")


def test_the_contexts_tell_every_cluster_class_apart() -> None:
    """So `test_every_scalar_value` would see a character in a wrong class."""
    seen = {_beside(value, member) for value, member in _cluster_letters().items()}
    assert len(seen) == CLUSTERS


# ---------------------------------------------------------------------------
# The reported instances and the rules, unparametrised
# ---------------------------------------------------------------------------


def _row_of(text: str) -> dict[str, str]:
    [line] = _native(DRIVER, "unicode_driver.vera", _stdin([_b64(text)]), 1)
    return dict(zip(FUNCTIONS, line.split(" "), strict=True))


def _text(function: str, text: str) -> str:
    return base64.b64decode(_row_of(text)[function]).decode("utf-8")


def _clusters(text: str) -> list[str]:
    return _parts(_row_of(text)["string_graphemes"])


def test_repro_case_outside_ascii() -> None:
    """The case functions changed ASCII letters alone."""
    assert _text("string_upper", "Straße, καλημέρα") == "STRASSE, ΚΑΛΗΜΈΡΑ"
    assert _text("string_lower", "ÉCOLE ΟΔΟΣ") == "école οδος"
    assert _text("string_capitalize", "éCOLE") == "École"
    assert _text("string_capitalize", "ǆ") == "ǅ"
    assert _text("string_capitalize", "ß") == "Ss"


def test_repro_classes_outside_ascii() -> None:
    """The classes were ASCII's."""
    rows = {t: _row_of(t) for t in ("é", "٣", "ÉA", "ß", "漢", "½")}
    assert rows["é"]["string_is_alpha"] == rows["漢"]["string_is_alpha"] == "Y"
    assert rows["٣"]["string_is_digit"] == rows["٣"]["string_is_alphanumeric"] == "Y"
    assert rows["½"]["string_is_digit"] == "N"
    assert rows["ÉA"]["string_is_upper"] == rows["ß"]["string_is_lower"] == "Y"
    # A title-case letter is of neither case, whatever stands beside it.
    assert _row_of("Aǅ")["string_is_upper"] == _row_of("aǅ")["string_is_lower"] == "N"


def test_repro_white_space_outside_ascii() -> None:
    text = "\u00a0a\u3000b\u2028"
    assert _text("string_strip", text) == "a\u3000b"
    assert _text("string_trim_start", text) == "a\u3000b\u2028"
    assert _text("string_trim_end", text) == "\u00a0a\u3000b"
    assert _row_of(text)["string_words"] == _held("ab")
    assert _row_of("\u200b")["string_is_whitespace"] == "N"


def test_repro_a_classifier_reads_every_character() -> None:
    """The first of them read the first byte alone, and `""` was true."""
    assert _row_of("1abc")["string_is_digit"] == "N"
    assert {_row_of("")[f] for f in BOOLS} == {"N"}
    assert _text("string_capitalize", "aBC dEF") == "Abc def"


def test_repro_final_sigma_the_standards_examples() -> None:
    """Core specification 18.0, §3.13.1, below Table 3-17: U+0345 is Cased and
    Case_Ignorable, and `*` is possessive.  Alone before the sigma it is no
    cased letter; after a capital alpha it is passed over.  Alone after the
    sigma it leaves it final; before a capital alpha it does not."""
    assert _text("string_lower", "\u0345Σ") == "\u0345σ"
    assert _text("string_lower", "Α\u0345Σ") == "α\u0345ς"
    assert _text("string_lower", "ΑΣ\u0345") == "ας\u0345"
    assert _text("string_lower", "ΑΣ\u0345Α") == "ασ\u0345α"
    assert _text("string_lower", "ʰΣ") == "ʰσ"
    # ASCII's own Case_Ignorable characters, and one that is not.
    for between in "'.:^`":
        assert _text("string_lower", f"Α{between}Σ") == f"α{between}ς"
        assert _text("string_lower", f"ΑΣ{between}Α") == f"ασ{between}α"
    assert _text("string_lower", "Α-Σ") == "α-σ"


def test_repro_final_sigma_of_every_letter_that_is_both() -> None:
    """The 330 characters that are Cased and Case_Ignorable, in the positions
    of the standard's examples: the oracle's answers, and Python's for those
    its version of Unicode has assigned."""
    both = [chr(cp) for cp in filter(_scalar, range(0x110000))
            if oracle.values("Case")[cp] != "None" and oracle.values("Case_Ignorable")[cp] == "Y"]
    assert len(both) == 330
    texts = [t.replace("{}", c) for c in both for t in _AROUND]
    rows = _native(DRIVER, "unicode_driver.vera", _stdin(list(map(_b64, texts))), len(texts))
    at = FUNCTIONS.index("string_lower")
    got = [base64.b64decode(row.split(" ")[at]).decode("utf-8") for row in rows]
    assert got == list(map(oracle.string_lower, texts))
    known = [(t, g) for t, g in zip(texts, got, strict=True)
             if all(unicodedata.category(c) != "Cn" for c in t)]
    # The floor is the count for the oldest Unicode data a supported Python
    # has: 14.0 in Python 3.11 assigns 205 of the 330, in four positions.
    # Python 3.12 has 15.0, which assigns 267.
    assert len(known) >= 205 * len(_AROUND)
    assert [(t, g) for t, g in known if t.lower() != g] == []


def test_repro_capitalize_reads_a_sigma_in_the_whole_string() -> None:
    assert _text("string_capitalize", "ΑΣ") == "Ας"
    assert _text("string_capitalize", "Σ") == "Σ"
    assert _text("string_capitalize", "ΣΣ") == "Σς"


def test_repro_the_standards_test_of_the_cluster_rules() -> None:
    """Every line of the Unicode Character Database's own test, against the
    boundaries the file marks."""
    assert hashlib.sha256(BREAK_TEST.read_bytes()).hexdigest() == BREAK_TEST_SHA256
    lines = _break_test()
    assert len(lines) == 853
    texts = ["".join(clusters) for clusters in lines]
    rows = _native(DRIVER, "unicode_driver.vera", _stdin(list(map(_b64, texts))), len(texts))
    at = FUNCTIONS.index("string_graphemes")
    wrong = [(ascii(want), row.split(" ")[at]) for want, row in zip(lines, rows, strict=True)
             if row.split(" ")[at] != _held(want)]
    assert not wrong, wrong[:5]
    # And the oracle, which the other strings and the other hosts are held to.
    assert [tuple(oracle.string_graphemes(t)) for t in texts] == list(lines)


def test_repro_gb3_cr_lf() -> None:
    assert _clusters("a\r\nb") == ["a", "\r\n", "b"]


def test_repro_gb4_gb5_controls() -> None:
    """After a control, and before one: a mark after a line end joins
    nothing, and a prepended mark takes no control."""
    assert _clusters("\n\u0301a") == ["\n", "\u0301", "a"]
    assert _clusters("\u0600\r\r") == ["\u0600", "\r", "\r"]


def test_repro_gb6_gb7_gb8_hangul() -> None:
    """A lead and a vowel and a trail are a syllable; GB8: after a syllable
    with its trail another trail joins and a vowel does not."""
    assert _clusters("\u1112\u1161\u11ab") == ["\u1112\u1161\u11ab"]
    assert _clusters("\u1100\u1100각") == ["\u1100\u1100각"]
    assert _clusters("가\u1161\u11a8") == ["가\u1161\u11a8"]
    assert _clusters("각\u11a8\u1161") == ["각\u11a8", "\u1161"]
    assert _clusters("가각") == ["가", "각"]
    assert _clusters("\u1161\u1100") == ["\u1161", "\u1100"]


def test_repro_gb9_gb9a_marks_join() -> None:
    assert _clusters("e\u0301\u0323x\u200d") == ["e\u0301\u0323", "x\u200d"]
    assert _clusters("कि") == ["कि"]


def test_repro_gb9b_prepend() -> None:
    assert _clusters("\u06001\u0600") == ["\u06001", "\u0600"]


def test_repro_gb9c_conjuncts() -> None:
    """Since 18.0 a consonant joins a linker whatever stands before it, and
    marks may stand between; without a linker it does not."""
    assert _clusters("क्षa") == ["क्ष", "a"]
    assert _clusters("a\u094dक") == ["a\u094dक"]
    assert _clusters("क\u094d\u200dष") == ["क\u094d\u200dष"]
    assert _clusters("क\u093cष") == ["क\u093c", "ष"]
    assert _clusters("क\u094da") == ["क\u094d", "a"]


def test_repro_gb11_pictographs() -> None:
    """A pictograph joins one across a ZWJ, with a skin tone between, or an
    Extend that has no Indic_Conjunct_Break (U+200C); a letter before the ZWJ
    does not, and nor does an adjacent pictograph."""
    assert _clusters("👩\u200c\u200d🚀") == ["👩\u200c\u200d🚀"]
    assert _clusters("👩🏽\u200d🚀") == ["👩🏽\u200d🚀"]
    assert _clusters("a\u200d🚀") == ["a\u200d", "🚀"]
    assert _clusters("👩🚀") == ["👩", "🚀"]


def test_repro_gb12_gb13_flags() -> None:
    """Regional indicators pair from the first of the run."""
    assert _clusters("🇬🇧🇫🇷🇩") == ["🇬🇧", "🇫🇷", "🇩"]
    assert _clusters("a🇬🇧🇫🇷") == ["a", "🇬🇧", "🇫🇷"]
    assert _clusters("🇬\u200d🇧🇫") == ["🇬\u200d", "🇧🇫"]


def test_repro_gb999_the_rest() -> None:
    assert _clusters("ab漢字") == ["a", "b", "漢", "字"]
    assert _clusters("") == []


_LISTS = _LIST + """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(string_concat(list([]), "\\n"));
  IO.print(string_concat(list([""]), "\\n"));
  IO.print(string_concat(list(["", ""]), "\\n"))
}
"""


def test_repro_an_empty_list_prints_as_no_other_list() -> None:
    """The driver prints the length of a list before its elements.  The
    elements alone print no elements and one empty element as the same text,
    and a function that returned `[""]` for `[]` would pass."""
    lists: list[list[str]] = [[], [""], ["", ""]]
    printed = _native(_LISTS, "unicode_lists.vera", "", len(lists))
    assert printed == [_held(parts) for parts in lists]
    assert len(set(printed)) == len(lists)
    assert [_parts(held) for held in printed] == lists
    assert _row_of("")["string_graphemes"] == _row_of(" ")["string_words"] == _held([])


_LAWS = """\
private fn row(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @String = string_upper(@String.0);
  let @String = string_lower(@String.1);
  if string_upper(@String.1) == @String.1 && string_lower(@String.0) == @String.0 then { "Y" } else { "N" }
}
""" + _LOOP


def test_repro_the_laws_of_the_case_mappings() -> None:
    """Spec §9.6.22: upper and lower are each idempotent, over every character
    of the planes that hold a cased one; lower of a join is not the join of
    the lowers; and a cased letter need have no upper case."""
    planes = [" ".join(chr(cp) for cp in range(at, at + 0x1000) if _scalar(cp))
              for at in range(0, 0x20000, 0x1000)]
    lines = _native(_LAWS, "unicode_laws.vera", _stdin(list(map(_b64, planes))), len(planes))
    assert lines == ["Y"] * len(planes)
    assert _text("string_lower", "Α") + _text("string_lower", "Σ") != _text("string_lower", "ΑΣ")
    assert _row_of("ª")["string_is_lower"] == "Y"
    assert _text("string_upper", "ª") == "ª"


#: What each function is given a hundred times more of: text it maps in part,
#: a cluster of each kind, white space of every length, and a sigma whose
#: neighbours are passed over.
_COST_UNIT = "Aß ǆΣ\u0345\u0301é\u3000🇬🇧👩\u200d🚀क्ष\r\n"


def _work(count: int) -> dict[str, dict[str, int]]:
    """The work of a run of each function on the unit *count* times over."""
    calls = {f: f"string_length({f}(@String.0))" for f in TEXTS}
    calls |= {f: f"array_length({f}(@String.0))" for f in LISTS}
    unit = json.dumps(_COST_UNIT, ensure_ascii=False)
    source = "\n".join(
        f"public fn w_{f}(@Nat -> @Int)\n  requires(@Nat.0 < 10000)\n  ensures(true)\n"
        f"  effects(pure)\n{{\n  let @String = string_repeat({unit}, @Nat.0);\n  {call}\n}}\n"
        for f, call in calls.items())
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(source, file="unicode_cost.vera")
    assert compiled.ok, compiled.diagnostics
    return {f: dict(pipeline.run(compiled, f"w_{f}", [count], budget_s=120).execution.work)
            for f in calls}


def test_repro_every_text_function_allocates_linearly() -> None:
    """A hundred times the text allocates and copies at most twice a hundred
    times the bytes: no function copies again what it has built."""
    small, large = _work(20), _work(2000)
    for function in (*TEXTS, *LISTS):
        for counter in ("alloc_bytes", "copied_bytes"):
            less, more = small[function][counter], large[function][counter]
            assert 0 < more <= 200 * less, (function, counter, less, more)


def test_repro_a_long_run_neither_grows_the_stack_nor_scans_again() -> None:
    """Every loop is a tail call, over a run of each kind a rule looks across:
    marks before a sigma and after it, one flag of many indicators, marks in
    a pictograph's cluster, and white space."""
    n = 40_000
    texts = {"Α" + "\u0301" * n + "Σ" + "\u0345" * n: ("string_lower", _b64("α" + "\u0301" * n + "ς" + "\u0345" * n)),
             "🇬" * n: ("string_graphemes", _held(["🇬🇬"] * (n // 2))),
             "👩" + "\u0301" * n + "\u200d👩": ("string_graphemes", _held(["👩" + "\u0301" * n + "\u200d👩"])),
             "\u3000" * n + "a": ("string_strip", _b64("a")),
             " " * n: ("string_words", _held([]))}
    for text, (function, want) in texts.items():
        assert _row_of(text)[function] == want, (function, ascii(text[:3]))


@pytest.mark.parametrize("old", REMOVED)
def test_repro_an_old_name_is_refused(old: str) -> None:
    """Each old name is gone, with no alias: a call is an unresolved
    function (E200).  `to_string` was a second spelling of
    `int_to_string`, so it takes an `@Int`."""
    arg = "Int" if old == "to_string" else "String"
    result = "Bool" if old.startswith("is_") else "String"
    src = (f"public fn f(@{arg} -> @{result})\n  requires(true)\n"
           f"  ensures(true)\n  effects(pure)\n{{\n  {old}(@{arg}.0)\n}}\n")
    checked = pipeline.check(src, file="old.vera")
    assert [d.error_code for d in checked.diagnostics] == ["E200"], [
        (d.error_code, d.description) for d in checked.diagnostics]
