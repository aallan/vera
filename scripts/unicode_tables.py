#!/usr/bin/env python
"""Hold the Unicode tables of the standard library to the Unicode Character
Database, and write them (#509).

    python scripts/unicode_tables.py --check
    python scripts/unicode_tables.py --write
    python scripts/unicode_tables.py --write DATA

The text built-ins read their properties and case mappings from the block at
the end of ``vera/library/unicode.vera``, between the ``unicode_tables``
markers.  This file is the one place that says which version of Unicode that
is (:data:`VERSION`, which ``render_lists.py`` writes into the documents that
name it), which data files it is read from (:data:`CHECKSUMS`), and what each
property's values are (:data:`DIGESTS`).

The data files are not in the repository, so the check does without them.
``DIGESTS`` holds, for each property and each mapping, the SHA-256 of its
values over every scalar value (:func:`digest`), computed from the data files.
``--check`` decodes the block, compares each property's digest, and encodes
the decoded values again, which must give the block byte for byte.  So the
block holds the standard's values, in the one form this file writes, and a
change to either is refused.

``--write`` encodes the values the block holds again, for a change to the
form of a table that reads as before; it needs no data file.  ``--write
DATA`` reads the values from the files of the folder ``DATA`` instead.  Only
a new version of Unicode needs that: put its files' checksums and its version
here, and the digests the command prints when they differ, after they have
been compared with a second reading of the files.

A digest covers every scalar value the block answers for: the tables hold no
ASCII character, whose classes and cases ``unicode.vera`` states in its
functions, so a table's digest begins at U+0080, and ``White_Space``'s, which
is a test and not a table, at U+0000.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = "vera/library/unicode.vera"
BEGIN = "-- unicode_tables:begin\n"
END = "-- unicode_tables:end\n"

VERSION = "18.0.0"

#: The SHA-256 of each data file of :data:`VERSION` the values are read from.
CHECKSUMS = {
    "DerivedCoreProperties.txt":
        "09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9",
    "DerivedGeneralCategory.txt":
        "d6b151d2d40ee9b1876d26f417980f45ffae47b6055ccf7203cb31f07a030f94",
    "GraphemeBreakProperty.txt":
        "0839dcb79e4ac639ecd538b1abf7c9d22e3f9dd265b7e182d33627aa4d75b45a",
    "PropList.txt":
        "f438f532e8737bb8a2702126cdf9c4af5e357c58c7acf9d9eb2fc7c1a1d955d6",
    "SpecialCasing.txt":
        "8538dea57c184f1ef3783885ea79677b10f6efa06423717157e63712f14d1ad2",
    "UnicodeData.txt":
        "0736451de439ae7baf1425136617da495e09ee5afbe6e394374db7009ea08950",
    "emoji-data.txt":
        "80d00f8e616a0ef27fd6b8de3b758c06383b5d917e2977709578e68baf733bf1",
}

#: The SHA-256 of each property's values (:func:`digest`), from those files.
DIGESTS = {
    "White_Space":
        "0fe4e4f9c47c445df8bceb7c551814bbb1d35a0568d637b2998fb48dcbc9f1f1",
    "Nd":
        "ad248645528bbb421b662ae41a0ee6a2dd76b60b8dda056d4f098304c1aaa504",
    "Alphabetic":
        "c478a73a722516292c9f12b1e48de0a6266e86be3f8c1b5e6913a5c1dfdaf166",
    "Case":
        "ea17f9f966514d0085e08d7c9e095c51f24b5b54d77319b98bc14eed565e934d",
    "Case_Ignorable":
        "5946e66b76b3277181533d08183299bad6a15da6f4e157fe8126b8633479b50d",
    "Uppercase_Mapping":
        "a326d29b6c6b16deebe2807a8850b4e589eaf33eed025ae4385870b30d4f7fe0",
    "Lowercase_Mapping":
        "588ef4e8bdb29d147f755e0fcabc63f7d8c887f053e46c16fdcf3ce1b26d2bbe",
    "Titlecase_Mapping":
        "b45a3dc0c3a2c243cfdc5e5ec147b0132e0e42ebbbdcb71ce4c9bc894575bc8e",
    "Grapheme":
        "cea0d8ac4699ae559526b73a14c34119a88040a61778004ac40d8445a7de431e",
}

CODE_POINTS = 0x110000
ASCII = 0x80
_SURROGATES = range(0xD800, 0xE000)

#: The code point each property's digest begins at (see above).
FIRST = {"White_Space": 0}

#: A property's value for every code point.  A set's is "Y" or "N", as the
#: database writes a binary property; a mapping's is the characters mapped to.
Values = Sequence[str]


def scalars(first: int = 0) -> Iterable[int]:
    """Every scalar value from *first* on."""
    return (cp for cp in range(first, CODE_POINTS) if cp not in _SURROGATES)


def digest(name: str, values: Values) -> str:
    """The SHA-256 of the value of the property *name* at each scalar value
    it is held for, in order, each value in UTF-8 with a NUL after it."""
    text = "".join(f"{values[cp]}\0" for cp in scalars(FIRST.get(name, ASCII)))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# The values, from the data files
# ---------------------------------------------------------------------------


def _fields(data: Path, name: str) -> list[list[str]]:
    """The fields of each line of the data file *name*, once the file is
    known to be the one :data:`CHECKSUMS` names."""
    raw = (data / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != CHECKSUMS[name]:
        raise ValueError(f"{name} is not the file of Unicode {VERSION}: its"
                         " checksum is not the one CHECKSUMS gives")
    lines = (line.partition("#")[0].strip() for line in raw.decode("utf-8").splitlines())
    return [[field.strip() for field in line.split(";")] for line in lines if line]


def _spread(rows: Iterable[tuple[str, str]], rest: str) -> list[str]:
    """The value of every code point: each row's, over the code points its
    first field names, and *rest* elsewhere."""
    out = [rest] * CODE_POINTS
    for where, value in rows:
        low, _, high = where.partition("..")
        for cp in range(int(low, 16), int(high or low, 16) + 1):
            if out[cp] != rest:
                raise ValueError(f"U+{cp:04X} has both {out[cp]} and {value}")
            out[cp] = value
    return out


def _mapping(text: str) -> str:
    return "".join(chr(int(cp, 16)) for cp in text.split())


def read_values(data: Path) -> dict[str, Values]:
    """Every property and mapping of the block, from the data files."""
    core = _fields(data, "DerivedCoreProperties.txt")
    category = _fields(data, "DerivedGeneralCategory.txt")

    def binary(rows: list[list[str]], name: str) -> list[str]:
        return _spread(((r[0], "Y") for r in rows if r[1] == name), "N")

    # A character's case is one value: the three are disjoint, which
    # `_spread` refuses to be wrong about.
    case = _spread([(r[0], r[1]) for r in core if r[1] in ("Uppercase", "Lowercase")]
                   + [(r[0], "Lt") for r in category if r[1] == "Lt"], "None")

    upper, lower, title = ([chr(cp) for cp in range(CODE_POINTS)] for _ in range(3))
    for r in _fields(data, "UnicodeData.txt"):
        cp = int(r[0], 16)
        for mapped, simple in ((upper, r[12]), (lower, r[13]), (title, r[14] or r[12])):
            if simple:
                mapped[cp] = _mapping(simple)
    for r in _fields(data, "SpecialCasing.txt"):
        # A fifth field is a condition: a language, which no function reads,
        # or Final_Sigma, which `string_lower` decides by the text.
        if not r[4]:
            cp = int(r[0], 16)
            lower[cp], title[cp], upper[cp] = map(_mapping, r[1:4])

    cluster = _spread(((r[0], r[1]) for r in _fields(data, "GraphemeBreakProperty.txt")),
                      "Other")
    conjunct = _spread(((r[0], r[2]) for r in core if r[1] == "InCB"), "None")
    pictograph = binary(_fields(data, "emoji-data.txt"), "Extended_Pictographic")
    return {
        "White_Space": binary(_fields(data, "PropList.txt"), "White_Space"),
        "Nd": _spread(((r[0], "Y") for r in category if r[1] == "Nd"), "N"),
        "Alphabetic": binary(core, "Alphabetic"),
        "Case": case,
        "Case_Ignorable": binary(core, "Case_Ignorable"),
        "Uppercase_Mapping": upper,
        "Lowercase_Mapping": lower,
        "Titlecase_Mapping": title,
        "Grapheme": ["/".join(t) for t in zip(cluster, conjunct, pictograph, strict=True)],
    }


# ---------------------------------------------------------------------------
# The tables: rows of base-64 digits
# ---------------------------------------------------------------------------

_CASES = ("None", "Uppercase", "Lowercase", "Lt")

#: What each class of `string_graphemes`' table stands for: the value of
#: Grapheme_Cluster_Break, of Indic_Conjunct_Break and of
#: Extended_Pictographic.  Class 12 is every Hangul syllable: which of LV and
#: LVT one is follows from its code point (:func:`_syllable`).
_CLUSTERS = {
    0: "Other/None/N", 1: "CR/None/N", 2: "LF/None/N", 3: "Control/None/N",
    4: "Extend/Extend/N", 5: "ZWJ/Extend/N", 6: "Regional_Indicator/None/N",
    7: "Prepend/None/N", 8: "SpacingMark/None/N", 9: "L/None/N", 10: "V/None/N",
    11: "T/None/N", 12: "LV/None/N", 14: "Other/None/Y", 15: "Other/Consonant/N",
    16: "Extend/Linker/N", 17: "Other/Linker/N", 18: "Extend/None/N",
}
_LVT = "LVT/None/N"


def _syllable(cp: int) -> str:
    """A Hangul syllable's value: each lead and vowel is followed by the 27
    syllables that add a trailing consonant to it."""
    return _CLUSTERS[12] if (cp - 0xAC00) % 28 == 0 else _LVT


def number(n: int, places: int = 4) -> str:
    if not 0 <= n < 64 ** places:
        raise ValueError(f"{n} is not a number of {places} base-64 digits")
    return "".join(chr(48 + n // 64 ** p % 64) for p in reversed(range(places)))


def _read_number(table: str, at: int, places: int = 4) -> int:
    n = 0
    for digit in table[at:at + places]:
        n = n * 64 + ord(digit) - 48
    return n


def _class_rows(classes: Mapping[str, int], values: Values) -> str:
    """Each row where a class begins, and the class."""
    out, before = "", 0
    for cp in scalars(ASCII):
        found = classes[values[cp]]
        if found != before:
            before = found
            out += number(cp) + number(found, 1)
    return out


def _read_class_rows(names: Mapping[int, str], table: str) -> list[str]:
    out = [names[0]] * CODE_POINTS
    starts = [(_read_number(table, at), _read_number(table, at + 4, 1))
              for at in range(0, len(table), 5)]
    for (start, found), (end, _) in zip(starts, [*starts[1:], (CODE_POINTS, 0)], strict=True):
        out[start:end] = [names[found]] * (end - start)
    return out


def _set_rows(values: Values) -> str:
    """The code points at which the set begins and ends in turn."""
    out, before = "", "N"
    for cp in scalars(ASCII):
        if values[cp] != before:
            before = values[cp]
            out += number(cp)
    return out


def _read_set_rows(table: str) -> list[str]:
    out = ["N"] * CODE_POINTS
    ends = [_read_number(table, at) for at in range(0, len(table), 4)] + [CODE_POINTS]
    for low, high in zip(ends[::2], ends[1::2], strict=False):
        out[low:high] = ["Y"] * (high - low)
    return out


def _mapping_rows(values: Values, rest: Values) -> tuple[str, str]:
    """The rows `vera_mapped` reads, and the text of the mappings of more than
    one character, for the characters whose mapping is not *rest*'s."""
    rows: list[list[int]] = []
    texts: dict[str, int] = {}
    text = ""
    run: list[int] | None = None
    for cp in scalars(ASCII):
        to = values[cp]
        if to == rest[cp]:
            continue
        if len(to) > 1:
            if to not in texts:
                texts[to] = len(text.encode("utf-8"))
                text += to
            at = texts[to]
            rows.append([cp, at, 0, at + len(to.encode("utf-8"))])
            run = None
            continue
        step = cp - run[1] if run else 0
        if run and ord(to) - cp == run[3] - run[0] and (
                step == run[2] or (run[1] == run[0] and step <= 2)):
            run[1:3] = cp, step
        else:
            run = [cp, cp, 1, ord(to)]
            rows.append(run)
    return ("".join(number(a) + number(b) + number(c, 1) + number(d)
                    for a, b, c, d in rows), text)


def _read_mapping_rows(table: str, text: str, rest: Values) -> list[str]:
    out = list(rest)
    held = text.encode("utf-8")
    for at in range(0, len(table), 13):
        first, last = _read_number(table, at), _read_number(table, at + 4)
        step, target = _read_number(table, at + 8, 1), _read_number(table, at + 9)
        if step == 0:
            out[first] = held[last:target].decode("utf-8")
        else:
            for cp in range(first, last + 1, step):
                out[cp] = chr(target + cp - first)
    return out


# ---------------------------------------------------------------------------
# The block
# ---------------------------------------------------------------------------

_SELF: Values = [chr(cp) for cp in range(CODE_POINTS)]


def _fn(comment: str, name: str, param: str, result: str, body: str) -> str:
    lines = "".join(f"-- {line}\n" for line in comment.splitlines())
    return (f"{lines}private fn {name}(@{param} -> @{result})\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}\n")


def encode(values: Mapping[str, Values]) -> str:
    """The block, between its markers, that holds *values*."""
    from vera.formatter import _encode_string_escapes

    def table(comment: str, name: str, text: str) -> str:
        return _fn(comment, name, "Unit", "String", f'"{_encode_string_escapes(text)}"')

    ends = [cp for cp in range(CODE_POINTS)
            if (values["White_Space"][cp] == "Y") != (cp > 0 and values["White_Space"][cp - 1] == "Y")]
    tests = " || ".join(
        f"@Nat.0 == {low}" if high == low + 1 else f"@Nat.0 >= {low} && @Nat.0 <= {high - 1}"
        for low, high in zip(ends[::2], ends[1::2], strict=True))
    clusters = {value: n for n, value in _CLUSTERS.items()} | {_LVT: 12}
    upper, lower, title = (values[f"{n}case_Mapping"] for n in ("Upper", "Lower", "Title"))
    upper_rows, upper_text = _mapping_rows(upper, _SELF)
    lower_rows, lower_text = _mapping_rows(lower, _SELF)
    title_rows, title_text = _mapping_rows(title, upper)
    more = "The mappings above of more than one character."
    return "\n".join([
        f"-- Unicode {VERSION}, written by scripts/unicode_tables.py.\n",
        _fn("Whether the character @Nat.0 has the property White_Space.",
            "vera_is_space", "Nat", "Bool", tests),
        table("The general category Nd: the rows vera_in_set reads.",
              "vera_nd", _set_rows(values["Nd"])),
        table("The property Alphabetic: the rows vera_in_set reads.",
              "vera_alphabetic", _set_rows(values["Alphabetic"])),
        table("The property Uppercase, 1, the property Lowercase, 2, and the general\n"
              "category Lt, 3: the rows vera_class_in reads.",
              "vera_case_classes",
              _class_rows({name: n for n, name in enumerate(_CASES)}, values["Case"])),
        table("The property Case_Ignorable: the rows vera_in_set reads.",
              "vera_case_ignorable", _set_rows(values["Case_Ignorable"])),
        table("The full Uppercase_Mapping: the rows vera_mapped reads.",
              "vera_upper_rows", upper_rows),
        table(more, "vera_upper_text", upper_text),
        table("The full Lowercase_Mapping: the rows vera_mapped reads.",
              "vera_lower_rows", lower_rows),
        table(more, "vera_lower_text", lower_text),
        table("The full Titlecase_Mapping of the characters whose title case is not\n"
              "their upper case: the rows vera_mapped reads.",
              "vera_title_rows", title_rows),
        table(more, "vera_title_text", title_text),
        table("The classes of sg_class, from the properties Grapheme_Cluster_Break,\n"
              "Indic_Conjunct_Break and Extended_Pictographic: the rows vera_class_in\n"
              "reads.",
              "vera_grapheme_classes", _class_rows(clusters, values["Grapheme"])),
    ])


def decode(block: str) -> dict[str, Values]:
    """The values the block *block* holds, over every code point.  For an
    ASCII character only ``White_Space``'s is one; a table says nothing of
    it."""
    from vera import ast
    from vera.errors import VeraError
    from vera.parser import parse
    from vera.transform import transform

    held: dict[str, str] = {}
    space = ["N"] * CODE_POINTS
    try:
        program = transform(parse(block, file=LIBRARY))
    except VeraError as exc:
        raise ValueError(str(exc)) from exc
    for tld in program.declarations:
        fn = tld.decl
        if not isinstance(fn, ast.FnDecl):
            raise ValueError(f"the block declares {fn!r}, which is no function")
        body = fn.body.expr if isinstance(fn.body, ast.Block) else fn.body
        if isinstance(body, ast.StringLit):
            held[fn.name] = body.value
    written = re.search(r"fn vera_is_space\(.*?\n\{\n  (.*?)\n\}", block, re.S)
    if written is None:
        raise ValueError("the block has no vera_is_space")
    for test in written.group(1).split(" || "):
        ends = [int(n) for n in re.findall(r"\d+", test.replace("@Nat.0", ""))]
        for cp in range(ends[0], ends[-1] + 1):
            space[cp] = "Y"
    upper = _read_mapping_rows(held["vera_upper_rows"], held["vera_upper_text"], _SELF)
    clusters = _read_class_rows(_CLUSTERS, held["vera_grapheme_classes"])
    return {
        "White_Space": space,
        "Nd": _read_set_rows(held["vera_nd"]),
        "Alphabetic": _read_set_rows(held["vera_alphabetic"]),
        "Case": _read_class_rows(dict(enumerate(_CASES)), held["vera_case_classes"]),
        "Case_Ignorable": _read_set_rows(held["vera_case_ignorable"]),
        "Uppercase_Mapping": upper,
        "Lowercase_Mapping": _read_mapping_rows(
            held["vera_lower_rows"], held["vera_lower_text"], _SELF),
        "Titlecase_Mapping": _read_mapping_rows(
            held["vera_title_rows"], held["vera_title_text"], upper),
        "Grapheme": [_syllable(cp) if value == _CLUSTERS[12] else value
                     for cp, value in enumerate(clusters)],
    }


def _split(text: str) -> tuple[str, str, str]:
    """The library file's text before its block, the block, and after it."""
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise ValueError(f"{LIBRARY}: the block's markers are not there once each")
    head, _, rest = text.partition(BEGIN)
    block, _, tail = rest.partition(END)
    return head + BEGIN, block, END + tail


def block_of(root: Path) -> str:
    """The block of the tree at *root*."""
    return _split((root / LIBRARY).read_text(encoding="utf-8"))[1]


def wrong_digests(values: Mapping[str, Values]) -> list[str]:
    """Each property whose values are not the ones :data:`DIGESTS` pins."""
    return [f"{name}: the digest of its values is {found}, not {DIGESTS.get(name)}"
            for name, found in ((n, digest(n, v)) for n, v in values.items())
            if found != DIGESTS.get(name)]


def errors(block: str) -> list[str]:
    """Why *block* is not the block this file writes for :data:`DIGESTS`."""
    try:
        values = decode(block)
    # Whatever an edited block makes the reader raise.
    except (ArithmeticError, AttributeError, LookupError, TypeError, ValueError) as exc:
        return [f"the block cannot be read: {type(exc).__name__}: {exc}"]
    found = wrong_digests(values)
    if not found and encode(values) != block:
        found.append("the block holds the right values but is not in the form"
                     " this script writes; run it with --write")
    return found


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true",
                      help="exit 1 when the block is not the one this writes")
    mode.add_argument("--write", nargs="?", const="", metavar="DATA",
                      help="write the block again, from its own values or from"
                           " the data files in DATA")
    parser.add_argument("--root", type=Path, default=ROOT, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    sys.path.insert(0, str(args.root))
    path = args.root / LIBRARY
    try:
        head, block, tail = _split(path.read_text(encoding="utf-8"))
        found: list[str]
        if args.check:
            found = errors(block)
        else:
            read: Callable[[], Mapping[str, Values]] = (
                (lambda: read_values(Path(args.write))) if args.write
                else (lambda: decode(block)))
            values = read()
            found = wrong_digests(values)
            if not found:
                path.write_text(head + encode(values) + tail, encoding="utf-8", newline="\n")
    except (OSError, ValueError) as exc:
        found = [str(exc)]
    for line in found:
        print(f"ERROR: {LIBRARY}: {line}", file=sys.stderr)
    if not found:
        print(f"{LIBRARY}: the tables are Unicode {VERSION}'s.")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
