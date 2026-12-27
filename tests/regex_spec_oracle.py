"""Spec §9.6.20 in Python: what the `regex_*` functions must return.

Written from the section's words and nothing else, so that it can disagree
with `vera/library/regex.vera`.  Three parts, each a paragraph of the section
transcribed:

* :data:`ROWS`, the table of refusals in its order, and :func:`read`, which
  reads a pattern from left to right, notes at each place *every* row the
  place meets with the byte each names, and reports by the section's rule:
  the higher row, and of one row at two bytes the later byte;
* :func:`_ways`, what each construct matches, as a backtracking search that
  tries the ways of matching in the section's preference order and drops a
  copy past the required ones that matches the empty span.  The first way at
  the smallest start is the match chosen.  It is exponential, so it is given
  short inputs;
* the four functions, with `regex_find_all`'s stepping and the replacement's
  language.

A pattern and an input are Python strings, whose items are code points; an
offset is turned into bytes where a sentence prints it.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from typing import Any

#: The table of refusals, in the section's order.
ROWS: tuple[tuple[str, str], ...] = (
    ("extension", 'invalid regex: "(?" at byte {n} begins a group extension; the only group is "( )"'),
    ("ends", 'invalid regex: "\\" at byte {n} ends the pattern'),
    ("class open", 'invalid regex: "[" at byte {n} is not closed'),
    ("group open", 'invalid regex: "(" at byte {n} is not closed'),
    ("no group", 'invalid regex: ")" at byte {n} closes no group'),
    ("empty class", "invalid regex: empty class at byte {n}"),
    ("empty", "invalid regex: empty alternative at byte {n}"),
    ("nothing", 'invalid regex: "{q}" at byte {n} has nothing to repeat'),
    ("twice", 'invalid regex: "{q}" at byte {n} repeats a repetition; '
              "there are no lazy or possessive quantifiers"),
    ("assertion", 'invalid regex: "{q}" at byte {n} repeats an assertion'),
    ("no count", 'invalid regex: "{{" at byte {n} begins no repetition; write "\\{{" for the character'),
    ("leading zero", 'invalid regex: count "{q}" at byte {n} has a leading zero'),
    ("large", 'invalid regex: count "{q}" at byte {n} is larger than 1000'),
    ("reversed", 'invalid regex: "{q}" at byte {n} has its larger count first'),
    ("none", 'invalid regex: "{q}" at byte {n} matches nothing'),
    ("once", 'invalid regex: "{q}" at byte {n} repeats once: write the atom alone'),
    ("short", 'invalid regex: "{q}" at byte {n} is written "{short}"'),
    ("weight", "invalid regex: the repetitions around byte {n} repeat more than 1000 times together"),
    ("backreference", 'invalid regex: "\\{c}" at byte {n} is a backreference, '
                      "which a regular pattern cannot have"),
    ("no escape", 'invalid regex: "\\{c}" at byte {n} is not an escape this pattern language has'),
    ("needless", 'invalid regex: "\\{c}" at byte {n} escapes a character that needs no escape here: write "{c}"'),
    ("set end", 'invalid regex: "\\{c}" at byte {n} is a set and cannot end a range'),
    ("backwards", 'invalid regex: range "{x}-{y}" at byte {n} runs backwards'),
    ("class bare", 'invalid regex: "{c}" at byte {n} inside a class stands for itself '
                   'only when escaped: write "\\{c}"'),
    ("bare", 'invalid regex: "{c}" at byte {n} stands for itself only when escaped: write "\\{c}"'),
    ("replacement ends", 'invalid replacement: "\\" at byte {n} ends the replacement'),
    ("replacement escape", 'invalid replacement: "\\{c}" at byte {n} is not "\\\\" or a group number'),
    ("replacement group", 'invalid replacement: "\\{c}" at byte {n} names group {c}, '
                          "which the pattern does not have"),
)
_RANK = {name: i for i, (name, _) in enumerate(ROWS)}

META = "\\.^$|?*+()[]{}"
CLASS_META = "\\][^-"
DIGITS = [("0", "9")]
WORD = [("0", "9"), ("A", "Z"), ("a", "z"), ("_", "_")]
SPACE = [("\t", "\t"), ("\n", "\n"), ("\x0b", "\x0b"), ("\x0c", "\x0c"), ("\r", "\r"), (" ", " ")]
#: A shorthand is the ranges it holds, and whether it is their complement.
SHORTHAND = {"d": (DIGITS, False), "D": (DIGITS, True), "w": (WORD, False),
             "W": (WORD, True), "s": (SPACE, False), "S": (SPACE, True)}
_QUANTIFIER = re.compile(r"\*|\+|\?|\{[0-9]+(,[0-9]*)?\}")


class Refused(Exception):
    """The pattern or the replacement is outside its language; the argument
    is the whole `Err` string."""


#: One row met: its name, the offset it names, and what its sentence prints.
Met = tuple[str, int, dict[str, str]]


def _report(text: str, met: list[Met]) -> None:
    """The section's rule for one place in the reading."""
    if met:
        row, at, said = min(met, key=lambda m: (_RANK[m[0]], -m[1]))
        raise Refused(ROWS[_RANK[row]][1].format(n=len(text[:at].encode("utf-8")), **said))


def _counted(q: str, at: int) -> list[Met]:
    """The rows about how the counted form *q* is spelled."""
    counts = [c for c in q[1:-1].split(",")]
    met: list[Met] = []
    if any(len(c) > 1 and c.startswith("0") for c in counts):
        met.append(("leading zero", at, {"q": q}))
    if any(c and int(c) > 1000 for c in counts):
        met.append(("large", at, {"q": q}))
    if len(counts) == 2 and counts[1] and int(counts[1]) < int(counts[0]):
        met.append(("reversed", at, {"q": q}))
    if q in ("{0}", "{0,0}"):
        met.append(("none", at, {"q": q}))
    if q in ("{1}", "{1,1}"):
        met.append(("once", at, {"q": q}))
    short = {"{0,1}": "?", "{0,}": "*", "{1,}": "+"}.get(q)
    if short is None and len(counts) == 2 and counts[0] == counts[1]:
        short = "{" + counts[0] + "}"
    if short is not None:
        met.append(("short", at, {"q": q, "short": short}))
    return met


Node = tuple[Any, ...]


class _Reader:
    def __init__(self, p: str) -> None:
        self.p = p
        self.groups = 0

    def meet(self, *met: Met) -> None:
        _report(self.p, list(met))

    def escape(self, i: int, in_class: bool) -> Node:
        """The escape at *i*: a literal, a set or an assertion."""
        if i + 1 == len(self.p):
            self.meet(("ends", i, {}))
        c = self.p[i + 1]
        if c in SHORTHAND:
            return ("set", False, [c])
        if c in "bB" and not in_class:
            return ("word", c == "b")
        if c in (CLASS_META if in_class else META):
            return ("lit", c)
        said = {"c": c}
        if c in "123456789":
            self.meet(("backreference", i, said))
        self.meet(("no escape" if c.isascii() and c.isalnum() else "needless", i, said))
        raise AssertionError("unreachable")

    def klass(self, at: int, open_groups: list[int]) -> tuple[Node, int]:
        p = self.p
        unclosed: list[Met] = [("class open", at, {}), *(("group open", g, {}) for g in open_groups)]
        i = at + 1
        negated = p[i:i + 1] == "^"
        i += negated
        if p[i:i + 1] == "]":
            self.meet(("empty class", at, {}))
        items: list[Any] = []

        def item(j: int) -> tuple[str, str, int]:
            """(kind, character, where it ends); a bare `[`, `^` or `-` is
            of its own kind, which the caller refuses."""
            if p[j] == "\\":
                kind, *rest = self.escape(j, True)
                return ("set", rest[1][0], j + 2) if kind == "set" else ("char", rest[0], j + 2)
            return ("bare" if p[j] in "[^-" else "char", p[j], j + 1)

        while True:
            if i == len(p):
                self.meet(*unclosed)
            if p[i] == "]":
                return ("set", negated, items), i + 1
            kind, x, end = item(i)
            if kind == "bare":
                self.meet(("class bare", i, {"c": x}))
            if p[end:end + 1] != "-":
                items.append(x if kind == "set" else (x, x))
                i = end
                continue
            if end + 1 == len(p):
                self.meet(*unclosed)
            dash: Met = ("class bare", end, {"c": "-"})
            if p[end + 1] == "]":
                self.meet(dash)
            kind2, y, end2 = item(end + 1)
            met = [("set end", j, {"c": c}) for k, c, j in ((kind, x, i), (kind2, y, end + 1)) if k == "set"]
            if kind2 == "bare":
                met += [dash, ("class bare", end + 1, {"c": y})]
            if not met and y < x:
                met.append(("backwards", i, {"x": p[i:end], "y": p[end + 1:end2]}))
            self.meet(*met)
            items.append((x, y))
            i = end2

    def read(self) -> Node:
        p = self.p
        # A frame is the group's offset and number, its finished alternatives,
        # and the pieces of the one being read; a piece is (node, the weight of
        # every atom in it by offset, what a quantifier after it would repeat).
        frames: list[Any] = [(None, 0, [], [])]
        i = 0
        while i < len(p):
            c = p[i]
            alternatives, pieces = frames[-1][2], frames[-1][3]
            quantifier = _QUANTIFIER.match(p, i)
            if quantifier:
                q = quantifier.group()
                said = {"q": q}
                last = pieces[-1][2] if pieces else "nothing"
                met = [] if last == "atom" else [(last, i, said)]
                if q[0] == "{":
                    met += _counted(q, i)
                self.meet(*met)
                node, atoms, _ = pieces.pop()
                if q[0] == "{":
                    counts = q[1:-1].split(",")
                    low = int(counts[0])
                    high = low if len(counts) == 1 else int(counts[1]) if counts[1] else None
                    weight = high or low
                else:
                    low, high = {"*": (0, None), "+": (1, None), "?": (0, 1)}[q]
                    weight = 1
                atoms = {at: w * weight for at, w in atoms.items()}
                most = max(atoms.values())
                if most > 1000:
                    self.meet(("weight", min(at for at, w in atoms.items() if w == most), {}))
                pieces.append((("rep", node, low, high), atoms, "twice"))
                i = quantifier.end()
            elif c == "(":
                if p[i + 1:i + 2] == "?":
                    self.meet(("extension", i, {}))
                self.groups += 1
                frames.append((i, self.groups, [], []))
                i += 1
            elif c in ")|":
                met = [] if pieces else [("empty", i, {})]
                if c == ")" and len(frames) == 1:
                    met.append(("no group", i, {}))
                self.meet(*met)
                alternatives.append(list(pieces))
                pieces.clear()
                if c == ")":
                    at, number, done, _ = frames.pop()
                    node, atoms = _joined(done)
                    frames[-1][3].append((("group", number, node), {at: 1, **atoms}, "atom"))
                i += 1
            elif c == "[":
                node, end = self.klass(i, [f[0] for f in frames[1:]])
                pieces.append((node, {i: 1}, "atom"))
                i = end
            elif c == "\\":
                node = self.escape(i, False)
                pieces.append((node, {i: 1}, "assertion" if node[0] == "word" else "atom"))
                i += 2
            elif c in "{]}":
                self.meet(("no count", i, {}) if c == "{" else ("bare", i, {"c": c}))
            else:
                node = {".": ("any",), "^": ("start",), "$": ("end",)}.get(c, ("lit", c))
                pieces.append((node, {i: 1}, "assertion" if c in "^$" else "atom"))
                i += 1
        met = [("group open", f[0], {}) for f in frames[1:]]
        if not frames[-1][3]:
            met.append(("empty", len(p), {}))
        self.meet(*met)
        return _joined([*frames[0][2], frames[0][3]])[0]


def _joined(alternatives: list[Any]) -> tuple[Node, dict[int, int]]:
    atoms: dict[int, int] = {}
    branches = []
    for pieces in alternatives:
        for _, inside, _ in pieces:
            atoms.update(inside)
        branches.append(("cat", [node for node, _, _ in pieces]))
    node = branches[-1]
    for left in reversed(branches[:-1]):
        node = ("alt", left, node)
    return node, atoms


def read(pattern: str) -> tuple[Node, int]:
    """The pattern read, and how many groups it has; raises :class:`Refused`."""
    reader = _Reader(pattern)
    return reader.read(), reader.groups


def _holds(item: Any, c: str) -> bool:
    if isinstance(item, tuple):
        return bool(item[0] <= c <= item[1])
    ranges, complement = SHORTHAND[item]
    return any(lo <= c <= hi for lo, hi in ranges) != complement


def _word_at(s: str, i: int) -> bool:
    return 0 <= i < len(s) and _holds("w", s[i])


Caps = dict[int, tuple[int, int]]
Next = Callable[[int, Caps], Any]


def _ways(node: Node, s: str, i: int, caps: Caps, then: Next) -> Any:
    """The first way, in the preference order, that *node* matches from *i*
    and *then* accepts."""
    kind = node[0]
    if kind == "lit":
        return then(i + 1, caps) if s[i:i + 1] == node[1] else None
    if kind == "any":
        return then(i + 1, caps) if i < len(s) and s[i] != "\n" else None
    if kind == "set":
        return (then(i + 1, caps)
                if i < len(s) and any(_holds(x, s[i]) for x in node[2]) != node[1] else None)
    if kind == "start":
        return then(i, caps) if i == 0 else None
    if kind == "end":
        return then(i, caps) if i == len(s) else None
    if kind == "word":
        return then(i, caps) if (_word_at(s, i - 1) != _word_at(s, i)) == node[1] else None
    if kind == "alt":
        first = _ways(node[1], s, i, caps, then)
        return first if first is not None else _ways(node[2], s, i, caps, then)
    if kind == "group":
        return _ways(node[2], s, i, caps, lambda j, c: then(j, {**c, node[1]: (i, j)}))
    if kind == "cat":
        def after(k: int) -> Next:
            return then if k == len(node[1]) else lambda j, c: _ways(node[1][k], s, j, c, after(k + 1))
        return after(0)(i, caps)
    _, x, low, high = node

    def copies(made: int) -> Next:
        def go(at: int, c: Caps) -> Any:
            if made == high:
                return then(at, c)

            def copied(j: int, c2: Caps) -> Any:
                # A copy past the required ones that matches the empty span is
                # not a way of matching.
                return None if made >= low and j == at else copies(made + 1)(j, c2)

            more = _ways(x, s, at, c, copied)
            return more if more is not None or made < low else then(at, c)
        return go
    return copies(0)(i, caps)


def search(tree: Node, s: str, at: int) -> tuple[int, int, Caps] | None:
    """The span chosen among those that start at *at* or after it."""
    for start in range(at, len(s) + 1):
        found = _ways(tree, s, start, {}, lambda end, caps: (end, caps))
        if found is not None:
            return start, found[0], found[1]
    return None


def o_match(s: str, pattern: str) -> bool:
    return search(read(pattern)[0], s, 0) is not None


def o_find(s: str, pattern: str) -> str | None:
    found = search(read(pattern)[0], s, 0)
    return None if found is None else s[found[0]:found[1]]


def o_find_all(s: str, pattern: str) -> list[str]:
    tree, _ = read(pattern)
    texts: list[str] = []
    at, previous_end = 0, -1
    while (found := search(tree, s, at)) is not None:
        start, end, _ = found
        if start != end or start != previous_end:
            texts.append(s[start:end])
        if start == end == len(s):
            break
        at, previous_end = end + (start == end), end
    return texts


def _expansion(replacement: str, groups: int) -> list[str | int]:
    """The replacement as text and group numbers."""
    out: list[str | int] = []
    i = 0
    while i < len(replacement):
        c = replacement[i]
        i += 1
        if c != "\\":
            out.append(c)
            continue
        named = replacement[i:i + 1]
        if not named:
            _report(replacement, [("replacement ends", i - 1, {})])
        if named not in tuple("0123456789\\"):
            _report(replacement, [("replacement escape", i - 1, {"c": named})])
        if named != "\\" and int(named) > groups:
            _report(replacement, [("replacement group", i - 1, {"c": named})])
        out.append(named if named == "\\" else int(named))
        i += 1
    return out


def o_replace(s: str, pattern: str, replacement: str) -> str:
    tree, groups = read(pattern)
    parts = _expansion(replacement, groups)
    found = search(tree, s, 0)
    if found is None:
        return s
    start, end, caps = found
    spans = {**caps, 0: (start, end)}
    return (s[:start] + "".join(x if isinstance(x, str) else s[slice(*spans.get(x, (0, 0)))] for x in parts)
            + s[end:])
