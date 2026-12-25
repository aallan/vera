"""Spec §9.7.4 written in Python from the spec's words: `html_parse` and
its `Err` sentences, the trees `html_to_string` writes and what it writes,
`html_text`, and `html_query` with its selector grammar and sentences.

Each is a function of its own here and nothing else.  The oracle shares no
code with the library (`vera/library/html.vera`) or with any runtime.  It
reads the token grammar as regular expressions over the characters of the
document, where the library reads bytes; it walks a tree recursively where
the library walks heap frames; and `query` tries every chain of ancestors
where the library keeps one count per step.  It is the expected value of
`tests/test_html_in_module_1731.py`.

The named references are `html.entities.html5`, the HTML standard's table,
which the spec names; nothing else here is Python's reading of HTML.

A tree is a tuple: `("el", name, attrs, children)` with `attrs` a list of
`(name, value)` pairs in the map's order, `("text", s)`, `("comment", s)` or
`("doc", doctype, nodes)` with `doctype` a string or `None`.
"""

from __future__ import annotations

import re
from html.entities import html5
from itertools import combinations
from typing import Union

#: ("el", str, list[tuple[str, str]], list[Node]) | ("text", str)
#: | ("comment", str) | ("doc", str | None, list[Node])
Node = tuple

#: "a *void* name, `area`, `base`, `br`, `col`, `embed`, `hr`, `img`,
#: `input`, `link`, `meta`, `param`, `source`, `track` or `wbr`"
VOID = frozenset("area base br col embed hr img input link meta param source track wbr".split())

#: The table of "How an element's content is read".
RAW = frozenset("script style xmp iframe noembed noframes".split())
ESCAPABLE = frozenset({"textarea", "title"})

#: "Inside an `svg` or `math` element"
FOREIGN = frozenset({"svg", "math"})
#: "`base`, `basefont`, `bgsound`, `link` and `meta`", which "leave a
#: `template` as it is".
PASSING = frozenset({"base", "basefont", "bgsound", "link", "meta"})


def fold(name: str) -> str:
    """The name with its ASCII letters lower-cased."""
    return re.sub("[A-Z]", lambda m: m.group().lower(), name)


def is_raw(name: str) -> bool:
    return fold(name) in RAW


def is_text_element(name: str) -> bool:
    """"An element whose content is raw text or escapable raw text"."""
    return fold(name) in RAW | ESCAPABLE


def kids(node: Node) -> list[Node]:
    return {"el": lambda: node[3], "doc": lambda: node[2]}.get(node[0], list)()


#: "*Whitespace* is the six characters U+0009, U+000A, U+000B, U+000C,
#: U+000D and U+0020."
WHITESPACE = frozenset(b"\t\n\x0b\x0c\r ")


# ---------------------------------------------------------------- names

def _ascii_letter(b: int) -> bool:
    return 65 <= b <= 90 or 97 <= b <= 122


def is_name(name: str) -> bool:
    """`NAME`: "an ASCII letter followed by ASCII letters, digits and `-`"."""
    raw = name.encode("utf-8")
    return (len(raw) > 0 and _ascii_letter(raw[0])
            and all(_ascii_letter(b) or 48 <= b <= 57 or b == 45 for b in raw[1:]))


def is_attr_name(name: str) -> bool:
    """`ATTR_NAME`: "one or more characters other than whitespace, `"`,
    `'`, `<`, `>`, `/` and `=`"."""
    raw = name.encode("utf-8")
    return len(raw) > 0 and all(b not in WHITESPACE and b not in b"\"'<>/=" for b in raw)


# ------------------------------------ the rules for a string written as held

def end_tag_of(name: str, s: str, start: int = 0) -> int:
    """Where the first *end tag of the name* begins in `s` from `start`, or
    -1: "`</`, the name in any mix of ASCII case, and then U+0009, U+000A,
    U+000C, U+000D, U+0020, `/` or `>`"."""
    found = re.compile("</" + re.escape(name) + "[\t\n\x0c\r />]", re.I | re.A).search(s, start)
    return found.start() if found else -1


def hidden_end(s: str) -> int:
    """Where a `<script` stands that "comes after a `<!--` with no `-->`
    ending it", or -1: the first such `<script`."""
    # Remove nothing: find each `<!--`, and the `-->` that ends it "from its
    # own two dashes on".
    at = s.find("<!--")
    while at >= 0:
        ended = s.find("-->", at + 2)
        if ended < 0:
            found = re.compile("<script[\t\n\x0c\r />]", re.I | re.A).search(s, at)
            return found.start() if found else -1
        at = s.find("<!--", ended + 3)
    return -1


#: "A `<` begins markup when an ASCII letter, `/`, `!` or `?` follows it."
BEGINS_MARKUP = re.compile("<[A-Za-z/!?]")

#: "An `&` *may begin a reference* when an ASCII letter, a digit or `#`
#: follows it."
MAY_REFER = re.compile("&[A-Za-z0-9#]")

#: The names of the elements around a node, folded, outermost first.
Path = tuple[str, ...]


def ignores(name: str, inside: Path) -> bool:
    """"A `frameset` element, and a `col` *directly in* a `template`"."""
    around = [n for n in inside if n not in PASSING]
    return name == "frameset" or name == "col" and around[-1:] == ["template"]


def read_as_markup(name: str, inside: Path) -> bool:
    """Whether a browser "can read the content of" the text element "as
    markup": in an `svg` or a `math`, and in a `select` but for `script` and
    `textarea`."""
    return bool(FOREIGN & set(inside)) or "select" in inside and name not in ("script", "textarea")


def held_fault(s: str, element: str | None, inside: Path) -> tuple[int, int] | None:
    """What is wrong with the string `s`, a comment or a tag (`element`
    None) or the source of a text element's text, inside elements of the
    folded names `inside`: the number of the first row that applies, in the
    table's order, and the offset in `s`."""
    if element == "script" and (at := hidden_end(s)) >= 0:
        return 1, at
    if "noscript" in inside and (at := end_tag_of("noscript", s)) >= 0:
        return 2, at
    if element is not None and read_as_markup(element, inside):
        if found := BEGINS_MARKUP.search(s):
            return 3, found.start()
        # "read alike in both" by `textarea` and `title`.
        if element in RAW and (found := MAY_REFER.search(s)):
            return 4, found.start()
    return None


def comment_writable(s: str) -> bool:
    """"does not start with `>` or `->`, and holds no `-->` and no `--!>`"."""
    return not (s.startswith((">", "->")) or "-->" in s or "--!>" in s)


def writable(node: Node, inside: Path = (), top: bool = True) -> bool:
    """Whether `html_to_string` writes the tree: the bullets of its
    `requires`.  `inside` is the folded names of the elements around it, outermost
    first."""
    if node[0] == "text":
        return True
    if node[0] == "comment":
        return comment_writable(node[1]) and held_fault(node[1], None, inside) is None
    if node[0] == "doc":
        return (top and (node[1] is None or ">" not in node[1])
                and all(writable(c, inside, False) for c in node[2]))
    _, name, attrs, children = node
    if not is_name(name) or fold(name) == "plaintext" or not all(is_attr_name(k) for k, _ in attrs):
        return False
    if ignores(fold(name), inside):
        return False
    if is_text_element(name) and any(c[0] != "text" for c in children):
        return False
    if is_raw(name):
        s = "".join(c[1] for c in children)
        if end_tag_of(name, s) >= 0 or held_fault(s, fold(name), inside) is not None:
            return False
    return all(writable(c, (*inside, fold(name)), False) for c in children)


# ------------------------------------------------------------- html_parse

class Refused(Exception):
    """`html_parse` gives this sentence as its `Err`."""


_WS = "[\t\n\x0b\x0c\r ]"
_NOT_WS = "\t\n\x0b\x0c\r "
_NAME = "[A-Za-z][A-Za-z0-9-]*"
_ATTR_NAME = re.compile(f"[^{_NOT_WS}\"'<>/=]+")
_UNQUOTED = re.compile(f"[^{_NOT_WS}\"'=<>`]+")
#: "`SP` is one whitespace character other than U+000B".
_SPACE = re.compile("[\t\n\x0c\r ]*")
_REFERENCE = re.compile("&#([0-9]+);|&#[xX]([0-9A-Fa-f]+);|&([A-Za-z0-9]+;)")

#: "the character the HTML standard's table of numeric character references
#: gives it", the 27 values from 0x80 to 0x9F the table names.
_C1 = {0x80: 0x20AC, 0x82: 0x201A, 0x83: 0x0192, 0x84: 0x201E, 0x85: 0x2026, 0x86: 0x2020,
       0x87: 0x2021, 0x88: 0x02C6, 0x89: 0x2030, 0x8A: 0x0160, 0x8B: 0x2039, 0x8C: 0x0152,
       0x8E: 0x017D, 0x91: 0x2018, 0x92: 0x2019, 0x93: 0x201C, 0x94: 0x201D, 0x95: 0x2022,
       0x96: 0x2013, 0x97: 0x2014, 0x98: 0x02DC, 0x99: 0x2122, 0x9A: 0x0161, 0x9B: 0x203A,
       0x9C: 0x0153, 0x9E: 0x017E, 0x9F: 0x0178}


def _numeric(digits: str, base: int) -> str:
    # The value itself, however many digits: past eight significant ones it
    # is past U+10FFFF, and Python will not read more than 4,300.
    significant = digits.lstrip("0")
    n = int(significant or "0", base) if len(significant) <= 8 else 0x110000
    if n == 0 or n > 0x10FFFF or 0xD800 <= n <= 0xDFFF:
        return "�"
    return chr(_C1.get(n, n))


class _Reader:
    """The document read token by token; every position here is an index of
    a character, made a byte offset only in a sentence."""

    def __init__(self, document: str) -> None:
        self.s = document
        self.i = 0
        self.doctype: str | None = None
        self.doc: list[Node] = []
        #: The open elements, outermost first: name, attributes, children,
        #: where its start tag begins.
        self.stack: list[tuple[str, list[tuple[str, str]], list[Node], int]] = []
        #: Where each tag, comment and doctype read begins and ends.
        self.spans: list[tuple[int, int]] = []

    def refuse(self, subject: str, at: int, rest: str) -> Refused:
        return Refused(f"html_parse: {subject} at byte {len(self.s[:at].encode('utf-8'))}{rest}")

    def children(self) -> list[Node]:
        return self.stack[-1][2] if self.stack else self.doc

    def inside(self) -> Path:
        return tuple(name for name, _, _, _ in self.stack)

    # -- references and text

    def characters(self, stop: "re.Pattern[str]") -> str:
        """The characters from here to where `stop` matches (or the end),
        with their references read."""
        out = []
        while self.i < len(self.s) and not stop.match(self.s, self.i):
            ref = _REFERENCE.match(self.s, self.i)
            if ref and ref[3] is None:
                out.append(_numeric(ref[1], 10) if ref[1] else _numeric(ref[2], 16))
                self.i = ref.end()
            elif ref and ref[3] in html5:
                out.append(html5[ref[3]])
                self.i = ref.end()
            elif self.s.startswith("&#", self.i):
                raise self.refuse('"&#"', self.i,
                                  ' does not begin a numeric reference ending in ";"')
            else:
                out.append(self.s[self.i])
                self.i += 1
        return "".join(out)

    def append_text(self, s: str) -> None:
        """"a text just before the doctype and one just after it are one
        `HtmlText`"."""
        nodes = self.children()
        if nodes and nodes[-1][0] == "text":
            nodes[-1] = ("text", nodes[-1][1] + s)
        else:
            nodes.append(("text", s))

    # -- tags

    def unexpected(self, tag: int) -> Refused:
        """The character here, which the tag grammar does not allow; at the
        end of the input, the tag that has no `>`."""
        if self.i >= len(self.s):
            return self.refuse("the tag", tag, " is not closed")
        return self.refuse(f'unexpected "{_char(ord(self.s[self.i]))}"', self.i, " in a tag")

    def space(self) -> bool:
        start = self.i
        self.i = _SPACE.match(self.s, self.i).end()  # type: ignore[union-attr]
        return self.i > start

    def start_tag(self) -> None:
        tag = self.i
        name = re.compile(_NAME).match(self.s, tag + 1)[0]  # type: ignore[index]
        self.i += 1 + len(name)
        name, attrs = fold(name), {}
        while True:
            spaced = self.space()
            if self.s.startswith(">", self.i):
                self.i += 1
                closed = False
                break
            if self.s.startswith("/>", self.i):
                self.i += 2
                closed = True
                break
            if self.s[self.i:] == "/":
                self.i += 1     # what a "/>" begins with: the ">" is missing
            attr = _ATTR_NAME.match(self.s, self.i) if spaced else None
            if not attr:
                raise self.unexpected(tag)
            key = fold(attr[0])
            if key in attrs:
                raise Refused(f"html_parse: the attribute {key} appears twice in the tag at byte "
                              f"{len(self.s[:tag].encode('utf-8'))}")
            self.i = attr.end()
            attrs[key] = self.value(tag)
        self.spans.append((tag, self.i))
        around = self.inside()
        if name == "plaintext":
            raise self.refuse("<plaintext>", tag, " can never be closed")
        if ignores(name, around):
            raise self.refuse(f"<{name}>", tag, " makes a browser ignore the elements after it")
        if closed and (is_text_element(name) or name in ("noscript", "select", "template")):
            raise self.refuse(f"<{name}>", tag, ' is not closed by its "/>"')
        self.judge(self.s[tag:self.i], None, around, tag)
        if closed or name in VOID:
            self.children().append(("el", name, list(attrs.items()), []))
            return
        self.stack.append((name, list(attrs.items()), [], tag))
        if name in RAW:
            end = end_tag_of(name, self.s, self.i)
            if end < 0:
                raise self.refuse(f"<{name}>", tag, " is not closed")
            held = self.s[self.i:end]
            self.judge(held, name, around, self.i)
            content, self.i = held, end
        elif name in ESCAPABLE:
            begins = self.i
            content = self.characters(re.compile(f"</{name}[\t\n\x0c\r />]", re.I | re.A))
            if self.i >= len(self.s):
                raise self.refuse(f"<{name}>", tag, " is not closed")
            self.judge(self.s[begins:self.i], name, around, begins)
        else:
            return
        if content:
            self.children().append(("text", content))

    def value(self, tag: int) -> str:
        after_name = self.i
        self.space()
        if not self.s.startswith("=", self.i):
            self.i = after_name
            return ""
        self.i += 1
        self.space()
        quote = self.s[self.i:self.i + 1]
        if quote in ('"', "'") and quote:
            self.i += 1
            out = self.characters(re.compile(quote))
            if self.i >= len(self.s):
                raise self.unexpected(tag)
            self.i += 1
            return out
        if not _UNQUOTED.match(self.s, self.i):
            raise self.unexpected(tag)
        return self.characters(re.compile(f"[{_NOT_WS}\"'=<>`]"))

    def end_tag(self) -> None:
        tag = self.i
        found = re.compile("</(" + _NAME + ")").match(self.s, tag)
        if not found:
            raise self.refuse('"</"', tag, " does not begin an end tag")
        name = fold(found[1])
        self.i = found.end()
        self.space()
        if not self.s.startswith(">", self.i):
            raise self.unexpected(tag)
        self.i += 1
        self.spans.append((tag, self.i))
        if name in VOID:
            raise self.refuse(f"</{name}>", tag, " closes a void element, which has no end tag")
        if not self.stack:
            raise self.refuse(f"</{name}>", tag, " has no open element to close")
        if self.stack[-1][0] != name:
            raise self.refuse(f"</{name}>", tag,
                              f" does not close <{self.stack[-1][0]}>, the open element")
        _, attrs, children, _ = self.stack.pop()
        self.children().append(("el", name, attrs, children))

    # -- comments, the doctype, and strings written as held

    def judge(self, held: str, element: str | None, around: Path, begins: int) -> None:
        """Refuse the string that begins at `begins` if a browser would not
        read it whole."""
        fault = held_fault(held, element, around)
        if fault is None:
            return
        row, at = fault[0], begins + fault[1]
        if row == 1:
            raise self.refuse('"<script"', at,
                              ' follows "<!--" in a script, which hides the script\'s end tag')
        if row == 2:
            raise self.refuse('"</noscript"', at, " ends the open <noscript> early")
        subject, does = ('"<"', "begins markup") if row == 3 else ('"&"', "may begin a reference")
        raise self.refuse(subject, at,
                          f" {does} in the text of <{element}> inside <svg>, <math> or <select>")

    def comment(self) -> None:
        start = self.i
        self.i += 4
        ends = [(self.s.find(t, self.i), t) for t in ("-->", "--!>")]
        ends += [(self.i, t) for t in (">", "->") if self.s.startswith(t, self.i)]
        ends = [e for e in ends if e[0] >= 0]
        if not ends:
            raise self.refuse("the comment", start, " is not closed")
        at, by = min(ends)
        if by != "-->":
            raise self.refuse(f'"{by}"', at, " ends a comment early")
        held = self.s[self.i:at]
        self.judge(held, None, self.inside(), self.i)
        self.spans.append((start, at + 3))
        self.children().append(("comment", held))
        self.i = at + 3

    def read_doctype(self) -> None:
        start = self.i
        before = all(n[0] == "comment" or n[0] == "text" and not n[1].strip(_NOT_WS)
                     for n in self.doc)
        if self.stack or self.doctype is not None or not before:
            raise self.refuse("the doctype", start, " is not at the start of the document")
        self.i = re.compile(_WS + "*").match(self.s, self.i + len("<!DOCTYPE")).end()  # type: ignore[union-attr]
        end = self.s.find(">", self.i)
        if end < 0:
            raise self.refuse("the doctype", start, " is not closed")
        self.doctype = self.s[self.i:end]
        self.i = end + 1
        self.spans.append((start, self.i))

    # -- the document

    def document(self) -> Node:
        is_doctype = re.compile("<!DOCTYPE" + _WS, re.I | re.A)
        while self.i < len(self.s):
            if not BEGINS_MARKUP.match(self.s, self.i):
                self.append_text(self.characters(BEGINS_MARKUP))
            elif self.s.startswith("</", self.i):
                self.end_tag()
            elif self.s.startswith("<!--", self.i):
                self.comment()
            elif is_doctype.match(self.s, self.i):
                self.read_doctype()
            elif self.s.startswith("<!", self.i):
                raise self.refuse('"<!"', self.i, " begins neither a comment nor a doctype")
            elif self.s.startswith("<?", self.i):
                raise self.refuse('"<?"', self.i,
                                  " begins a processing instruction, which HTML does not have")
            else:
                self.start_tag()
        if self.stack:
            name, _, _, at = self.stack[-1]
            raise self.refuse(f"<{name}>", at, " is not closed")
        return ("doc", self.doctype, self.doc)


def parse(document: str) -> Node | str:
    """The `HtmlDocument`, or the `Err` sentence."""
    try:
        return _Reader(document).document()
    except Refused as refused:
        return str(refused)


def markup_of(document: str) -> set[tuple[int, int]]:
    """Where each tag, comment and doctype of a document `parse` accepts
    begins and ends, as offsets of characters."""
    reader = _Reader(document)
    reader.document()
    return set(reader.spans)


def _char(b: int) -> str:
    """"`<c>` is the character itself when it is printable ASCII, and
    otherwise its code point in Vera's string escape form"."""
    return chr(b) if 32 <= b <= 126 else "\\u{%X}" % b


# --------------------------------------------------------- html_to_string

def _escape(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def written(node: Node, parent: str | None = None) -> str:
    """The bullets of `html_to_string`, one branch each."""
    kind = node[0]
    if kind == "text":
        # "`s` with `&`, `<` and `>` written as `&amp;`, `&lt;` and
        # `&gt;`, except that the text of an element whose content is raw
        # text is written unchanged."
        return node[1] if parent is not None and is_raw(parent) else _escape(node[1])
    if kind == "comment":
        # "`<!--`, then `s`, then `-->`"
        return "<!--" + node[1] + "-->"
    if kind == "doc":
        # "`<!DOCTYPE `, the doctype's text and `>` when it has one, then
        # its nodes written in order"
        head = "" if node[1] is None else "<!DOCTYPE " + node[1] + ">"
        return head + "".join(written(c) for c in node[2])
    _, name, attrs, children = node
    out = ["<", name]
    for k, v in attrs:
        out += [" ", k, '="', _escape(v).replace('"', "&quot;"), '"']
    out.append(">")
    # "An element with a void name and no children ends there."
    if name in VOID and not children:
        return "".join(out)
    out += [written(c, name) for c in children]
    out += ["</", name, ">"]
    return "".join(out)


# -------------------------------------------------------------- html_text

def text(node: Node) -> str:
    """"The concatenation, in document order, of every `HtmlText` in the
    tree, the node itself included.  Comments and the doctype contribute
    nothing"."""
    if node[0] == "text":
        return node[1]
    if node[0] == "comment":
        return ""
    return "".join(text(c) for c in kids(node))


# ------------------------------------------------------------- html_query

def _ident(b: int) -> bool:
    """`IDENT`'s characters: "ASCII letters, digits, `-` or `_`, or are
    not ASCII"; read by bytes, every byte of a character that is not ASCII
    is 128 or more."""
    return _ascii_letter(b) or 48 <= b <= 57 or b in (45, 95) or b >= 128


def _unexpected(raw: bytes, n: int) -> str:
    return f'html_query: unexpected "{_char(raw[n])}" at byte {n} in the selector'


def _no_name(raw: bytes, n: int) -> str:
    return f'html_query: "{_char(raw[n])}" at byte {n} is not followed by a name'


Selector = Union[list[tuple[str, str]], str]


def parse_selector(selector: str) -> Selector:
    """The compounds, each `(kind, name)` with kind one of `""`, `"."`,
    `"#"`, `"["`; or the `Err` sentence."""
    raw = selector.encode("utf-8")
    i, out = 0, []
    while True:
        start = i
        while i < len(raw) and raw[i] in WHITESPACE:
            i += 1
        if i == len(raw):
            return out if out else "html_query: the selector is empty"
        if out and i == start:
            # A compound must be followed by whitespace or the end.
            return _unexpected(raw, i)
        at = i
        kind = chr(raw[i]) if raw[i] in b".#[" else ""
        if kind:
            i += 1
        j = i
        while j < len(raw) and _ident(raw[j]):
            j += 1
        if j == i:
            return _no_name(raw, at) if kind else _unexpected(raw, at)
        if kind == "[":
            if j >= len(raw) or raw[j] != ord("]"):
                return _no_name(raw, at)
            out.append((kind, raw[i:j].decode("utf-8")))
            i = j + 1
        else:
            out.append((kind, raw[i:j].decode("utf-8")))
            i = j


def _classes(value: str) -> list[str]:
    """The `class` attribute "split at runs of whitespace" (the six)."""
    words, cur = [], bytearray()
    for b in value.encode("utf-8"):
        if b in WHITESPACE:
            if cur:
                words.append(cur.decode("utf-8"))
            cur = bytearray()
        else:
            cur.append(b)
    if cur:
        words.append(cur.decode("utf-8"))
    return words


def matches(compound: tuple[str, str], node: Node) -> bool:
    if node[0] != "el":
        return False
    kind, name = compound
    attrs = dict(node[2])
    if kind == "":
        return node[1] == name
    if kind == ".":
        return "class" in attrs and name in _classes(attrs["class"])
    if kind == "#":
        return attrs.get("id") == name
    return name in attrs


def _elements(node: Node, ancestors: tuple[Node, ...] = ()):
    """Every node with its proper ancestors within the tree, in document
    order (a node before its children, children in order)."""
    yield node, ancestors
    for c in kids(node):
        yield from _elements(c, ancestors + (node,))


def query(node: Node, selector: str) -> tuple[str, list[Node] | str]:
    """`("ok", matches)` or `("err", sentence)`: every element that the
    last compound matches and that has ancestors, each a proper ancestor of
    the next, matched by the others in order.  Every chain is tried."""
    parsed = parse_selector(selector)
    if isinstance(parsed, str):
        return ("err", parsed)
    *outer, last = parsed
    found = []
    for x, ancestors in _elements(node):
        if not matches(last, x):
            continue
        if any(all(matches(c, a) for c, a in zip(outer, chain))
               for chain in combinations(ancestors, len(outer))):
            found.append(x)
    return ("ok", found)
