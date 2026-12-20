"""The readers of spec §9.7.4, written in Python from the spec's words.

`html_to_string`, `html_text` and `html_query` (with its selector grammar
and its `Err` sentences), and the trees `html_to_string` writes, each as a
function of its own here and nothing else.  The oracle shares no code with
the library (`vera/library/html.vera`) or with any runtime: it walks the
tree recursively where the library walks heap frames, and `query` tries
every chain of ancestors where the library keeps one count per step.  It
is the expected value of `tests/test_html_in_module_1731.py`.

A tree is a tuple: `("el", name, attrs, children)` with `attrs` a list of
`(name, value)` pairs in the map's order, `("text", s)` or
`("comment", s)`.
"""

from __future__ import annotations

from itertools import combinations
from typing import Union

Node = tuple  # ("el", str, list[tuple[str, str]], list[Node]) | ("text", str) | ("comment", str)

#: "a *void* name, `area`, `base`, `br`, `col`, `embed`, `hr`, `img`,
#: `input`, `link`, `meta`, `param`, `source`, `track` or `wbr`"
VOID = frozenset("area base br col embed hr img input link meta param source track wbr".split())

#: "The content of `script` and `style` is raw text"
RAW = frozenset({"script", "style"})

#: "a *text-reading* name, `script`, `style`, `textarea`, `title`, `xmp`,
#: `iframe`, `noembed`, `noframes`, `noscript` or `plaintext` in any mix of
#: ASCII case"
TEXT_ONLY = RAW | frozenset(
    "textarea title xmp iframe noembed noframes noscript plaintext".split())


def text_only(name: str) -> bool:
    """Whether a tokenizer reads the element's content as text."""
    return name.lower() in TEXT_ONLY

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


#: "U+0009, U+000A, U+000C, U+000D, U+0020, `>` or `/`"
END_TAG_TERMINATORS = frozenset("\t\n\x0c\r >/")


def holds_end_tag(raw_text: str, name: str) -> bool:
    """"`</` followed by the element's name in any mix of ASCII case and
    then U+0009, U+000A, U+000C, U+000D, U+0020, `>` or `/`"."""
    data = raw_text.encode("utf-8")
    want = name.encode("ascii")
    # Fold ASCII upper case alone: bytes.lower() touches nothing else.
    folded = data.lower()
    start = 0
    while (at := folded.find(b"</" + want, start)) >= 0:
        after = at + 2 + len(want)
        if after < len(data) and chr(data[after]) in END_TAG_TERMINATORS:
            return True
        start = at + 1
    return False


def raw_text_writable(name: str, children: list[Node]) -> bool:
    """The `script` and `style` bullets of the `requires`."""
    if any(c[0] != "text" for c in children):
        return False
    raw_text = "".join(c[1] for c in children)
    if holds_end_tag(raw_text, name):
        return False
    return not (name == "script" and "<!--" in raw_text)


def comment_writable(s: str) -> bool:
    """"does not start with `>` or `->`, and holds no `-->` and no `--!>`"."""
    return not (s.startswith((">", "->")) or "-->" in s or "--!>" in s)


def holds_any_end_tag(s: str) -> bool:
    """"`</` followed by any text-reading name in any mix of ASCII case"."""
    return any(holds_end_tag(s, n) for n in TEXT_ONLY)


def writable(node: Node, inside: bool = False) -> bool:
    """Whether `html_to_string` writes the tree: its `requires`.  `inside`
    is whether a text-reading element is open around the node: then no
    string written unescaped, a comment's text or a script's or style's,
    holds the end tag of any text-reading name (the conservative form)."""
    if node[0] == "comment":
        return comment_writable(node[1]) and not (inside and holds_any_end_tag(node[1]))
    if node[0] != "el":
        return True
    _, name, attrs, children = node
    if name in RAW and inside and all(c[0] == "text" for c in children):
        if holds_any_end_tag("".join(c[1] for c in children)):
            return False
    return (is_name(name) and all(is_attr_name(k) for k, _ in attrs)
            and (name not in RAW or raw_text_writable(name, children))
            and all(writable(c, inside or text_only(name)) for c in children))


# --------------------------------------------------------- html_to_string

def _escape(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def written(node: Node, parent: str | None = None) -> str:
    """The bullets of `html_to_string`, one branch each."""
    kind = node[0]
    if kind == "text":
        # "`s` with `&`, `<` and `>` written as `&amp;`, `&lt;` and
        # `&gt;`, except that the text of a `script` or `style` element is
        # written unchanged."
        return node[1] if parent in RAW else _escape(node[1])
    if kind == "comment":
        # "`<!--`, then `s`, then `-->`"
        return "<!--" + node[1] + "-->"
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
    tree, the node itself included.  Comments ... contribute nothing"."""
    if node[0] == "text":
        return node[1]
    if node[0] == "comment":
        return ""
    return "".join(text(c) for c in node[3])


# ------------------------------------------------------------- html_query

def _char(b: int) -> str:
    """"`<c>` is the character itself when it is printable ASCII, and
    otherwise its code point in Vera's string escape form"."""
    return chr(b) if 32 <= b <= 126 else "\\u{%X}" % b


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
    if node[0] == "el":
        for c in node[3]:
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
