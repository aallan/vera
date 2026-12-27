"""Spec §9.7.3's Markdown subset, written in Python from the spec's words.

The oracle for `tests/test_markdown_in_module_1731.py`.  It is written from
the text of `spec/09-standard-library.md` §9.7.3 alone: the character
classes, the block table in claim order, list continuation and blank lines,
the inline rules, the render rules and the accessors.  It is not a port of
`vera/library/markdown.vera` and reads none of it; a comparison of the two is
only worth something while that stays so.

Where §9.7.3 does not decide a case, this file says so at the place
(`UNDECIDED:`), and follows what every runtime did before the subset was
defined in the module (the Python and the browser parsers agreed on each).

A tree is a tuple, the constructor's tag first:

    ("text", s) ("code", s) ("emph", [..]) ("strong", [..])
    ("link", [..], url) ("image", alt, src)
    ("para", [..]) ("heading", n, [..]) ("codeblock", lang, code)
    ("quote", [..]) ("list", ordered, [[..], ..]) ("break",)
    ("table", [[[..], ..], ..]) ("doc", [..])

`show` writes a tree in the one line the test's driver program prints for
the same tree, every string length-prefixed by its UTF-8 byte count.
"""

from __future__ import annotations

from typing import Any

Node = tuple[Any, ...]

# ---------------------------------------------------------------------------
# Character classes ("The grammar names its own")
# ---------------------------------------------------------------------------

#: *whitespace*: space, tab, carriage return, line tabulation, form feed;
#: never a line feed, which the line split consumes.
WHITESPACE = frozenset(" \t\r\x0b\x0c")
#: *digit*: `0`–`9`.
DIGITS = frozenset("0123456789")


def is_ws(ch: str) -> bool:
    return ch in WHITESPACE


def trim(text: str) -> str:
    """Removes *whitespace* from both ends."""
    start, end = 0, len(text)
    while start < end and is_ws(text[start]):
        start += 1
    while end > start and is_ws(text[end - 1]):
        end -= 1
    return text[start:end]


def blank(line: str) -> bool:
    """Rule 1: the whole line is *whitespace*."""
    return all(is_ws(ch) for ch in line)


def _run(line: str, start: int, ch: str) -> int:
    """The end of the run of *ch* that starts at *start*."""
    end = start
    while end < len(line) and line[end] == ch:
        end += 1
    return end


def _ws_run(line: str, start: int) -> int:
    end = start
    while end < len(line) and is_ws(line[end]):
        end += 1
    return end


# ---------------------------------------------------------------------------
# The block patterns, each read as the spec's pattern reads a line
# ---------------------------------------------------------------------------

def heading(line: str) -> tuple[int, str] | None:
    """Rule 2: `^(#{1,6})ws+(any*?)(?:ws+#+ws*)?$`; the level is the run of
    `#` and the content group 2 trimmed.  The lazy group 2 ends where the
    optional closing sequence first matches the rest of the line."""
    hashes = _run(line, 0, "#")
    if not 1 <= hashes <= 6 or hashes >= len(line) or not is_ws(line[hashes]):
        return None
    # ws+ is greedy and group 2 can always take the rest, so ws+ keeps the
    # whole run.
    rest = line[_ws_run(line, hashes):]
    for k in range(len(rest) + 1):
        tail = rest[k:]
        if tail == "" or _closing(tail):
            return hashes, trim(rest[:k])
    raise AssertionError("unreachable: the empty tail always matches")


def _closing(tail: str) -> bool:
    """`ws+#+ws*` matches the whole of *tail*."""
    after_ws = _ws_run(tail, 0)
    if after_ws == 0:
        return False
    after_hashes = _run(tail, after_ws, "#")
    if after_hashes == after_ws:
        return False
    return _ws_run(tail, after_hashes) == len(tail)


def fence_open(line: str) -> tuple[str, int, str] | None:
    """Rule 3: ``^(`{3,}|~{3,})ws*(any*?)$``: the fence character, the
    opener's length and the info text (group 2, trimmed).  "An opener of
    backticks holds no other backtick"."""
    if not line or line[0] not in "`~":
        return None
    end = _run(line, 0, line[0])
    if end < 3 or (line[0] == "`" and "`" in line[end:]):
        return None
    return line[0], end, trim(line[end:])


def fence_close(line: str, ch: str, n: int) -> bool:
    """`^<same char>{n,}ws*$`."""
    end = _run(line, 0, ch)
    return end >= n and blank(line[end:])


def thematic_break(line: str) -> bool:
    """Rule 4: `^(?:---+|\\*\\*\\*+|___+)ws*$`."""
    if not line or line[0] not in "-*_":
        return False
    end = _run(line, 0, line[0])
    return end >= 3 and blank(line[end:])


def quote_line(line: str) -> str | None:
    """Rule 5: `^>ws?(any*)`: the text after the marker and at most one
    *whitespace*."""
    if not line.startswith(">"):
        return None
    if len(line) > 1 and is_ws(line[1]):
        return line[2:]
    return line[1:]


def table_row(line: str) -> bool:
    """Rule 6's row: `^\\|(any+)\\|?ws*$`, a `|` and one character more."""
    return line.startswith("|") and len(line) >= 2


def table_separator(line: str) -> bool:
    """Rule 6's second line: `^\\|[ws:]*-[-ws:\\|]*\\|?ws*$`."""
    if not line.startswith("|"):
        return False
    i = 1
    while i < len(line) and (is_ws(line[i]) or line[i] == ":"):
        i += 1
    if i >= len(line) or line[i] != "-":
        return False
    return all(is_ws(ch) or ch in "-:|" for ch in line[i:])


def unordered_item(line: str) -> str | None:
    """Rule 7: `^[-*+]ws+(any*)`."""
    if not line or line[0] not in "-*+" or len(line) < 2 or not is_ws(line[1]):
        return None
    return line[_ws_run(line, 1):]


def item_width(line: str) -> int:
    """"the width of the item's own marker and one space": two for a
    bullet, the digits, the `.` or `)` and one for a number."""
    digits = 0
    while line[digits] in DIGITS:
        digits += 1
    return digits + 2


def ordered_item(line: str) -> str | None:
    """Rule 8: `^(digit+)[.)]ws+(any*)`."""
    i = 0
    while i < len(line) and line[i] in DIGITS:
        i += 1
    if i == 0 or i >= len(line) or line[i] not in ".)":
        return None
    if i + 1 >= len(line) or not is_ws(line[i + 1]):
        return None
    return line[_ws_run(line, i + 1):]


def opens_block(line: str) -> bool:
    """Patterns 2, 3, 4, 5, 7 and 8: rule 9's stopping set, and what ends a
    quote's lazy continuation."""
    return (heading(line) is not None or fence_open(line) is not None
            or thematic_break(line) or quote_line(line) is not None
            or unordered_item(line) is not None or ordered_item(line) is not None)


# ---------------------------------------------------------------------------
# Block structure
# ---------------------------------------------------------------------------

def parse(text: str) -> Node:
    """`md_parse`: "Every string is a document"."""
    return ("doc", blocks(text.split("\n")))


def blocks(lines: list[str]) -> list[Node]:
    out: list[Node] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if blank(line):                                     # 1
            i += 1
            continue
        found = heading(line)                               # 2
        if found is not None:
            out.append(("heading", found[0], inlines(found[1])))
            i += 1
            continue
        fence = fence_open(line)                            # 3
        if fence is not None:
            ch, n, info = fence
            body: list[str] = []
            i += 1
            while i < len(lines) and not fence_close(lines[i], ch, n):
                body.append(lines[i])
                i += 1
            i += 1  # the closing line, or past the end of input
            out.append(("codeblock", info, "\n".join(body)))
            continue
        if thematic_break(line):                            # 4
            out.append(("break",))
            i += 1
            continue
        if quote_line(line) is not None:                    # 5
            inner: list[str] = []
            while i < len(lines):
                text = quote_line(lines[i])
                if text is not None:
                    inner.append(text)
                # "a following line with no marker continues the quote
                # unless it opens a block".  A blank line ends it: the
                # round-trip property needs that, since a document renders
                # a blank line between a quote and the paragraph after it.
                elif not blank(lines[i]) and not opens_block(lines[i]):
                    inner.append(lines[i])
                else:
                    break
                i += 1
            out.append(("quote", blocks(inner)))
            continue
        if table_row(line) and i + 1 < len(lines) and table_separator(lines[i + 1]):  # 6
            rows = [cells(line)]
            i += 2
            while i < len(lines) and table_row(lines[i]):
                rows.append(cells(lines[i]))
                i += 1
            out.append(("table", rows))
            continue
        for ordered, item in ((False, unordered_item), (True, ordered_item)):  # 7, 8
            if item(line) is not None:
                items, i = _list(lines, i, item)
                out.append(("list", ordered, items))
                break
        else:                                               # 9
            para: list[str] = []
            while i < len(lines) and not blank(lines[i]) and not opens_block(lines[i]):
                para.append(lines[i])
                i += 1
            # "A parser collapses a paragraph's soft line breaks to spaces".
            # UNDECIDED: whether a line's own leading and trailing
            # whitespace is kept; it is (every runtime kept it).
            out.append(("para", inlines(" ".join(para))))
    return out


def _list(lines: list[str], i: int, item: Any) -> tuple[list[list[Node]], int]:
    items: list[list[Node]] = []
    while i < len(lines):
        first = item(lines[i])
        if first is None:
            break
        body = [first]
        width = item_width(lines[i])
        i += 1
        while True:
            j = i
            while j < len(lines) and blank(lines[j]):
                j += 1
            # UNDECIDED: what "indented" counts; spaces (every runtime's).
            if j == len(lines) or not lines[j].startswith(" " * width):
                break
            # "An item whose first line has no text after its marker ends
            # at a blank line straight after it."
            if j > i and len(body) == 1 and blank(first):
                break
            # "A blank line inside an item loses the same number of leading
            # spaces, or as many as it has."
            for line in lines[i:j]:
                body.append(line[min(width, _run(line, 0, " ")):])
            body.append(lines[j][width:])
            i = j + 1
        items.append(blocks(body))
        # "A blank line does not close a list while the next non-blank line
        # is another item of the same kind."
        j = i
        while j < len(lines) and blank(lines[j]):
            j += 1
        if j > i and j < len(lines) and item(lines[j]) is not None:
            i = j
    return items, i


def cells(line: str) -> list[list[Node]]:
    """A table row's cells: cut "at every `|` with no `\\` before it, and
    `\\` before a `|` writes the `|` in the cell".  UNDECIDED: the edges;
    the row is trimmed and one leading and one trailing `|` removed, each
    cell trimmed (every runtime's)."""
    content = trim(line)
    if content.startswith("|"):
        content = content[1:]
    if content.endswith("|") and not content.endswith("\\|"):
        content = content[:-1]
    out = [""]
    for i, ch in enumerate(content):
        if ch != "|":
            out[-1] += ch
        elif i > 0 and content[i - 1] == "\\":
            out[-1] = out[-1][:-1] + "|"
        else:
            out.append("")
    return [inlines(trim(cell)) for cell in out]


# ---------------------------------------------------------------------------
# Inline structure
# ---------------------------------------------------------------------------

def _find(text: str, needle: str, start: int) -> int:
    return text.find(needle, start)


def _matching_bracket(text: str, start: int) -> int:
    """"A link or image label ends at its MATCHING bracket"."""
    depth = 0
    for i in range(start, len(text)):
        if text[i] == "[":
            depth += 1
        elif text[i] == "]":
            depth -= 1
            if depth == 0:
                return i
    return -1


def inlines(text: str) -> list[Node]:
    out: list[Node] = []
    buf: list[str] = []

    def node(n: Node) -> None:
        # "Text runs are maximal": one MdText for every run of characters
        # that open no other node.
        if buf:
            out.append(("text", "".join(buf)))
            buf.clear()
        out.append(n)

    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "`":
            end = _run(text, i, "`")
            n = end - i
            # "closes at the next n consecutive backticks", the leading n
            # of a longer run included.
            close = _find(text, "`" * n, end)
            if close == -1:
                buf.append(text[i:end])     # "the opening run is literal text"
                i = end
                continue
            content = text[end:close]
            if len(content) >= 2 and content[0] == " " and content[-1] == " ":
                content = content[1:-1]
            node(("code", content))
            i = close + n
            continue
        if ch in "![" and (ch == "[" or text[i + 1:i + 2] == "["):
            label = i + 1 if ch == "!" else i
            close = _matching_bracket(text, label)
            # UNDECIDED: the destination's syntax; `(` straight after the
            # label, up to the next `)` (every runtime's).
            if close != -1 and text[close + 1:close + 2] == "(":
                paren = _find(text, ")", close + 2)
                if paren != -1:
                    target = text[close + 2:paren]
                    if ch == "!":
                        # UNDECIDED: an image's alt is its label's text,
                        # unparsed (MdImage holds a String).
                        node(("image", text[label + 1:close], target))
                    else:
                        node(("link", inlines(text[label + 1:close]), target))
                    i = paren + 1
                    continue
            buf.append(ch)
            i += 1
            continue
        if ch in "*_":
            end = _run(text, i, ch)
            n = end - i
            if n >= 2:
                close = _find(text, ch + ch, end)
                if close != -1:
                    node(("strong", inlines(text[end:close])))
                    i = close + 2
                    left = n - 2
                    # "a single leftover as an MdEmph reaching the next
                    # lone delimiter and a larger leftover as literal text"
                    if left == 1:
                        lone = _find(text, ch, i)
                        if lone != -1:
                            node(("emph", inlines(text[i:lone])))
                            i = lone + 1
                            continue
                    if left:
                        buf.append(ch * left)
                    continue
            # A lone delimiter, or a run with no closing pair "retried as an
            # MdEmph opened by its FIRST character and closing on the next
            # lone delimiter".
            close = _find(text, ch, i + 1)
            if close == -1:
                buf.append(ch)              # "Only a LONE unpaired delimiter"
                i += 1
                continue
            node(("emph", inlines(text[i + 1:close])))
            i = close + 1
            continue
        buf.append(ch)
        i += 1
    if buf:
        out.append(("text", "".join(buf)))
    return out


# ---------------------------------------------------------------------------
# Render
# ---------------------------------------------------------------------------

def render(block: Node) -> str:
    return "\n".join(_lines(block))


def _lines(block: Node) -> list[str]:
    tag = block[0]
    if tag == "doc":
        out: list[str] = []
        for child in block[1]:
            lines = _lines(child)
            if not lines:      # "contributes no lines and no separator"
                continue
            if out:
                out.append("")
            out.extend(lines)
        return out
    if tag == "para":           # "A paragraph is one line."
        return [render_inlines(block[1])]
    if tag == "heading":        # UNDECIDED: the form; `#`s, a space, the text.
        return ["#" * block[1] + " " + render_inlines(block[2])]
    if tag == "codeblock":      # "A code block is fenced longer than its content."
        ch = "~" if "`" in block[1] else "`"
        fence = ch * max(3, _longest(block[2], ch) + 1)
        return [fence + (" " if ch == "~" else "") + block[1], *block[2].split("\n"), fence]
    if tag == "quote":
        if not block[1]:        # "a MdBlockQuote with no children renders >"
            return [">"]
        out = []
        for child in block[1]:
            lines = _lines(child)
            if not lines:
                continue
            if out:             # "a bare > between adjacent children"
                out.append(">")
            out.extend("> " + line if line else ">" for line in lines)
        return out
    if tag == "list":
        out = []
        for n, item in enumerate(block[2], start=1):
            # UNDECIDED: the markers; `-`, and `n.` numbered from 1.
            marker = f"{n}." if block[1] else "-"
            lines = _lines(("doc", item))  # "a blank line between theirs"
            if not lines:       # "its marker followed by a space"
                out.append(marker + " ")
                continue
            out.append(marker + " " + lines[0])
            # "and nothing before a blank one"
            out.extend(" " * (len(marker) + 1) + line if line else "" for line in lines[1:])
        return out
    if tag == "break":          # UNDECIDED: the form; `---`.
        return ["---"]
    if tag == "table":
        rows = block[1]
        if not rows:
            return []
        # UNDECIDED: the form; `| a | b |`, then `| --- |` per header cell.
        def cell(c: list[Node]) -> str:     # "A cell's `|` is escaped."
            return render_inlines(c).replace("|", "\\|")

        out = ["| " + " | ".join(map(cell, rows[0])) + " |",
               "| " + " | ".join("---" for _ in rows[0]) + " |"]
        out.extend("| " + " | ".join(map(cell, row)) + " |" for row in rows[1:])
        return out
    raise AssertionError(tag)


def _longest(text: str, ch: str) -> int:
    """The longest run of *ch* in *text*."""
    longest = run = 0
    for c in text:
        run = run + 1 if c == ch else 0
        longest = max(longest, run)
    return longest


def code_span(code: str) -> str:
    """"A code span is fenced longer than its content"."""
    fence = "`" * (_longest(code, "`") + 1)
    pad = " " if (code.startswith("`") or code.endswith("`")
                  or (len(code) >= 2 and code[0] == " " and code[-1] == " ")) else ""
    return fence + pad + code + pad + fence


def render_inlines(nodes: list[Node]) -> str:
    out = []
    for n in nodes:
        tag = n[0]
        if tag == "text":
            out.append(n[1])
        elif tag == "code":
            out.append(code_span(n[1]))
        elif tag == "emph":
            out.append("*" + render_inlines(n[1]) + "*")
        elif tag == "strong":
            out.append("**" + render_inlines(n[1]) + "**")
        elif tag == "link":
            out.append("[" + render_inlines(n[1]) + "](" + n[2] + ")")
        else:
            out.append("![" + n[1] + "](" + n[2] + ")")
    return "".join(out)


# ---------------------------------------------------------------------------
# The accessors.  UNDECIDED: which blocks "contains" reaches; the document,
# quotes and list items, not table cells or inline content (every runtime's).
# ---------------------------------------------------------------------------

def _walk(block: Node) -> list[Node]:
    out = [block]
    if block[0] in ("doc", "quote"):
        for child in block[1]:
            out.extend(_walk(child))
    elif block[0] == "list":
        for item in block[2]:
            for child in item:
                out.extend(_walk(child))
    return out


def has_heading(block: Node, level: int) -> bool:
    return any(b[0] == "heading" and b[1] == level for b in _walk(block))


def has_code_block(block: Node, lang: str) -> bool:
    return any(b[0] == "codeblock" and b[1] == lang for b in _walk(block))


def extract_code_blocks(block: Node, lang: str) -> list[str]:
    return [b[2] for b in _walk(block) if b[0] == "codeblock" and b[1] == lang]


# ---------------------------------------------------------------------------
# The driver's one-line form of a tree
# ---------------------------------------------------------------------------

def _s(text: str) -> str:
    return f"{len(text.encode('utf-8'))}:{text}"


def show_inlines(nodes: list[Node]) -> str:
    out = []
    for n in nodes:
        tag = n[0]
        if tag == "text":
            out.append("T" + _s(n[1]))
        elif tag == "code":
            out.append("C" + _s(n[1]))
        elif tag == "emph":
            out.append("E(" + show_inlines(n[1]) + ")")
        elif tag == "strong":
            out.append("S(" + show_inlines(n[1]) + ")")
        elif tag == "link":
            out.append("L(" + show_inlines(n[1]) + ")" + _s(n[2]))
        else:
            out.append("I" + _s(n[1]) + _s(n[2]))
    return "".join(out)


def show(block: Node) -> str:
    tag = block[0]
    if tag == "doc":
        return "D(" + "".join(map(show, block[1])) + ")"
    if tag == "para":
        return "P(" + show_inlines(block[1]) + ")"
    if tag == "heading":
        return f"H{block[1]}(" + show_inlines(block[2]) + ")"
    if tag == "codeblock":
        return "K" + _s(block[1]) + _s(block[2])
    if tag == "quote":
        return "Q(" + "".join(map(show, block[1])) + ")"
    if tag == "list":
        items = "".join("(" + "".join(map(show, item)) + ")" for item in block[2])
        return ("O(" if block[1] else "U(") + items + ")"
    if tag == "break":
        return "B"
    rows = "".join("(" + "".join("(" + show_inlines(c) + ")" for c in row) + ")"
                   for row in block[1])
    return "X(" + rows + ")"
