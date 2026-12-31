#!/usr/bin/env python
r"""Inline fence markers for the documentation example gate (#538, #1481).

A documentation code block carries its gate instructions as HTML comments on
the lines before its opening fence (or its ``<pre>`` tag)::

    <!-- vera:skip-parse category="FRAGMENT" reason="bare type expression" -->
    ```vera
    List<Result<User, Error>>
    ```

A fence's language is its tag, the first word of its info string, and nothing
else: :data:`LANGUAGES` is the closed list of tags a gated document uses, and
a fence with no tag, or with one outside the list, fails the gate.  An HTML
document states the same tag as ``<pre class="language-vera">``.

``scripts/check_doc_examples.py`` reads four kinds of marker.  Every marker
is a list of ``name="value"`` attributes; a value may use ``\n``, ``\t``,
``\"`` and ``\\``, and any other name, a repeated name, or text outside the
attributes is a problem rather than something to ignore.

- **Skip markers** — ``vera:skip-parse``, ``vera:skip-check``,
  ``vera:skip-verify`` — say the block is expected to FAIL that stage, and
  why.  ``category`` is one of :data:`CATEGORIES`, a closed vocabulary;
  ``reason`` is free text; both must say something.  ``code`` names the
  error codes the failure is expected to carry, one per diagnostic
  (space-separated, a code repeated once for each diagnostic that carries
  it, ``none`` for a diagnostic that carries no code), and the stage must
  then fail with exactly those diagnostics, so a marker excuses the failure
  it describes rather than any failure at its stage.  It is required at the check and
  verify stages, which report every error they find, and on a ``WRONG``
  marker, whose code is what the example teaches.  A block carries at most
  one skip marker per stage, and the gate stops at the first marked stage.
- **Run markers** — ``vera:run`` — name an invocation and the output it must
  print::

      <!-- vera:run fn="sum_with_state" args="5" stdout="15" -->

  ``fn`` is the function ``vera run --fn`` calls, ``args`` (optional) its
  arguments, split the way a POSIX shell splits a command line, and
  ``stdout`` exactly what the run prints.  A run whose output is not a value
  — ``vera run`` prints a returned array, record or ``Result`` as a heap
  address — gives a ``reason`` in place of ``stdout``: it still runs, and
  still fails on a trap, with nothing pinned.  A block may carry several,
  one invocation each, and none together with a skip marker: a block the
  gate stops early never reaches the run.
- **No-run markers** — ``vera:no-run`` — say why a block that exports a
  public function names no invocation, with a ``category`` from the gate's
  run-exclusion properties and a ``reason``.  A block carries at most one
  no-run marker per category, so exports that need different properties
  each have one.  A block the run stage reaches carries run markers,
  no-run markers or both, never neither.
- **Template markers** — ``vera:in`` — name the template a fragment is
  compiled inside.  A fragment (an expression, a ``let`` sequence, a contract
  clause, a ``match`` arm, a handler clause, a signature without a body) is
  not a program, so its author writes the rest of the program beside it, in a
  comment of its own::

      <!-- vera:template name="two-ints" sample="0"
      private fn example(@Int, @Int -> @Int)
        requires(true)
        ensures(true)
        effects(pure)
      {
      $fence
      }
      -->

      <!-- vera:in template="two-ints" -->
      ```vera
      @Int.0 |> min(@Int.1)
      ```

  A template is whole-program text with one hole, outside every comment and
  string: :data:`HOLE` on a line of its own, which takes the fence's text, or
  :data:`LINE_HOLE` at the end of a line, for a fence that lists entries with
  nothing between them.  There each line of the fence that holds code takes
  what the template writes before the hole, so ``, $line`` makes the lines
  the items of a call.  ``sample`` is code that fits the hole: a template
  that does not pass parse, check and verify around its own sample is refused,
  so a marker on a fragment excuses the fragment and never the program around
  it.  A template is written once in its
  document, under a name, wherever suits, and every fence that names it gets
  the fence's text put in place of the hole's line.  The result goes through
  the stages a whole block goes through, and the markers above apply to it as
  they do to a block.  ``$`` begins no Vera token, so the hole cannot be
  mistaken for a program.  A diagnostic is reported at the fence's own line in
  the document.  The gate infers nothing: a fragment with no ``vera:in`` is
  read as the whole program it is not, and fails.

``markdown-it-py``, a CommonMark parser with GitHub's tables turned on, says
which lines of a Markdown document are code, and Python's ``html.parser`` which
elements of its HTML and of an HTML page are.  No rule here reads a line to
find out.  :func:`_read` alone says what a document's code blocks are and where:
the gate has them from :func:`read_path`, and every other script and test from
that or from :func:`read_document`, which adds the lines outside them.  What is
code is read or refused:

- a fence is read, wherever the parser finds one, and refused when it never
  closes, or when it holds the opening of another as long as itself;
- an indented code block states no language, and is refused;
- a ``<pre>`` is read when its source, from the ``<`` of its opening tag to the
  ``>`` of its end tag, is in the one form :func:`_judge_source` states, and
  refused otherwise; the other elements of :data:`CODE_TAGS`, any other element
  with a ``language-`` class, and one styled as code are refused;
- inline code is no block: a backtick span, or a ``<code>`` in the form the same
  function states for it;
- a Markdown comment that is no marker goes through the same reader, and is
  refused where that finds code: no page shows it, and an agent reads the file;
- a tag in HTML that the parser gave no element for, whatever hides it, is
  read by itself, and refused where it is code (:func:`_unread_code`).

GitHub reads some Markdown otherwise than CommonMark does.  A document whose
code could depend on the difference is refused (:func:`_readings_differ` and
:func:`_refused_text`), so the gate may see more code than the page shows and
never less.

A marker is an HTML comment that stands by itself, and belongs to the block
that is the next thing in the same container: the same quote or list item, or
the top level.  Blank lines between them change nothing; anything else leaves
the marker dangling.

The markers travel with their fence through document edits, so there are no
line numbers to maintain.  This replaced the line-number-keyed ``ALLOWLIST``
dicts in the check scripts and ``scripts/fix_allowlists.py`` (whose bulk-shift
renumbering heuristic was itself buggy — #606).

Stale detection: the gate still RUNS a skip-marked stage.  A marked block that
*passes* the stage carries a stale marker and fails the gate — the marker must
be removed.  This mirrors ``check_e602_clean.py``'s stale-entry treatment, so
the skip surface shrinks as parser/checker features land.  Malformed,
dangling, and duplicate markers are hard failures too, and so is any
``<!-- vera:...`` comment that is not a marker this module knows, so a
misspelt directive cannot quietly do nothing.

Rendering safety: HTML comments are invisible in rendered markdown, and the
language tag stays plain ``vera`` so GitHub syntax highlighting is unaffected
(the rationale for preferring this form over an info-string variant is in
issue #538).  ``build_site.py`` uses :func:`strip_annotations` so markers
never leak into the generated site assets (docs/SKILL.md, docs/llms-full.txt).

A second, unrelated annotation pair lives here too — ``vera:diagnostic`` /
``vera:diagnostic``'s closing tag ``/vera:diagnostic`` (#1291) — replaying a
```text fence carrying RENDERED COMPILER OUTPUT against a live re-run,
the same "replay, don't trust" shape as the ```vera fence markers above,
for content the example gate never touches (it runs Vera source; this diffs
diagnostic TEXT).  See :func:`scan_diagnostic_examples` and
:func:`replay_diagnostic_examples`.
"""

from __future__ import annotations

import html
import re
import shlex
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from functools import lru_cache
from html.parser import HTMLParser
from itertools import zip_longest
from pathlib import Path
from typing import Any, NamedTuple

from markdown_it import MarkdownIt
from markdown_it.common.utils import unescapeAll
from markdown_it.rules_core import StateCore
from markdown_it.token import Token

# `replay_diagnostic_examples` below, and `scripts/check_doc_examples.py`,
# which imports this module, both import from `vera` — pin that to the
# checkout THIS FILE lives in before either runs, ahead of whichever venv's
# editable-install finder would otherwise answer first (pinned to whatever
# checkout `pip install -e` last ran in, possibly a different worktree
# entirely — plan-file S13).  See TESTING.md's "Running against ANOTHER
# checkout" section for the sibling pytest-rootdir trap this is NOT — a
# different mechanism with a different remedy.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

# The stages a skip marker can name, in pipeline order.  The gate's fourth
# stage, `run`, is driven by `vera:run` markers instead: a block runs only
# the invocations its document names.
STAGES = ("parse", "check", "verify")

# The stages at which a skip marker must name its expected codes: they report
# every error they find, so a marker without codes would excuse a second,
# unrelated failure in the same block.
CODED_STAGES = frozenset({"check", "verify"})

# The stages `replay_diagnostic_examples` replays.  A `vera:diagnostic` pair
# at any other stage is not checked against live output, so the example gate
# does not let one excuse a failure.
REPLAYED_STAGES: tuple[str, ...] = ("check",)

# The closed category vocabulary for skip markers.  Each entry says what kind
# of block the marker describes; the gate prints the definitions beside its
# per-category counts, so a reader of a gate run sees what was skipped and
# why without opening this file.
CATEGORIES: dict[str, str] = {
    "FRAGMENT": (
        "not a complete program: an expression, a statement, a clause or a "
        "signature.  A template reads it instead of this marker"
    ),
    "INCOMPLETE": (
        "complete declarations that use a function, type or module the "
        "block does not define"
    ),
    "FUTURE": (
        "syntax or a feature the spec describes and the reference compiler "
        "does not implement yet"
    ),
    "ILLUSTRATIVE": (
        "a construct shown in a form the toolchain does not accept as "
        "written: a contract left deliberately loose, or a declaration "
        "shown the way the compiler injects it"
    ),
    "WRONG": (
        "a deliberate mistake the prose labels as one; the marked stage is "
        "where the toolchain rejects it"
    ),
}

# The language tags a gated document may put on a fence.  Closed, so a
# misspelt `vera` is reported instead of read as another language.
LANGUAGES = frozenset({
    "bash", "bibtex", "ebnf", "javascript", "json", "jsonc", "text", "vera",
    "wat",
})

# Where a template takes the fence's text: whole, or a line at a time after
# what stands before the hole.
HOLE = "$fence"
LINE_HOLE = "$line"

# A marker line, of any kind; its attributes are parsed by `_parse_attrs`.
# The kind must end where a word or a hyphenated suffix would continue it,
# so `vera:runs` and `vera:skip-run` are not markers of a known kind.
MARKER_RE = re.compile(
    r"^\s*<!--\s*vera:(?P<kind>skip-(?:parse|check|verify)|run|no-run|in)"
    r"(?![\w-])(?P<body>.*?)-->\s*$"
)
_ATTR_RE = re.compile(r'\s*([A-Za-z_]+)="((?:[^"\\]|\\.)*)"')
_ESCAPES = {"n": "\n", "t": "\t", '"': '"', "\\": "\\"}
_ESCAPE_RE = re.compile(r"\\(.)")
# The line that opens a template's comment.
_TEMPLATE_OPEN_RE = re.compile(r"^\s*<!--\s*vera:template(?![\w-])(?P<body>.*)$")
_TEMPLATE_NAME_RE = re.compile(r"^[a-z][a-z0-9-]*$")
_FN_NAME_RE = re.compile(r"^[a-z_][A-Za-z0-9_]*$")
_CODE_RE = re.compile(r"^(?:[EW]\d{3}|none)$")

# The attributes each marker kind takes: (required, optional).
_MARKER_ATTRS: dict[str, tuple[frozenset[str], frozenset[str]]] = {
    "skip": (frozenset({"category", "reason"}), frozenset({"code"})),
    "run": (frozenset({"fn"}), frozenset({"args", "stdout", "reason"})),
    "no-run": (frozenset({"category", "reason"}), frozenset()),
    "in": (frozenset({"template"}), frozenset()),
    "template": (frozenset({"name", "sample"}), frozenset()),
}

# Anything that *looks* like a marker attempt: a comment opening on a
# `vera:` directive other than the `vera:diagnostic` pair (which
# `scan_diagnostic_examples` owns), or naming `vera:skip` / `vera:run`
# anywhere inside it.  A line matching this but not MARKER_RE is reported as
# malformed rather than silently ignored — a typo'd marker must not quietly
# un-skip (or fail to skip) a block, and a misspelt directive such as
# `vera:rn` must not quietly run nothing.
ANNOTATION_HINT_RE = re.compile(
    r"<!--(?:\s*vera:(?!diagnostic\b)|.*\bvera:(?:skip|run|no-run|template))",
    re.IGNORECASE,
)

# scripts/render_lists.py's block markers, which are repo tooling too.
_RENDER_LISTS_RE = re.compile(
    r"^<!--\s*render_lists:(?:begin|end)\s+[a-z][a-z0-9-]*\s*-->$")


class TextLine(NamedTuple):
    """A line of a document outside every code block."""

    line: int  # 1-based
    text: str


class FencedBlock(NamedTuple):
    """A code block: a Markdown fence or an HTML ``<pre>``."""

    line: int  # 1-based line it opens on
    lang: str  # the language it states, "" when it states none
    content: str  # what it holds, its container's marks and indentation removed
    content_line: int  # 1-based line of the content's first line
    last_line: int  # 1-based line it ends on
    closed: bool = True  # False for a fence with no closing run, an indented
    # block or a refused <pre>
    source: tuple[str, ...] = ()  # in Markdown, its lines as written, less any
    # that the block before it ends on


class Comment(NamedTuple):
    """An HTML comment that stands outside every paragraph."""

    line: int  # 1-based line it opens on
    source: str  # as written, "<!--" and "-->" included


class Break(NamedTuple):
    """Anything else: what stands between a marker and a later block."""

    line: int


Event = FencedBlock | Comment | Break


class Document(NamedTuple):
    """A document as the gate reads it."""

    events: tuple[Event, ...]
    refused: tuple[str, ...]  # what it holds that the gate does not read


# Each rule of the parser and the tokens it makes.  A token of any other type
# fails the document, so a rule the parser gains cannot make code that nothing
# here has an answer for.
_TEXT = frozenset({"inline"})
HANDLED: dict[str, frozenset[str]] = {
    "table": _TEXT | {
        f"{part}_{end}" for part in ("table", "thead", "tbody", "tr", "th", "td")
        for end in ("open", "close")
    },
    "code": frozenset({"code_block"}),
    "fence": frozenset({"fence"}),
    "blockquote": frozenset({"blockquote_open", "blockquote_close"}),
    "hr": frozenset({"hr"}),
    "list": frozenset({
        f"{part}_{end}" for part in ("bullet_list", "ordered_list", "list_item")
        for end in ("open", "close")
    }),
    "reference": frozenset({"definition"}),
    "html_block": frozenset({"html_block"}),
    "heading": _TEXT | {"heading_open", "heading_close"},
    "lheading": _TEXT | {"heading_open", "heading_close"},
    "paragraph": _TEXT | {"paragraph_open", "paragraph_close"},
    "text": frozenset({"text"}),
    "newline": frozenset({"softbreak", "hardbreak"}),
    "escape": frozenset({"text"}),
    "backticks": frozenset({"code_inline"}),
    "emphasis": frozenset({"em_open", "em_close", "strong_open", "strong_close"}),
    "link": frozenset({"link_open", "link_close"}),
    "image": frozenset({"image"}),
    "autolink": frozenset({"link_open", "link_close"}),
    "html_inline": frozenset({"html_inline"}),
    "entity": frozenset({"text"}),
}
_HANDLED_TYPES = frozenset().union(*HANDLED.values())


def _markdown_parser(**options: Any) -> MarkdownIt:
    """The parser: CommonMark with GitHub's tables.  Its nesting limit is
    lifted, because it drops what is deeper without a word."""
    return MarkdownIt(
        "commonmark",
        {"maxNesting": sys.maxsize, "inline_definitions": True, **options},
    ).enable("table")


_PARSER = _markdown_parser()
_ALERTS_PARSER = _markdown_parser(alerts=True)
_NO_HTML_PARSER = _markdown_parser().disable(["html_block", "html_inline"])


@lru_cache(maxsize=256)
def _parsed(text: str, parser: MarkdownIt = _PARSER) -> tuple[tuple[str, ...], tuple[Token, ...]]:
    """The lines and the tokens *parser* finds in *text*, less the byte-order
    mark GitHub drops.  The lines are the parser's own: what its first rule
    leaves of the line endings, so a token's ``map`` counts them."""
    state = StateCore(text.removeprefix("\ufeff"), parser, {})
    parser.core.process(state)
    lines = state.src.split("\n")
    return tuple(lines[:-1] if lines[-1] == "" else lines), tuple(state.tokens)


def _fence(token: Token) -> FencedBlock:
    """The block a ``fence`` token is.  Its content holds one line for each
    source line between its runs, so a fence with no closing run is the one
    whose map leaves no line for it."""
    first, end = token.map or (0, 0)
    content = token.content.removesuffix("\n")
    held = token.content.count("\n") + (token.content[-1:] not in ("", "\n"))
    words = unescapeAll(token.info).split()
    return FencedBlock(
        first + 1, words[0] if words else "", content, first + 2, end,
        end - first == held + 2,
    )


def read_document(text: str) -> Iterator[TextLine | FencedBlock]:
    """Split a Markdown document into its code blocks and the lines outside
    them, every line in order.

    The blocks are the ones the gate has, those it refuses included, so every
    script that selects, skips or strips by code block agrees with it.  A line
    that a block begins or ends on is the block's.
    """
    lines, _tokens = _parsed(text)
    at = 0
    for block in _read(text).events:
        if isinstance(block, FencedBlock):
            yield from (TextLine(n + 1, lines[n]) for n in range(at, block.line - 1))
            yield block
            at = block.last_line
    yield from (TextLine(n + 1, lines[n]) for n in range(at, len(lines)))


def fenced_lines(text: str, lang: str) -> list[tuple[int, str]]:
    """The ``(1-based line, text)`` of every line inside *text*'s code blocks
    of the language *lang*, the fences and tags themselves excluded."""
    return [
        (part.content_line + offset, line)
        for part in read_document(text)
        if isinstance(part, FencedBlock) and part.lang.lower() == lang
        for offset, line in enumerate(part.content.split("\n") if part.content else ())
    ]


# The elements of the HTML standard whose content a page shows as code or as
# it is written, the obsolete ones included.  `pre` and `code` have a form each
# (`_judge_source`), and the others are refused.
CODE_TAGS = frozenset({
    "pre", "code", "samp", "kbd", "tt", "textarea", "xmp", "listing", "plaintext",
})
# The elements a browser takes no tag inside of.  GitHub escapes their own tags
# and reads what they hold as markup.
_RAW_TEXT_TAGS = (
    "script", "style", "title", "textarea", "xmp", "iframe", "noembed",
    "noframes", "noscript",
)
_CODE_STYLE_RE = re.compile(r"monospace|white-space", re.IGNORECASE)
_COMMENT_RE = re.compile(r"<!--(?:-?>|.*?--!?>)", re.DOTALL)
_TAG_OPEN_RE = re.compile(r"<[a-zA-Z]")
_OPEN_COMMENT_RE = re.compile(r"<!--\s*vera:template(?![\w-])")


# The one written form of each element that holds code, from the "<" of its
# opening tag to the ">" of its end tag, and what to say of one that is not in
# it.  Only `_judge_source` reads this.
#
#     pre  = '<pre class="language-' WORD '">' (TEXT | SPAN | '</span>')* '</pre>'
#     SPAN = '<span class="' WORD ('-' WORD)* '">'
#     code = '<code>' TEXT '</code>', on one line
#     WORD = lower-case letters
#     TEXT = no "<", no reference to a line end, and in a pre no run of three
#            backticks or tildes, which a reader of Markdown could take for a fence
_FORMS = {
    "pre": (re.compile(
        r'<pre class="language-(?P<lang>[a-z]+)">'
        r'(?:[^<`~]+|`{1,2}(?!`)|~{1,2}(?!~)'
        r'|<span class="[a-z]+(?:-[a-z]+)*">|</span>)*(?P<end></pre>)?'),
        '<pre class="language-NAME">, then text, then </pre>, each tag exactly so; '
        'in the text &lt; for a <, a line end and no <br>, no reference to a line end, '
        '&#96; or &#126; for each mark of a run of three, and no tag but '
        '<span class="NAME"> and </span>'),
    "code": (re.compile(r"<code>(?P<lang>)[^<\n]*(?P<end></code>)?"),
        "<code>, then text on one line with &lt; for a < and no reference to a line "
        "end, then </code>, or write a block of code as a fence or a <pre>"),
}
# What could be a character reference: at least as much as html.unescape reads.
_REFERENCE_RE = re.compile(r"&[^\s<&;]+;?")


def _judge_source(tag: str, source: str) -> tuple[str, int, str]:
    """Whether a ``<pre>`` or an inline ``<code>`` is in its one written form.

    This function alone decides what such an element may hold.  *source* is all
    of it, both tags included, or up to the end of its HTML where the parser
    found no end tag.  Gives the language it states, the offset it is in the
    form up to, and why it is refused, "" where it is not.

    A reference to a line end is not in the form, so each line of the text the
    parser decodes is a line of the source.
    """
    form, write = _FORMS[tag]
    held = form.match(source)  # as much of it as is in the form
    at = held.end() if held else 0
    for reference in _REFERENCE_RE.finditer(source, 0, at):
        if re.search(r"[\r\n]", html.unescape(reference.group())):
            at = reference.start()
            break
    if held and at == len(source):
        return held["lang"], 0, "" if held["end"] else (
            f"unterminated <{tag}> block (no closing </{tag}> where its HTML ends)")
    return "", at, f"{source[at:at + 40]!r} in a <{tag}> the gate does not read — write {write}"


class _HtmlReader(HTMLParser):
    """The code elements and comments of some HTML, by tag.

    The parser finds where a ``<pre>`` or an inline ``<code>`` begins and ends,
    and the text in it.  :func:`_judge_source` decides whether it is refused.

    ``read`` holds the offset of each start tag the parser gave outside those
    elements, their own included, and ``judged`` the span of each of them and of
    each marker, which has a reader of its own.  A tag in the text that is in
    neither is text this reader did not read as markup, whatever the parser took
    it for (:func:`_unread_code`).
    """

    def __init__(self, markup: str, line: int, raw_text: Sequence[str]) -> None:
        super().__init__()
        # Set here, so what is raw text is not the interpreter's to decide.
        self.CDATA_CONTENT_ELEMENTS = tuple(raw_text)
        self.RCDATA_CONTENT_ELEMENTS = ()
        self.events: list[Event] = []
        self.refused: list[str] = []
        self._first = line
        self._markup = markup
        self._open: tuple[str, int] | None = None  # an element, and its offset
        self._ended = False  # whether the end tag being read is that element's
        self._text: list[str] = []
        self.read: set[int] = set()
        self.judged: list[tuple[int, int]] = []
        self._at = 0
        self.feed(markup + "\n")
        if self._open is not None:
            self._close(len(markup))
        elif self.rawdata.strip():
            self._refuse(
                "the vera:template comment is not closed with --> on a line of "
                "its own" if _OPEN_COMMENT_RE.match(self.rawdata) else
                f"markup that is not closed where its HTML ends "
                f"({self.rawdata.split(chr(10))[0][:40]!r})")

    def _line(self) -> int:
        return self._first + self.getpos()[0] - 1

    def _refuse(self, why: str, line: int | None = None) -> None:
        self.refused.append(f"line {self._line() if line is None else line}: {why}")

    def _close(self, end: int) -> None:
        """The open element ends at the offset *end*: have it judged."""
        assert self._open is not None
        tag, start = self._open
        self._open = None
        self.judged.append((start, end))
        line = self._first + self._markup.count("\n", 0, start)
        source = self._markup[start:end]
        lang, at, why = _judge_source(tag, source)
        if why:
            self._refuse(why, line + source.count("\n", 0, at))
        if tag != "pre":
            self.events.append(Break(line))
            return
        text = "".join(self._text)
        # Out of the form, a line of the text need not be a line of the source.
        blank = text[:len(text) - len(text.lstrip())] if lang else ""
        self.events.append(FencedBlock(
            line, lang, text.strip(), line + blank.count("\n"),
            line + source.removesuffix("\n").count("\n"), closed=not why))

    def parse_starttag(self, i: int) -> int:
        self._at = i
        return super().parse_starttag(i)

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if self._open is not None:
            return
        self.read.add(self._at)
        if tag in _FORMS:
            self._open = (tag, self._at)
            self._text = []
            return
        self.events.append(Break(self._line()))
        if tag in CODE_TAGS or any(
            name == "class" and re.search(r"(?i)(?<!\S)language-", value or "")
            or name == "style" and _CODE_STYLE_RE.search(value or "")
            for name, value in attrs
        ):
            self._refuse(
                f"a <{tag}> in a form of code the gate does not read — write a "
                f"fence, or a <pre>")

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)  # HTML takes no notice of the slash

    def parse_endtag(self, i: int) -> int:
        end = super().parse_endtag(i)
        if self._ended:
            self._ended = False
            self._close(end)
        return end

    def handle_endtag(self, tag: str) -> None:
        if self._open is None:
            self.events.append(Break(self._line()))
        else:
            self._ended = tag == self._open[0]

    def handle_data(self, data: str) -> None:
        if self._open is not None:
            self._text.append(data)
        elif data.strip():
            self.events.append(Break(self._line()))

    # Comments end where the HTML standard ends them, on every interpreter.

    def parse_comment(self, i: int, report: bool = True) -> int:
        m = _COMMENT_RE.match(self.rawdata, i)
        if m is None:
            return -1
        self.events.append(Comment(self._line(), m.group()))
        if _is_marker(m.group()):
            self.judged.append(m.span())
        return m.end()

    def parse_html_declaration(self, i: int) -> int:
        return self.parse_bogus_comment(i)

    def handle_comment(self, data: str) -> None:
        """What the standard calls a bogus comment: ``<!...>``, ``</ ...>``."""
        self.events.append(Break(self._line()))


def _read_html(markup: str, line: int, *, page: bool) -> Document:
    """The code of some HTML that starts at *line*: a whole *page*, as a
    browser reads it, or a Markdown document's, as GitHub does.  Where the
    two find different code, the HTML is refused."""
    browser = _HtmlReader(markup, line, _RAW_TEXT_TAGS)
    github = _HtmlReader(markup, line, ())
    reader, other = (browser, github) if page else (github, browser)
    refused = list(reader.refused)

    def code(r: _HtmlReader) -> list[Event]:
        return [e for e in r.events if isinstance(e, FencedBlock)]

    if (code(reader), reader.refused) != (code(other), other.refused):
        refused.append(
            f"line {line}: HTML whose code depends on whether what a <script>, "
            f"<style> or <title> holds is read as markup")
    if not page:
        for event in reader.events:
            if isinstance(event, Comment) and not _is_marker(event.source):
                refused += _refused_comment(event)
    if not refused:
        refused += _unread_code(markup, line, reader)
    return Document(tuple(reader.events), tuple(refused))


def _unread_code(markup: str, line: int, reader: _HtmlReader) -> Iterator[str]:
    """Why some HTML is refused for the tags that *reader* did not read.

    A tag can stand in an attribute's value, a comment, a declaration, a
    script, or anything else that a parser gives no element for.  No page shows
    it as code, and an agent reads the file.  So the text from such a tag to
    the next one that was read is read by itself, and may hold no code, and
    nothing that a reader refuses.  The tags that this leaves unread in turn
    are treated the same, until every tag in the text has been read.  A tag
    that cannot be read even by itself is refused, so each step reads one.
    What a block or an inline ``<code>`` holds is not looked at here:
    :func:`_judge_source` has decided it.
    """
    pending = [(markup, line, reader.read, reader.judged)]
    while pending:
        text, line, read, judged = pending.pop()
        upto = 0
        for tag in _TAG_OPEN_RE.finditer(text):
            at = tag.start()
            if at < upto or at in read or any(a <= at < b for a, b in judged):
                continue
            upto = min((n for n in read if n > at), default=len(text))
            first = line + text.count("\n", 0, at)
            held = _HtmlReader(text[at:upto], first, ())
            if 0 not in held.read or held.refused or any(
                isinstance(e, FencedBlock) for e in held.events
            ):
                yield (
                    f"line {first}: code in a comment, an attribute or another "
                    f"place where HTML has no tag — write it as an element of "
                    f"its own")
                return
            pending.append((text[at:upto], first, held.read, []))


def _is_marker(comment: str) -> bool:
    """Whether *comment* is one comment, whole, and one of this repository's
    markers, which has a reader of its own: ``vera:skip`` and the others, a
    template, or one of scripts/render_lists.py's."""
    one = _COMMENT_RE.match(comment)
    return one is not None and one.end() == len(comment) and any(
        pattern.match(comment.split("\n")[0])
        for pattern in (MARKER_RE, _TEMPLATE_OPEN_RE, _RENDER_LISTS_RE))


def _refused_comment(comment: Comment) -> Iterator[str]:
    """Why a Markdown document's comment is refused.  No page shows its text,
    and an agent reads the file, so the text goes through the reader its
    document does and may hold no code, and nothing that reader refuses."""
    text = re.sub(r"--!?>$", "", comment.source.removeprefix("<!--"))
    held = _read(text)
    first = next((e for e in held.events if isinstance(e, FencedBlock)), None)
    if first is not None or held.refused:
        yield (
            f"line {comment.line}: a comment that holds "
            + ("a code block" if first is not None else
               "what the gate refuses outside one, " + held.refused[0].split(": ", 1)[1])
            + " — move the code out of the comment")


# What GitHub adds to CommonMark that can move a block, and the parser has no
# rule for.  Both are looked for in text the parser found, never in code.
_FOOTNOTE_RE = re.compile(r"^\s*\[\^[^\]\s]+\]:", re.MULTILINE)


def _refused_text(token: Token) -> Iterator[str]:
    """Why a paragraph, heading or table cell is refused."""
    if _FOOTNOTE_RE.search(token.content):
        yield _FOOTNOTE
    children = token.children or []
    for child, after in zip_longest(children, children[1:]):
        if child.type not in _HANDLED_TYPES:
            yield _no_handler(child)
        if child.type == "html_inline" and re.match(r"<[!?].*<", child.content, re.DOTALL):
            yield (
                "markup inside a comment in a paragraph, where readers of "
                "Markdown end the comment differently — write the comment on "
                "a line of its own")
        if child.type == "text" and (
            "$$" in child.content
            or (child.content.endswith("$") and after is not None
                and after.type == "code_inline")
        ):
            yield (
                "a formula, which GitHub reads before the Markdown in it — "
                "write a fence, or put a dollar sign in backticks")


_FOOTNOTE = (
    "a footnote definition, whose indented lines GitHub reads as blocks and "
    "the parser does not — write the note in the text")


def _no_handler(token: Token) -> str:
    return f"the parser made a {token.type!r} token, which the gate has no handler for"


def _inline_html(token: Token) -> str:
    """The HTML of a paragraph that holds some: its tags as written, and the
    text between them as text."""
    parts = []
    for child in token.children or []:
        if child.type == "html_inline":
            parts.append(child.content)
        elif child.type in ("text", "code_inline"):
            parts.append(html.escape(child.content))
        elif child.type == "softbreak":
            parts.append("\n")
        elif child.type == "hardbreak":
            parts.append("<br>")
    return "".join(parts)


def _code_tokens(tokens: Iterable[Token]) -> list[tuple[Any, ...]]:
    return [
        (t.type, t.map, t.info, t.content) for t in tokens
        if t.type in ("fence", "code_block", "html_block")
    ]


def _readings_differ(text: str) -> Iterator[str]:
    """Why GitHub may find other code in *text* than the parser does."""
    lines, tokens = _parsed(text)
    lone = re.search(r"\r(?!\n)", text)
    if lone is not None:
        yield (
            f"line {text.count(chr(10), 0, lone.start()) + 1}: a carriage return with no line feed, which not "
            f"every reader of Markdown takes for the end of a line")
    for n, line in enumerate(lines, start=1):
        if any(c.isspace() and c not in " \t" for c in line):
            yield (
                f"line {n}: a white-space character other than a space or a tab, "
                f"which not every reader of Markdown takes for one")
            break
    code = _code_tokens(tokens)
    if code != _code_tokens(_parsed(text, _ALERTS_PARSER)[1]):
        yield (
            "line 1: a block directly under the first line of an alert — leave "
            "a line with a quote mark alone between them")
    if lines and lines[0].rstrip() == "---":
        ends = [n for n, line in enumerate(lines[1:], start=1) if line.rstrip() == "---"]
        ends += [n for n, line in enumerate(lines[1:], start=1) if line.rstrip() == "..."]
        if ends:
            rest = "\n" * (ends[0] + 1) + "\n".join(lines[ends[0] + 1:]) + "\n"
            if code != _code_tokens(_parsed(rest)[1]):
                yield (
                    "line 1: front matter that holds or opens a code block, "
                    "which GitHub takes out before it reads the Markdown")


@lru_cache(maxsize=256)
def _read_markdown(text: str) -> Document:
    """The one walk over the parser's tokens, for :func:`_read`."""
    try:
        lines, tokens = _parsed(text)
        refused = list(_readings_differ(text))
    except RecursionError:
        return Document((), ("line 1: blocks nested too deep to read",))
    events: list[Event] = []
    line = 1
    upto = 0  # how many lines the blocks so far go to
    for token in tokens:
        if token.map is not None:
            line = token.map[0] + 1
        found: list[Event] = [Break(line)]
        why: list[str] = []
        if token.type not in _HANDLED_TYPES:
            why.append(_no_handler(token))
        elif token.type == "fence":
            block = _fence(token)
            found = [block]
            if not block.closed:
                why.append(
                    f"unterminated code fence (no closing {token.markup} before "
                    f"end of file, or of the list item or quote it is in)")
            elif any(
                inner.type == "fence" and inner.markup.startswith(token.markup)
                for inner in _parsed(token.content)[1]
            ):
                why.append(
                    "a fence that holds the opening of another as long as "
                    "itself — close it above that, or write it longer")
        elif token.type == "code_block":
            found = [FencedBlock(
                line, "", token.content.removesuffix("\n"), line,
                token.map[1] if token.map else line, closed=False)]
            why.append(
                "an indented code block, which states no language — write a "
                "fence, or put prose at the margin")
        elif token.type == "html_block":
            held = _read_html(token.content, line, page=False)
            found = list(held.events)
            refused += held.refused
            if not held.refused and any(
                t.type == "fence" for t in _parsed(token.content, _NO_HTML_PARSER)[1]
            ):
                why.append(
                    "a fence inside an HTML block, which GitHub shows as text — "
                    "leave a blank line above the fence, or move it out of the "
                    "comment")
        elif token.type == "definition":
            if str(token.meta["label"]).startswith("^"):
                why.append(_FOOTNOTE)
        elif token.type == "inline":
            why += _refused_text(token)
            if any(c.type == "html_inline" for c in token.children or []):
                held = _read_html(_inline_html(token), line, page=False)
                why += [text.split(": ", 1)[1] for text in held.refused]
                for event in held.events:
                    if isinstance(event, FencedBlock):
                        why.append("a <pre> inside a paragraph — write a fence")
                    elif isinstance(event, Comment) and (
                        ANNOTATION_HINT_RE.search(event.source)
                        or _DIAGNOSTIC_HINT_RE.search(event.source)
                    ):
                        why.append(
                            "a vera marker inside a paragraph — write it on a "
                            "line of its own")
        for event in found:
            if isinstance(event, FencedBlock):
                event = event._replace(
                    source=tuple(lines[max(upto, event.line - 1):event.last_line]))
                upto = event.last_line
            events.append(event)
        refused += [f"line {line}: {text}" for text in why]
    return Document(tuple(events), tuple(refused))


def _read(text: str, *, page: bool = False) -> Document:
    """What a document holds: an HTML *page*, or Markdown.

    This function alone says what the code blocks of a document are and where.
    """
    if page:
        # HTML ends a line at each of the three, as the Markdown parser does.
        text = text.removeprefix("\ufeff").replace("\r\n", "\n").replace("\r", "\n")
        return _read_html(text, 1, page=True)
    return _read_markdown(text)


def read_path(path: Path) -> Document:
    """The document at *path*, HTML or Markdown."""
    with path.open(encoding="utf-8", newline="") as file:
        text = file.read()  # its line endings as they are
    return _read(text, page=path.suffix == ".html")


def refused_blocks(path: Path) -> list[str]:
    """What the document at *path* holds that could be code and the gate does
    not read, so that it is written in a form it does and not passed over."""
    return list(read_path(path).refused)


# `vera:diagnostic` — rendered-diagnostic replay (#1291).  A ```text fence
# carrying compiler output (a diagnostic block, a fix text) is otherwise
# validated by nothing: DE_BRUIJN.md §6.2's E130 example went stale the
# moment #1262 extended E130's fix text, and every ```vera-fence gate above
# stayed green throughout (their remit is parsing Vera source, not checking
# rendered TEXT against it).  The annotation pair below travels with the
# fence it documents (no line numbers to maintain, matching `vera:skip-*`)
# and is invisible in rendered markdown, like every other HTML-comment
# annotation here — the fence's rendered appearance is unchanged; only a
# gate can tell the difference.
#
#     <!-- vera:diagnostic file="main.vera" stage="check" error_code="E130" -->
#     ```vera
#     type Meters = Int;
#     ...
#     ```
#     <!-- /vera:diagnostic -->
#     ```text
#     [E130] Error at main.vera, line 9, column 3:
#     ...
#     ```
#
# The program is wrapped in its own ```vera fence — not left bare between
# the two annotation comments — so the documentation example gate
# (`scripts/check_doc_examples.py`, which only collects FENCED blocks) also
# gates it: the fence carries no skip marker (the open annotation already
# sits on the line before it), and the example gate reads the pair as the
# expected failure at `stage`, so the program is held to fail there and
# nowhere earlier.  `scan_diagnostic_examples` strips the fence's opening
# and closing lines before handing the body to the replay, so both gates
# cover the same source with neither seeing the other's markers.
#
# `error_code` is optional: when given, the replay selects the one
# diagnostic with that code (and fails if that is not unique); when
# omitted, the replay requires the program to produce EXACTLY one
# diagnostic in total, so the example stays unambiguous about which
# diagnostic it illustrates either way.  `stage` currently supports only
# `"check"` — the shape #1291 asks to widen later.
_DIAGNOSTIC_OPEN_RE = re.compile(
    r'^\s*<!--\s*vera:diagnostic\s+file="([^"]*)"'
    r'(?:\s+stage="([^"]*)")?'
    r'(?:\s+error_code="([^"]*)")?'
    r'\s*-->\s*$'
)
_DIAGNOSTIC_CLOSE_RE = re.compile(r"^\s*<!--\s*/vera:diagnostic\s*-->\s*$")
_DIAGNOSTIC_HINT_RE = re.compile(r"<!--\s*/?vera:diagnostic")


class DiagnosticExample(NamedTuple):
    """One `vera:diagnostic`-annotated program paired with the ```text
    fence immediately following it that claims to be its rendered
    output."""

    line: int  # 1-based line of the opening annotation comment
    file: str
    stage: str  # defaults to "check" when the attribute is omitted
    error_code: str | None
    program: str  # the inline Vera source between the two comments
    fence_line: int  # 1-based line of the opening ``` of the ```text fence
    fence_content: str
    program_line: int  # 1-based line of the opening ``` of the program's fence


def scan_diagnostic_examples(path: Path) -> tuple[list[DiagnosticExample], list[str]]:
    """Extract `vera:diagnostic`-annotated (program, expected-output) pairs
    from a Markdown file.  Returns ``(examples, problems)`` in the same
    shape :func:`scan_markdown` uses: a dangling open with no close, a
    close with no preceding open, a program not wrapped in its own
    ```vera fence, and a program not immediately followed (blank lines
    aside) by a ```text fence are all reported as problems rather than
    silently skipped.  The returned :class:`DiagnosticExample`'s
    ``program`` field holds the de-fenced source (the ```vera / ```
    marker lines are stripped, not just skipped over) so it can be
    handed to the parser exactly as the example gate hands a fence body.
    """
    events = read_path(path).events
    examples: list[DiagnosticExample] = []
    problems: list[str] = []

    def comment(k: int) -> str:
        """The comment event *k* is, or "" when it is none."""
        event = events[k] if k < len(events) else None
        return event.source if isinstance(event, Comment) else ""

    i = 0
    while i < len(events):
        start_line, text = events[i].line, comment(i)
        i += 1
        open_match = _DIAGNOSTIC_OPEN_RE.match(text)
        if open_match:
            file_attr, stage_attr, code_attr = open_match.groups()
            first = i
            while i < len(events) and not (
                _DIAGNOSTIC_CLOSE_RE.match(comment(i))
                or _DIAGNOSTIC_OPEN_RE.match(comment(i))
            ):
                i += 1
            if not _DIAGNOSTIC_CLOSE_RE.match(comment(i)):
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation has no "
                    f"matching <!-- /vera:diagnostic --> before the next "
                    f"annotation or end of file"
                )
                continue
            enclosed = events[first:i]
            i += 1
            program = enclosed[0] if len(enclosed) == 1 else None
            if (
                not isinstance(program, FencedBlock)
                or program.lang.lower() != "vera"
            ):
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation body "
                    f"must be wrapped in its own ```vera fence (so the "
                    f"documentation example gate also covers it), not left bare "
                    f"between the two annotation comments"
                )
                continue
            rendered = events[i] if i < len(events) else None
            if not isinstance(rendered, FencedBlock):
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation is not "
                    f"immediately followed by a code fence"
                )
                continue
            if rendered.lang.lower() != "text":
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation is "
                    f"followed by a ```{rendered.lang} fence, not ```text"
                )
                continue
            i += 1
            if not rendered.closed:
                problems.append(
                    f"line {rendered.line}: unterminated code fence "
                    f"(no closing ``` before end of file)"
                )
                continue
            examples.append(DiagnosticExample(
                start_line, file_attr, stage_attr or "check", code_attr,
                program.content, rendered.line, rendered.content, program.line,
            ))
            continue
        if _DIAGNOSTIC_CLOSE_RE.match(text):
            problems.append(
                f"line {start_line}: <!-- /vera:diagnostic --> with no "
                f"preceding <!-- vera:diagnostic ... -->"
            )
        elif _DIAGNOSTIC_HINT_RE.search(text):
            problems.append(
                f"line {start_line}: malformed vera:diagnostic annotation: "
                f"{text!r} (expected "
                '<!-- vera:diagnostic file="..." [stage="..."] '
                '[error_code="..."] -->)'
            )
    return examples, problems


def replay_diagnostic_examples(
    examples: list[DiagnosticExample],
) -> list[str]:
    """Re-run each example's program and diff its rendered diagnostic
    against the ```text fence that claims to be its output.  Returns a
    list of human-readable problem strings (empty = every example's
    fence is live-accurate)."""
    from vera.checker import typecheck
    from vera.parser import parse_to_ast

    errors: list[str] = []
    for ex in examples:
        if ex.stage not in REPLAYED_STAGES:
            errors.append(
                f"line {ex.line}: vera:diagnostic stage={ex.stage!r} is not "
                f"replayed yet (only \"check\" is currently supported)"
            )
            continue
        try:
            program = parse_to_ast(ex.program)
            diags = typecheck(program, source=ex.program, file=ex.file)
        except Exception as exc:  # noqa: BLE001 — a bad replay is reported, not raised
            errors.append(
                f"line {ex.line}: replaying the annotated program raised "
                f"{type(exc).__name__}: {exc}"
            )
            continue
        if ex.error_code:
            matches = [d for d in diags if d.error_code == ex.error_code]
            if len(matches) != 1:
                errors.append(
                    f"line {ex.line}: expected exactly one diagnostic with "
                    f"error_code {ex.error_code!r}, found {len(matches)} "
                    f"(of {len(diags)} total)"
                )
                continue
        else:
            if len(diags) != 1:
                errors.append(
                    f"line {ex.line}: expected exactly one diagnostic "
                    f"(no error_code attribute to disambiguate), found "
                    f"{len(diags)}"
                )
                continue
            matches = diags
        live = matches[0].format()
        if live != ex.fence_content:
            errors.append(
                f"line {ex.fence_line}: ```text fence does not match live "
                f"output.\n--- fence ---\n{ex.fence_content}\n--- live ---\n"
                f"{live}"
            )
    return errors


class Annotation(NamedTuple):
    """One vera:skip marker: which stage a block is expected to fail, and why."""

    line: int  # 1-based line of the marker comment
    stage: str  # "parse" | "check" | "verify"
    category: str
    reason: str
    codes: tuple[str, ...] = ()  # one per diagnostic the failure carries; () = any


class RunMarker(NamedTuple):
    """One vera:run marker: an invocation and the output it must print."""

    line: int  # 1-based line of the marker comment
    fn: str  # the function `vera run --fn` calls
    args: tuple[str, ...]  # its arguments, after `--`
    stdout: str | None  # the exact output, escapes decoded; None = unpinned
    reason: str = ""  # why the output is not pinned, when stdout is None


class NoRunMarker(NamedTuple):
    """One vera:no-run marker: why a block names no invocation."""

    line: int  # 1-based line of the marker comment
    category: str  # a run-exclusion property the gate defines
    reason: str


class Template(NamedTuple):
    """One vera:template: a program with a hole for a fence's text."""

    line: int  # 1-based line that opens its comment
    name: str
    before: tuple[str, ...]  # its lines above the hole
    after: tuple[str, ...]  # its lines below the hole
    sample: str = ""  # code its author says fits the hole
    each: str = ""  # what stands before the hole, for each line of code

    def wrap(self, content: str) -> str:
        """The program with *content* in place of the hole's line.  Its lines
        stay lines, so a program line maps back to the document's."""
        if self.each:
            from vera.lexical import blank_comments

            content = "\n".join(
                self.each + line if code.strip() else line
                for line, code in zip(
                    content.split("\n"), blank_comments(content).split("\n"),
                    strict=True,
                )
            )
        return "\n".join((*self.before, content, *self.after))


class CodeBlock(NamedTuple):
    """A code block plus the markers attached to it."""

    line: int  # 1-based line of the opening fence / <pre> tag
    lang: str  # the language tag, "" when the block states none
    content: str
    annotations: tuple[Annotation, ...]
    runs: tuple[RunMarker, ...] = ()
    no_runs: tuple[NoRunMarker, ...] = ()
    within: str | None = None  # the template its vera:in marker names
    template: Template | None = None  # that template, None when it has none
    content_line: int | None = None  # 1-based line of the content's first line

    @property
    def marked(self) -> bool:
        """Whether any marker is attached."""
        return bool(
            self.annotations or self.runs or self.no_runs
            or self.within is not None
        )

    @property
    def program(self) -> str:
        """The text the stages compile: the block's own, or its template
        with the block's text in the hole."""
        if self.template is None:
            return self.content
        return self.template.wrap(self.content)

    def where(self, line: int | None) -> str:
        """Where *line* of :attr:`program` is, for a reader of the document.

        A line of the fence is its own line in the document.  A line of the
        template, or no line at all, is the fence, because the fence is what
        the template was asked to hold.
        """
        if line is None or line < 1:
            return f"line {self.line}"
        if self.template is not None:
            line -= len(self.template.before)
            if not 1 <= line <= len(self.content.split("\n")):
                return (
                    f"line {self.line}, around the fence in its template "
                    f"{self.template.name!r}"
                )
        first = self.line + 1 if self.content_line is None else self.content_line
        return f"line {first + line - 1}"


class StageFailure(NamedTuple):
    """Why a stage refused a block: a message, the code of each diagnostic it
    carried, sorted, repeats included, and the program line of each, the one
    the message shows first (None for one that is on no line of the program)."""

    message: str
    codes: tuple[str, ...] = ()
    lines: tuple[int | None, ...] = ()


class StageOutcome(NamedTuple):
    """Result of running one pipeline stage on one block."""

    stage: str
    status: str  # "ok" | "failed" | "skipped" | "stale"
    error: str | None  # the stage error for "failed" / "skipped"
    annotation: Annotation | None  # set for "skipped" / "stale", and for a
    # "failed" stage whose failure is not the one its marker names


class _Pending:
    """The markers read since the last block, waiting for the next fence."""

    def __init__(self) -> None:
        self.skips: list[Annotation] = []
        self.runs: list[RunMarker] = []
        self.no_runs: list[NoRunMarker] = []
        self.within: str | None = None
        self.first_line: int | None = None

    def __bool__(self) -> bool:
        return bool(
            self.skips or self.runs or self.no_runs or self.within is not None
        )

    def note(self, lineno: int) -> None:
        if self.first_line is None:
            self.first_line = lineno

    def attach(self, block: CodeBlock) -> CodeBlock:
        """*block* with the waiting markers, which then wait no longer."""
        marked = block._replace(
            annotations=tuple(self.skips), runs=tuple(self.runs),
            no_runs=tuple(self.no_runs), within=self.within,
        )
        self.clear()
        return marked

    def clear(self) -> None:
        self.skips.clear()
        self.runs.clear()
        self.no_runs.clear()
        self.within = None
        self.first_line = None


def _flush_pending(pending: _Pending, problems: list[str], where: str) -> None:
    """Report markers that are not immediately followed by a block."""
    if pending:
        problems.append(
            f"line {pending.first_line}: dangling vera marker — "
            f"not immediately followed by {where}"
        )
        pending.clear()


def _decode_value(raw: str) -> str | None:
    """Decode an attribute value's backslash escapes, or None when it holds
    one this grammar does not define."""
    unknown = False

    def one(m: re.Match[str]) -> str:
        nonlocal unknown
        if m.group(1) not in _ESCAPES:
            unknown = True
            return ""
        return _ESCAPES[m.group(1)]

    decoded = _ESCAPE_RE.sub(one, raw)
    return None if unknown else decoded


_EXPECTED = {
    "skip": '<!-- vera:skip-<stage> category="..." [code="..."] reason="..." -->',
    "run": '<!-- vera:run fn="..." [args="..."] stdout="..." (or reason="...") -->',
    "no-run": '<!-- vera:no-run category="..." reason="..." -->',
    "in": '<!-- vera:in template="..." -->',
    "template": '<!-- vera:template name="..." sample="...", its program, and --> on a line of its own',
}


def _parse_attrs(
    kind: str, body: str, line: str, lineno: int,
) -> dict[str, str] | str:
    """The attributes of one marker, or a problem string."""
    family = "skip" if kind.startswith("skip-") else kind
    required, optional = _MARKER_ATTRS[family]
    expected = f"(expected {_EXPECTED[family]})"
    attrs: dict[str, str] = {}
    pos = 0
    while True:
        am = _ATTR_RE.match(body, pos)
        if am is None:
            break
        name, raw = am.group(1), am.group(2)
        if name not in required | optional:
            return f"line {lineno}: vera:{kind} has an unknown attribute {name!r} {expected}"
        if name in attrs:
            return f"line {lineno}: vera:{kind} repeats the attribute {name!r}"
        value = _decode_value(raw)
        if value is None:
            return (
                f"line {lineno}: vera:{kind} attribute {name!r} holds an "
                f"escape other than \\n, \\t, \\\" or \\\\"
            )
        attrs[name] = value
        pos = am.end()
    if body[pos:].strip():
        return f"line {lineno}: malformed vera:{kind} marker: {line.strip()!r} {expected}"
    missing = sorted(required - set(attrs))
    if missing:
        return (
            f"line {lineno}: vera:{kind} is missing "
            f"{' and '.join(repr(a) for a in missing)} {expected}"
        )
    for name in ("category", "reason"):
        if name in attrs and not attrs[name].strip():
            return f"line {lineno}: vera:{kind} has a blank {name!r} — say why"
    return attrs


def parse_run_marker(line: str, lineno: int) -> RunMarker | str | None:
    """Read *line* as a ``vera:run`` marker.

    Returns the :class:`RunMarker`, a problem string when the line is a run
    marker that does not follow the grammar, or ``None`` when the line is
    not a run marker at all.
    """
    m = MARKER_RE.match(line)
    if m is None or m.group("kind") != "run":
        return None
    attrs = _parse_attrs("run", m.group("body"), line, lineno)
    if isinstance(attrs, str):
        return attrs
    if not _FN_NAME_RE.match(attrs["fn"]):
        return (
            f"line {lineno}: vera:run fn={attrs['fn']!r} is not a function "
            f"name"
        )
    try:
        args = tuple(shlex.split(attrs.get("args", ""), posix=True))
    except ValueError as exc:
        return f"line {lineno}: vera:run args do not split: {exc}"
    if ("stdout" in attrs) == ("reason" in attrs):
        return (
            f"line {lineno}: vera:run names its expected stdout, or, when the "
            f"output is not a value to pin (a heap address), a reason — "
            f"exactly one of the two"
        )
    return RunMarker(
        lineno, attrs["fn"], args, attrs.get("stdout"), attrs.get("reason", "")
    )


def _skip_marker(
    stage: str, attrs: dict[str, str], lineno: int, problems: list[str],
) -> Annotation:
    """Build a skip marker, reporting what its attributes get wrong.  The
    marker still attaches, so the block's stage outcome is still computed;
    a problem alone fails the gate."""
    category = attrs["category"]
    if category not in CATEGORIES:
        problems.append(
            f"line {lineno}: vera:skip-{stage} has the unknown category "
            f"{category!r} (one of {', '.join(CATEGORIES)})"
        )
    codes = tuple(attrs.get("code", "").replace(",", " ").split())
    bad = [c for c in codes if not _CODE_RE.match(c)]
    if bad:
        problems.append(
            f"line {lineno}: vera:skip-{stage} code {' '.join(bad)!r} is not "
            f"an error code (E### or W###, or none for a diagnostic that "
            f"carries no code)"
        )
    if not codes and (stage in CODED_STAGES or category == "WRONG"):
        why = (
            f"the {stage} stage reports every error it finds"
            if stage in CODED_STAGES
            else "the code is what a WRONG example teaches"
        )
        problems.append(
            f"line {lineno}: vera:skip-{stage} must name the codes its failure "
            f"carries, code=\"...\", because {why}; without them it would "
            f"excuse any failure at that stage"
        )
    return Annotation(lineno, stage, category, attrs["reason"], codes)


def _take_annotation(
    line: str, lineno: int, pending: _Pending, problems: list[str]
) -> bool:
    """Consume *line* as a marker (or a malformed attempt at one).

    Returns True when the line was marker-shaped and has been handled.
    """
    m = MARKER_RE.match(line)
    if m is not None:
        kind = m.group("kind")
        pending.note(lineno)
        if kind == "run":
            run = parse_run_marker(line, lineno)
            if isinstance(run, str):
                problems.append(run)
            elif run is not None:
                pending.runs.append(run)
            return True
        attrs = _parse_attrs(kind, m.group("body"), line, lineno)
        if isinstance(attrs, str):
            problems.append(attrs)
            return True
        if kind == "in":
            if pending.within is not None:
                problems.append(
                    f"line {lineno}: a second vera:in marker for the same "
                    f"block — a fragment is compiled inside one template"
                )
            else:
                pending.within = attrs["template"]
            return True
        if kind == "no-run":
            if any(m.category == attrs["category"] for m in pending.no_runs):
                problems.append(
                    f"line {lineno}: a second vera:no-run marker with category "
                    f"{attrs['category']!r} for the same block — one marker per "
                    f"category"
                )
            else:
                pending.no_runs.append(
                    NoRunMarker(lineno, attrs["category"], attrs["reason"])
                )
            return True
        stage = kind.removeprefix("skip-")
        ann = _skip_marker(stage, attrs, lineno, problems)
        if any(p.stage == stage for p in pending.skips):
            problems.append(
                f"line {lineno}: duplicate vera:skip-{stage} annotation for "
                f"the same block"
            )
        else:
            pending.skips.append(ann)
        return True
    if ANNOTATION_HINT_RE.search(line):
        problems.append(
            f"line {lineno}: malformed vera marker: {line.strip()!r} "
            f"(expected {_EXPECTED['skip']}, {_EXPECTED['run']}, "
            f"{_EXPECTED['no-run']}, {_EXPECTED['in']} or "
            f"{_EXPECTED['template']})"
        )
        return True
    return False


def _hole_in_code(
    before: Sequence[str], each: str, after: Sequence[str],
) -> bool:
    """Whether the text after *each*, between *before* and *after*, is code: outside every
    comment and string, so text put there is compiled.  The compiler's own
    comment scanner answers, by whether it sees a comment opened there."""
    from vera.lexical import scan_comments

    offset = sum(len(line) + 1 for line in before) + len(each)
    probe = "\n".join((*before, f"{each}--", *after))
    return any(span.start == offset for span in scan_comments(probe))


def _read_template(
    opener: str, line: int, body: Sequence[str], problems: list[str],
) -> tuple[str | None, Template | None]:
    """The name a vera:template comment declares and the template it holds;
    either is None where the comment does not follow the grammar."""
    m = _TEMPLATE_OPEN_RE.match(opener)
    attrs = _parse_attrs("template", m.group("body") if m else "", opener, line)
    if isinstance(attrs, str):
        problems.append(attrs)
        return None, None
    name = attrs["name"]
    if not _TEMPLATE_NAME_RE.match(name):
        problems.append(
            f"line {line}: vera:template name={name!r} is not a template name "
            f"(a lower-case word, with digits and hyphens)"
        )
        return name, None
    from vera.lexical import blank_comments

    if not blank_comments(attrs["sample"]).strip():
        problems.append(
            f"line {line}: vera:template {name!r} has a sample with no code — "
            f"give it code that fits the hole"
        )
        return name, None
    holes = sum(text.count(HOLE) + text.count(LINE_HOLE) for text in body)
    placed = [
        i for i, text in enumerate(body)
        if text.strip() == HOLE
        or (text.endswith(LINE_HOLE) and text.strip() != LINE_HOLE)
    ]
    if holes != 1 or len(placed) != 1:
        problems.append(
            f"line {line}: vera:template {name!r} has {holes} hole(s), "
            f"{len(placed)} of them where a hole stands — a template takes the "
            f"fence's text at one {HOLE}, alone on its line, or its lines at "
            f"one {LINE_HOLE}, after what each takes and at the end of its line"
        )
        return name, None
    at = placed[0]
    before, after = tuple(body[:at]), tuple(body[at + 1:])
    hole = body[at]
    each = hole.removesuffix(LINE_HOLE) if hole.endswith(LINE_HOLE) else ""
    if not _hole_in_code(before, each, after):
        problems.append(
            f"line {line}: vera:template {name!r} has its hole inside a "
            f"comment or a string, where the fence's text would not be compiled"
        )
        return name, None
    return name, Template(line, name, before, after, attrs["sample"], each)


class _MarkerReader:
    """The marker layer of a document, Markdown or HTML: the markers waiting
    for the next block, and the templates the document defines."""

    def __init__(self) -> None:
        self.pending = _Pending()
        self.problems: list[str] = []
        self.templates: dict[str, Template | None] = {}

    def take(self, comment: Comment) -> bool:
        """Consume *comment* when it is a marker or a template."""
        opener, *body = comment.source.split("\n")
        if not _TEMPLATE_OPEN_RE.match(opener):
            return _take_annotation(
                comment.source, comment.line, self.pending, self.problems)
        if not body:
            self.problems.append(
                f"line {comment.line}: malformed vera:template marker: "
                f"{opener!r} (expected {_EXPECTED['template']})"
            )
        elif body[-1].strip() != "-->":
            self.problems.append(
                f"line {comment.line + len(body)}: '-->' ends the vera:template "
                f"comment of line {comment.line} inside its program — close the "
                f"comment with --> on a line of its own"
            )
        else:
            self._define(comment.line, *_read_template(
                opener, comment.line, body[:-1], self.problems))
        return True

    def _define(
        self, line: int, name: str | None, template: Template | None,
    ) -> None:
        if name is None:
            return
        if name in self.templates:
            self.problems.append(
                f"line {line}: a second vera:template named {name!r} — a "
                f"document writes a template once"
            )
            return
        self.templates[name] = template

    def finish(self, blocks: list[CodeBlock], what: str) -> list[CodeBlock]:
        """Give each block the template it names, at the end of the document."""
        _flush_pending(self.pending, self.problems, what)
        used = {block.within for block in blocks}
        for name, template in self.templates.items():
            if name not in used and template is not None:
                self.problems.append(
                    f"line {template.line}: no block uses the vera:template "
                    f"{name!r} — remove it"
                )
        return [self._resolve(block) for block in blocks]

    def _resolve(self, block: CodeBlock) -> CodeBlock:
        from vera.lexical import blank_comments

        if block.within is None:
            return block
        if block.within not in self.templates:
            known = ", ".join(sorted(self.templates)) or "none"
            self.problems.append(
                f"line {block.line}: vera:in names the template "
                f"{block.within!r}, which this document does not define "
                f"(it defines: {known})"
            )
        template = self.templates.get(block.within)
        if template is not None and not blank_comments(block.content).strip():
            self.problems.append(
                f"line {block.line}: the fence holds no code, so its template "
                f"{block.within!r} would be compiled around nothing"
            )
            template = None
        return block._replace(template=template)


def _scan(path: Path, what: str) -> tuple[list[CodeBlock], list[str]]:
    """The code blocks of the document at *path*, each with the markers that
    stand before it.

    A marker is a comment of its own, and belongs to the block that is the
    next thing in the same container.  ``problems`` lists the malformed,
    dangling and duplicate markers, the unusable templates, and everything
    :func:`refused_blocks` does; the gate treats a non-empty list as failure.
    """
    blocks: list[CodeBlock] = []
    reader = _MarkerReader()
    document = read_path(path)
    reader.problems += document.refused
    for event in document.events:
        if isinstance(event, FencedBlock):
            block = reader.pending.attach(CodeBlock(
                event.line, event.lang, event.content, (),
                content_line=event.content_line))
            if event.closed:  # one that is not is refused
                blocks.append(block)
        elif not (isinstance(event, Comment) and reader.take(event)):
            _flush_pending(reader.pending, reader.problems, what)
    return reader.finish(blocks, what), reader.problems


def scan_markdown(path: Path) -> tuple[list[CodeBlock], list[str]]:
    """The code blocks of a Markdown file, and its problems (:func:`_scan`)."""
    return _scan(path, "a code fence")


def scan_html(path: Path) -> tuple[list[CodeBlock], list[str]]:
    """The ``<pre>`` blocks of an HTML file, and its problems (:func:`_scan`).
    A block's language is the ``language-`` class of its ``<pre>``, as a
    Markdown fence's is its tag."""
    return _scan(path, "a <pre> block")


def _as_failure(result: str | StageFailure | None) -> StageFailure | None:
    if result is None or isinstance(result, StageFailure):
        return result
    return StageFailure(result)


def evaluate_block(
    block: CodeBlock,
    stage_runners: Sequence[
        tuple[str, Callable[[str], str | StageFailure | None]]
    ],
) -> list[StageOutcome]:
    """Run a block through ordered pipeline stages, honoring skip markers.

    Each runner takes the block's program (:attr:`CodeBlock.program`: a
    fragment's is its template with the fragment in the hole) and returns ``None`` on success, or
    the failure: a :class:`StageFailure` carrying the codes of what failed,
    or a plain message.  For each stage in order:

    - marked ``skip-<stage>``: the runner still runs.  A failure is the
      expected outcome (``"skipped"``) — unless the marker names codes and
      the failure's codes differ from them, compared as a multiset (one
      entry per diagnostic), which is a different failure from the one the
      marker excuses, or a marker gone out of date (``"failed"``).  A pass
      means the marker is ``"stale"``.  Either way the pipeline stops there.
      A fragment gets here only inside a template that passes every stage with
      its own sample, so the failure is not the template's.
    - unmarked: success (``"ok"``) continues to the next stage; failure
      (``"failed"``) stops the pipeline.
    """
    by_stage = {a.stage: a for a in block.annotations}
    outcomes: list[StageOutcome] = []
    for stage, runner in stage_runners:
        annotation = by_stage.get(stage)
        failure = _as_failure(runner(block.program))
        if failure is not None and failure.lines and failure.lines[0] is not None:
            failure = failure._replace(
                message=f"{block.where(failure.lines[0])}: {failure.message}"
            )
        if annotation is not None:
            if failure is None:
                outcomes.append(StageOutcome(stage, "stale", None, annotation))
            elif annotation.codes and Counter(failure.codes) != Counter(annotation.codes):
                carried = " ".join(sorted(failure.codes)) or "no code"
                outcomes.append(StageOutcome(
                    stage, "failed",
                    f"{failure.message} — it fails {stage} with {carried}, "
                    f"and its vera:skip-{stage} marker names "
                    f"{' '.join(annotation.codes)}",
                    annotation,
                ))
            else:
                outcomes.append(
                    StageOutcome(stage, "skipped", failure.message, annotation)
                )
            break
        if failure is not None:
            outcomes.append(StageOutcome(stage, "failed", failure.message, None))
            break
        outcomes.append(StageOutcome(stage, "ok", None, None))
    return outcomes


def strip_annotations(text: str) -> str:
    """Remove the vera:skip, vera:run, vera:no-run and vera:in markers, the
    vera:template comments, and the render_lists block markers (used by
    build_site.py so the markers never leak into generated site assets).  What
    a fence holds is left as it is.

    A marker goes with its lines, except where it is the first block of a list
    item: there it leaves an empty comment, since what follows is in the item
    only while the item has a first line.
    """
    lines, tokens = _parsed(text)
    kept: list[str] = []
    at = 0
    opens_item = False
    for token in tokens:
        first_block = opens_item
        opens_item = token.type == "list_item_open" or (
            opens_item and token.type.endswith("_open"))
        if token.type != "html_block" or token.map is None or not _is_marker(
            token.content.strip()
        ):
            continue
        first, end = token.map
        kept += lines[at:first]
        if first_block:
            kept.append(lines[first][:lines[first].index("<!--")] + "<!-- -->")
        at = end
    stripped = "\n".join([*kept, *lines[at:]])
    return stripped + "\n" if text.endswith("\n") and stripped else stripped
