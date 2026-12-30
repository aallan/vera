#!/usr/bin/env python
r"""Inline fence markers for the documentation example gate (#538, #1481).

A documentation code block carries its gate instructions as HTML comments on
the lines immediately before its opening fence (or its ``<pre>`` tag)::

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

      <!-- vera:template name="two-ints"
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
  the items of a call.  It is written once in its
  document, under a name, wherever suits, and every fence that names it gets
  the fence's text put in place of the hole's line.  The result goes through
  the stages a whole block goes through, and the markers above apply to it as
  they do to a block.  ``$`` begins no Vera token, so the hole cannot be
  mistaken for a program.  A diagnostic is reported at the fence's own line in
  the document.  The gate infers nothing: a fragment with no ``vera:in`` is
  read as the whole program it is not, and fails.

A fence is a line that opens, after any indentation, with a run of three or
more backticks or tildes; its language is the first word of its info string;
and a run of the same character at least as long closes it.
:func:`read_document` is the one reader of fences, and every script and test
that reads a document's fences uses it.  It is not a CommonMark parser.  A
code block in a form it does not read is refused, with its line, by
:func:`refused_blocks`: a fence that opens on the line of a list or quote
marker, one inside a block quote, one whose list item ends before it does, an
indented code block, and a ``<pre>`` or a ``language-`` class in Markdown.  In
HTML every ``<pre>`` is read, and a ``language-`` class on another element or
a line that opens a fence is refused.  So a block is read or the document
fails; none is passed over.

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
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path
from typing import NamedTuple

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
# The line that opens a template's comment, and the line that closes it.
_TEMPLATE_OPEN_RE = re.compile(r"^\s*<!--\s*vera:template(?![\w-])(?P<body>.*)$")
_TEMPLATE_CLOSE_RE = re.compile(r"^\s*-->\s*$")
_TEMPLATE_NAME_RE = re.compile(r"^[a-z][a-z0-9-]*$")
_FN_NAME_RE = re.compile(r"^[a-z_][A-Za-z0-9_]*$")
_CODE_RE = re.compile(r"^(?:[EW]\d{3}|none)$")

# The attributes each marker kind takes: (required, optional).
_MARKER_ATTRS: dict[str, tuple[frozenset[str], frozenset[str]]] = {
    "skip": (frozenset({"category", "reason"}), frozenset({"code"})),
    "run": (frozenset({"fn"}), frozenset({"args", "stdout", "reason"})),
    "no-run": (frozenset({"category", "reason"}), frozenset()),
    "in": (frozenset({"template"}), frozenset()),
    "template": (frozenset({"name"}), frozenset()),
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
_RENDER_LISTS_LINE_RE = re.compile(
    r"^[ \t]*<!--\s*render_lists:(?:begin|end)\b.*-->[ \t]*$"
)


class Fence(NamedTuple):
    """An opening code fence, as CommonMark reads one."""

    indent: str  # the whitespace before the fence characters
    char: str  # "`" or "~"
    length: int  # how many of them
    lang: str  # the first word of the info string, "" when there is none


_FENCE_LINE_RE = re.compile(r"^(?P<indent>[ \t]*)(?P<run>`{3,}|~{3,})(?P<info>.*)$")
_FENCE_CLOSE_RE = re.compile(r"^[ \t]*(?P<run>`{3,}|~{3,})[ \t]*$")


def fence_opener(line: str) -> Fence | None:
    """The fence *line* opens, or None when it opens none.

    CommonMark's rule: three or more backticks or tildes, and an info string
    whose first word is the language.  A backtick fence's info string cannot
    itself contain a backtick — such a line is inline code, not a fence.
    Indentation is accepted at any depth: in these documents an indented
    fence is one inside a list item, where GitHub renders it as a fence.
    """
    m = _FENCE_LINE_RE.match(line)
    if m is None:
        return None
    run, info = m.group("run"), m.group("info")
    if run[0] == "`" and "`" in info:
        return None
    words = info.split()
    return Fence(m.group("indent"), run[0], len(run), words[0] if words else "")


def fence_closes(fence: Fence, line: str) -> bool:
    """Whether *line* closes *fence*: the same character, at least as many,
    and nothing after them but whitespace."""
    m = _FENCE_CLOSE_RE.match(line)
    return (
        m is not None
        and m.group("run")[0] == fence.char
        and len(m.group("run")) >= fence.length
    )


def _dedent(line: str, fence: Fence) -> str:
    """Remove up to the fence's own indentation from a content line, as
    CommonMark does."""
    width = len(fence.indent)
    i = 0
    while i < width and i < len(line) and line[i] in " \t":
        i += 1
    return line[i:]


class TextLine(NamedTuple):
    """A line of a document outside every fence."""

    line: int  # 1-based
    text: str


class FencedBlock(NamedTuple):
    """A fence and what it holds, as :func:`read_document` reads one."""

    line: int  # 1-based line of the opening fence
    fence: Fence
    opener: str  # the opening line, as written
    body: tuple[str, ...]  # the lines between the fences, as written
    closer: str | None  # the closing line, None when the document ends first

    @property
    def content(self) -> str:
        """The body with the fence's own indentation removed."""
        return "\n".join(_dedent(line, self.fence) for line in self.body)

    @property
    def source(self) -> tuple[str, ...]:
        """Every line of the block as written, its fences included."""
        closer = () if self.closer is None else (self.closer,)
        return (self.opener, *self.body, *closer)


def read_document(lines: Sequence[str]) -> Iterator[TextLine | FencedBlock]:
    """Split a Markdown document into its fences and the lines outside them.

    The one reader of fences: every script that selects, skips or strips by
    fence reads through it, so no two of them can disagree about where a
    fence starts or ends.  Every line is accounted for, in order.
    """
    i = 0
    while i < len(lines):
        fence = fence_opener(lines[i])
        if fence is None:
            yield TextLine(i + 1, lines[i])
            i += 1
            continue
        start = i
        i += 1
        while i < len(lines) and not fence_closes(fence, lines[i]):
            i += 1
        yield FencedBlock(
            start + 1, fence, lines[start], tuple(lines[start + 1:i]),
            lines[i] if i < len(lines) else None,
        )
        i += 1


def fenced_lines(text: str, lang: str) -> list[tuple[int, str]]:
    """The ``(1-based line, text)`` of every line inside *text*'s fences
    tagged *lang*, the fences themselves excluded."""
    return [
        (part.line + offset, line)
        for part in read_document(text.splitlines())
        if isinstance(part, FencedBlock) and part.fence.lang.lower() == lang
        for offset, line in enumerate(part.body, start=1)
    ]


_PRE_OPEN_RE = re.compile(r"<pre(?=[\s>/])[^>]*>", re.IGNORECASE)
_PRE_CLOSE_RE = re.compile(r"</pre\s*>", re.IGNORECASE)
_CLASS_RE = re.compile(
    r"""\bclass\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'>]+))""", re.IGNORECASE
)
_TAG_RE = re.compile(r"<[a-z][^>]*>", re.IGNORECASE)
_CODE_SPAN_RE = re.compile(r"(`+)(?!`).*?(?<!`)\1(?!`)")
_CONTAINER_RE = re.compile(r"(?P<mark>>|[-*+](?= |$)|\d{1,9}[.)](?= |$))(?P<gap> *)")
_BREAK_RE = re.compile(r"^(?:#{1,6}(?: |$)|(?:(?:\* *){3,}|(?:- *){3,}|(?:_ *){3,}|=+)$)")


def _html_language(tag: str) -> str | None:
    """The language the ``language-`` class of an HTML *tag* names."""
    m = _CLASS_RE.search(tag)
    for name in "".join(m.groups(default="")).split() if m else ():
        if name.lower().startswith("language-"):
            return name[len("language-"):]
    return None


class _Containers:
    """Where a line outside every fence stands in its Markdown list items,
    and whether it opens a code block :func:`read_document` does not read."""

    def __init__(self) -> None:
        self._items: list[int] = []  # the column each open item's text is at
        self._paragraph = False  # whether a paragraph is open, which an
        # indented line continues
        self._comment = False

    def fence(self, block: FencedBlock) -> str | None:
        """Why a renderer ends *block* before its closing line, or None."""
        self._paragraph = False
        self._leave(_column(block.fence.indent))
        text_at = self._items[-1] if self._items else 0
        for offset, line in enumerate(block.source[1:], start=1):
            if line.strip() and _column(line) < text_at:
                return (
                    f"line {block.line + offset}: a line of a fence that stands "
                    f"left of the list item the fence is in, which ends it"
                )
        return None

    def text(self, line: str) -> str | None:
        """The form of code block *line* opens, or None."""
        if self._comment:
            self._comment = "-->" not in line
            return None
        rest = line.expandtabs(4)
        if not rest.strip():
            self._paragraph = False
            return None
        prose = _CODE_SPAN_RE.sub("", rest)
        if prose.rfind("<!--") > prose.rfind("-->"):
            self._comment, self._paragraph = True, False
            return None
        if _PRE_OPEN_RE.search(prose + ">") or any(
            _html_language(tag) for tag in _TAG_RE.findall(prose)
        ):
            return "an HTML code block"
        column = _column(rest)
        if not self._paragraph or _CONTAINER_RE.match(rest.lstrip()):
            self._leave(column)
        at = self._items[-1] if self._items else 0
        marked = False
        while True:
            column = _column(rest)
            if column - at >= 4 and not self._paragraph:
                return "an indented code block"
            m = _CONTAINER_RE.match(rest, column)
            if m is None or column - at >= 4:
                break
            marked, self._paragraph = True, False
            gap = len(m.group("gap"))
            at = m.end("mark") + (gap if 1 <= gap <= 4 else min(gap, 1))
            if m.group("mark") != ">":
                self._items.append(max(at, m.end("mark") + 1))
            rest = " " * m.end() + rest[m.end():]
            if not rest.strip():
                return None
        body = rest.strip()
        if marked and fence_opener(body) is not None:
            return "a fence on the line of a list or quote marker"
        self._paragraph = not (_BREAK_RE.match(body) or body.endswith("-->"))
        return None

    def _leave(self, column: int) -> None:
        """Close the list items a line at *column* is not in."""
        while self._items and self._items[-1] > column:
            self._items.pop()


def _column(line: str) -> int:
    """The column *line*'s text starts at."""
    expanded = line.expandtabs(4)
    return len(expanded) - len(expanded.lstrip())


def refused_blocks(path: Path) -> list[str]:
    """Each code block of the document at *path* in a form no reader here
    reads, so that it is written in one that is and not passed over."""
    text = path.read_text(encoding="utf-8")
    refused: list[str] = []

    def refuse(line: int, form: str) -> None:
        refused.append(
            f"line {line}: {form}, a form the gate does not read — write it "
            f"as a fence on lines of its own"
        )

    if path.suffix == ".html":
        # Blank each <pre> block, which `scan_html` reads, line by line.
        outside = re.sub(
            f"{_PRE_OPEN_RE.pattern}.*?{_PRE_CLOSE_RE.pattern}",
            lambda m: "\n" * m.group().count("\n"), text,
            flags=re.IGNORECASE | re.DOTALL,
        )
        for lineno, line in enumerate(outside.split("\n"), start=1):
            body = line.strip()
            while (m := _CONTAINER_RE.match(body)) is not None:
                body = body[m.end():]
            if fence_opener(body) is not None:
                refuse(lineno, "a Markdown fence in an HTML page")
        for tag in _TAG_RE.finditer(outside):
            if _html_language(tag.group()):
                refuse(
                    outside.count("\n", 0, tag.start()) + 1,
                    "a language- class on an element other than <pre>",
                )
        return refused
    containers = _Containers()
    for part in read_document(text.splitlines()):
        if isinstance(part, TextLine):
            form = containers.text(part.text)
            if form is not None:
                refuse(part.line, form)
        elif (early := containers.fence(part)) is not None:
            refused.append(early)
    return refused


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
    parts = list(read_document(path.read_text(encoding="utf-8").splitlines()))
    examples: list[DiagnosticExample] = []
    problems: list[str] = []

    def text_at(k: int) -> str | None:
        part = parts[k] if k < len(parts) else None
        return part.text if isinstance(part, TextLine) else None

    i = 0
    while i < len(parts):
        line = text_at(i)
        i += 1
        if line is None:
            continue
        start_line = parts[i - 1].line
        open_match = _DIAGNOSTIC_OPEN_RE.match(line)
        if open_match:
            file_attr, stage_attr, code_attr = open_match.groups()
            first = i
            while i < len(parts):
                inner = text_at(i)
                if inner is not None and (
                    _DIAGNOSTIC_CLOSE_RE.match(inner)
                    or _DIAGNOSTIC_OPEN_RE.match(inner)
                ):
                    break
                i += 1
            closer = text_at(i)
            if closer is None or not _DIAGNOSTIC_CLOSE_RE.match(closer):
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation has no "
                    f"matching <!-- /vera:diagnostic --> before the next "
                    f"annotation or end of file"
                )
                continue
            enclosed = parts[first:i]
            i += 1
            program = enclosed[0] if len(enclosed) == 1 else None
            if (
                not isinstance(program, FencedBlock)
                or program.fence.lang.lower() != "vera"
            ):
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation body "
                    f"must be wrapped in its own ```vera fence (so the "
                    f"documentation example gate also covers it), not left bare "
                    f"between the two annotation comments"
                )
                continue
            while (blank := text_at(i)) is not None and blank.strip() == "":
                i += 1
            rendered = parts[i] if i < len(parts) else None
            if not isinstance(rendered, FencedBlock):
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation is not "
                    f"immediately followed by a code fence"
                )
                continue
            if rendered.fence.lang.lower() != "text":
                problems.append(
                    f"line {start_line}: vera:diagnostic annotation is "
                    f"followed by a ```{rendered.fence.lang} fence, not ```text"
                )
                continue
            i += 1
            if rendered.closer is None:
                problems.append(
                    f"line {rendered.line}: unterminated code fence "
                    f"(no closing ``` before end of file)"
                )
                continue
            examples.append(DiagnosticExample(
                start_line, file_attr, stage_attr or "check", code_attr,
                program.content, rendered.line, rendered.content,
            ))
            continue
        if _DIAGNOSTIC_CLOSE_RE.match(line):
            problems.append(
                f"line {start_line}: <!-- /vera:diagnostic --> with no "
                f"preceding <!-- vera:diagnostic ... -->"
            )
        elif _DIAGNOSTIC_HINT_RE.search(line):
            problems.append(
                f"line {start_line}: malformed vera:diagnostic annotation: "
                f"{line.strip()!r} (expected "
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

    def holds(self, line: int | None) -> bool:
        """Whether *line* of :attr:`program` is the block's own text."""
        if self.template is None:
            return True
        if line is None:
            return False
        own = line - len(self.template.before)
        return 1 <= own <= len(self.content.split("\n"))

    def where(self, line: int | None) -> str:
        """Where *line* of :attr:`program` is, for a reader of the document.

        A line of the fence is its own line in the document.  A line of the
        template, or no line at all, is the fence, because the fence is what
        the template was asked to hold.
        """
        if line is None or line < 1:
            return f"line {self.line}"
        if self.template is not None:
            if not self.holds(line):
                return (
                    f"line {self.line}, around the fence in its template "
                    f"{self.template.name!r}"
                )
            line -= len(self.template.before)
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
    "template": '<!-- vera:template name="...", its program, and --> on a line of its own',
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
    return name, Template(line, name, before, after, each)


class _MarkerReader:
    """The marker layer of a document, Markdown or HTML: the markers waiting
    for the next block, and the templates the document defines."""

    def __init__(self) -> None:
        self.pending = _Pending()
        self.problems: list[str] = []
        self.templates: dict[str, Template | None] = {}
        self._open: tuple[int, str, list[str]] | None = None

    def take(self, line: str, lineno: int) -> bool:
        """Consume *line* when it is a marker or part of a template."""
        if self._open is not None:
            start, opener, body = self._open
            if _TEMPLATE_CLOSE_RE.match(line):
                self._open = None
                self._define(start, *_read_template(opener, start, body, self.problems))
            elif "-->" in line:
                self._open = None
                self.problems.append(
                    f"line {lineno}: '-->' ends the vera:template comment of "
                    f"line {start} inside its program — close the comment with "
                    f"--> on a line of its own"
                )
            else:
                body.append(line)
            return True
        m = _TEMPLATE_OPEN_RE.match(line)
        if m is not None:
            if "-->" in line:
                self.problems.append(
                    f"line {lineno}: malformed vera:template marker: "
                    f"{line.strip()!r} (expected {_EXPECTED['template']})"
                )
            else:
                self._open = (lineno, line, [])
            return True
        return _take_annotation(line, lineno, self.pending, self.problems)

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

    def interrupt(self) -> None:
        """A block starts here: a template comment still open never closed."""
        if self._open is not None:
            self.problems.append(
                f"line {self._open[0]}: vera:template comment is not closed "
                f"with --> on a line of its own before the next block or end "
                f"of file"
            )
            self._open = None

    def finish(self, blocks: list[CodeBlock], what: str) -> list[CodeBlock]:
        """Give each block the template it names, at the end of the document."""
        self.interrupt()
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


def scan_markdown(path: Path) -> tuple[list[CodeBlock], list[str]]:
    """Extract fenced code blocks (with markers) from a Markdown file.

    Fences are read by :func:`read_document`.  Returns ``(blocks,
    problems)``.  ``problems`` lists malformed, dangling, and duplicate
    markers, unusable templates, unterminated fences, and the code blocks in
    a form :func:`read_document` does not read — the gate treats a
    non-empty list as failure.
    """
    blocks: list[CodeBlock] = []
    reader = _MarkerReader()
    reader.problems += refused_blocks(path)
    for part in read_document(path.read_text(encoding="utf-8").splitlines()):
        if isinstance(part, TextLine):
            if not reader.take(part.text, part.line):
                _flush_pending(reader.pending, reader.problems, "a code fence")
            continue
        reader.interrupt()
        if part.closer is None:
            # The fence ran to EOF — malformed markdown must fail loudly, not
            # be tested (or skip-annotated) as if well-formed.
            reader.problems.append(
                f"line {part.line}: unterminated code fence (no closing "
                f"{part.fence.char * part.fence.length} before end of file)"
            )
            reader.pending.clear()
            continue
        blocks.append(reader.pending.attach(
            CodeBlock(part.line, part.fence.lang, part.content, ())
        ))
    return reader.finish(blocks, "a code fence"), reader.problems


def scan_html(path: Path) -> tuple[list[CodeBlock], list[str]]:
    """Extract ``<pre>`` code blocks (with markers) from an HTML file.

    Strips HTML tags and decodes entities to recover plain text content.  A
    block's language is the ``language-`` class of its ``<pre>``, as a
    Markdown fence's is its tag.  A marker applies to the ``<pre>`` block
    opening on the line immediately after it.  Returns ``(blocks, problems)``
    like :func:`scan_markdown`.
    """
    text = path.read_text(encoding="utf-8")
    blocks: list[CodeBlock] = []
    reader = _MarkerReader()
    reader.problems += refused_blocks(path)
    pos = 0

    def between(end: int) -> None:
        """Read the whole lines from *pos* to *end*: what shares a line with
        a block's own tags is no marker."""
        first = text.count("\n", 0, pos) + 1
        lines = text[pos:end].split("\n")
        for offset, line in enumerate(lines):
            shares = (offset == 0 and pos > 0) or (
                offset == len(lines) - 1 and end < len(text)
            )
            if not shares and not reader.take(line, first + offset):
                _flush_pending(reader.pending, reader.problems, "a <pre> block")

    while (opened := _PRE_OPEN_RE.search(text, pos)) is not None:
        between(opened.start())
        reader.interrupt()
        start_line = text.count("\n", 0, opened.start()) + 1
        closed = _PRE_CLOSE_RE.search(text, opened.end())
        if closed is None:
            # Malformed HTML must fail loudly even with no marker pending.
            reader.problems.append(
                f"line {start_line}: unterminated <pre> block "
                f"(no closing </pre> before end of file)"
            )
            reader.pending.clear()
            return reader.finish(blocks, "a <pre> block"), reader.problems
        content = html.unescape(
            re.sub(r"<[^>]+>", "", text[opened.end():closed.start()])
        )
        leading = content[:len(content) - len(content.lstrip())]
        blocks.append(reader.pending.attach(CodeBlock(
            start_line, _html_language(opened.group()) or "", content.strip(), (),
            content_line=text.count("\n", 0, opened.end()) + 1
            + leading.count("\n"),
        )))
        pos = closed.end()
    between(len(text))
    return reader.finish(blocks, "a <pre> block"), reader.problems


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
      marker excuses, or a marker gone out of date (``"failed"``), or unless
      a diagnostic is on a line of the block's template, which is the
      template's fault and no fragment's (``"failed"``).  A pass means the marker is ``"stale"``.  Either way
      the pipeline stops there.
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
            elif not all(block.holds(line) for line in failure.lines or (None,)):
                outcomes.append(StageOutcome(
                    stage, "failed",
                    f"{failure.message} — a diagnostic is not on the fence's "
                    f"own lines, and its vera:skip-{stage} marker excuses "
                    f"only what is: correct the template",
                    annotation,
                ))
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
    """Remove the vera:skip, vera:run, vera:no-run and vera:in marker lines,
    the vera:template comments, and the render_lists block markers (used by
    build_site.py so the markers never leak into generated site assets).
    What a fence holds is left as it is."""
    kept: list[str] = []
    in_template = False
    for part in read_document(text.splitlines(keepends=True)):
        if isinstance(part, FencedBlock):
            in_template = False
            kept.extend(part.source)
            continue
        line = part.text.rstrip("\n")
        if in_template:
            in_template = "-->" not in line
        elif _TEMPLATE_OPEN_RE.match(line):
            in_template = "-->" not in line
        elif not (MARKER_RE.match(line) or _RENDER_LISTS_LINE_RE.match(line)):
            kept.append(part.text)
    return "".join(kept)
