"""Vera compiler diagnostics — LLM-oriented error reporting.

Every diagnostic is an instruction to the model that wrote the code.
See spec/00-introduction.md, Section 0.5 "Diagnostics as Instructions".
"""

from __future__ import annotations

import difflib
import shlex
import unicodedata
from dataclasses import dataclass
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import Any, Optional, Protocol, TypedDict

from vera.lexical import CommentProblemKind


@dataclass
class SourceLocation:
    """A position in a Vera source file."""

    file: Optional[str] = None
    line: int = 0
    column: int = 0

    def __str__(self) -> str:
        """The location as a diagnostic's header names it: the file, then
        the line and column where it has a position.  A location with no
        position (line 0: a refusal about the file as a whole) names the file
        alone, and one with neither is empty (#1636); `line 0, column 0`
        would state a position it does not have."""
        parts = []
        if self.file:
            parts.append(self.file)
        if self.line > 0:
            parts.append(f"line {self.line}")
            parts.append(f"column {self.column}")
        return ", ".join(parts)

    def to_dict(self) -> dict[str, object]:
        """Machine-readable representation for JSON output."""
        d: dict[str, object] = {
            "line": self.line,
            "column": self.column,
        }
        if self.file:
            d["file"] = self.file
        return d


@dataclass
class Diagnostic:
    """A single compiler diagnostic.

    Every diagnostic includes:
      - description: what went wrong (plain English)
      - location: where in the source
      - source_line: the offending line of code
      - rationale: why this is an error (which language rule)
      - fix: concrete code showing the corrected form
      - spec_ref: specification chapter and section
    """

    description: str
    location: SourceLocation
    source_line: str = ""
    rationale: str = ""
    fix: str = ""
    spec_ref: str = ""
    severity: str = "error"
    error_code: str = ""
    # #222 Phase D: verification tier this diagnostic concerns, when
    # applicable.  3 on the Tier-3 fallback warnings (E520-E525, E532);
    # None elsewhere.  Surfaced in --json and the LSP diagnostic
    # payload so agents can rank edits by verification strength.
    tier: int | None = None

    def format(self) -> str:
        """Format as a natural language diagnostic for LLM consumption."""
        parts = []

        # Header with location
        loc = str(self.location)
        prefix = f"[{self.error_code}] " if self.error_code else ""
        where = f" at {loc}" if loc else ""
        parts.append(f"{prefix}{self.severity.title()}{where}:")

        # Source context with pointer
        if self.source_line:
            stripped = self.source_line.rstrip()
            parts.append("")
            parts.append(f"    {stripped}")
            if self.location.column > 0:
                pointer = " " * (self.location.column - 1 + 4) + "^"
                parts.append(pointer)

        # Description
        parts.append("")
        for line in self.description.splitlines():
            parts.append(f"  {line}")

        # Rationale
        if self.rationale:
            parts.append("")
            for line in self.rationale.splitlines():
                parts.append(f"  {line}")

        # Fix suggestion
        if self.fix:
            parts.append("")
            parts.append("  Fix:")
            parts.append("")
            for line in self.fix.splitlines():
                parts.append(f"    {line}")

        # Spec reference
        if self.spec_ref:
            parts.append("")
            parts.append(f"  See: {self.spec_ref}")

        return "\n".join(parts)

    def to_dict(self) -> dict[str, object]:
        """Machine-readable representation for JSON output."""
        d: dict[str, object] = {
            "severity": self.severity,
            "description": self.description,
            "location": self.location.to_dict(),
        }
        if self.source_line:
            d["source_line"] = self.source_line
        if self.rationale:
            d["rationale"] = self.rationale
        if self.fix:
            d["fix"] = self.fix
        if self.spec_ref:
            d["spec_ref"] = self.spec_ref
        if self.error_code:
            d["error_code"] = self.error_code
        if self.tier is not None:
            d["tier"] = self.tier
        return d


class VeraError(Exception):
    """Base exception for all Vera compiler errors."""

    def __init__(self, diagnostic: Diagnostic) -> None:
        self.diagnostic = diagnostic
        super().__init__(diagnostic.format())


class ParseError(VeraError):
    """A parse-phase error with LLM-oriented diagnostic."""

    pass


class TransformError(VeraError):
    """An error during Lark tree → AST transformation."""

    pass


class TypeError(VeraError):
    """A type-checking error."""

    pass


class VerifyError(VeraError):
    """A contract verification error."""

    pass


class SourceEncodingError(VeraError):
    """A source file whose bytes do not decode as UTF-8 (E024, #1666)."""

    pass


# =====================================================================
# Common parse error patterns
# =====================================================================

# Maps (expected_tokens, context) to error generators.
# Each generator receives the raw Lark exception info and returns
# a Diagnostic with a tailored message and fix suggestion.


_PARTIAL_DIAGNOSTICS_ATTR = "__vera_partial_diagnostics__"


def attach_partial_diagnostics(
    exc: BaseException, diagnostics: Sequence[Diagnostic],
) -> None:
    """Carry diagnostics already RECORDED when *exc* escaped a pass.

    A compiler pass builds its diagnostic list incrementally and returns it at
    the end, so an exception raised part-way through discards everything the
    pass had already established about the program.  That is the wrong thing
    to lose: those diagnostics are frequently the CAUSE.  A non-regular `data`
    declaration is refused with E129 and then, in a build that still let the
    walk run, sent the ability derivation into a ``RecursionError``; the
    command boundary reported only "internal compiler error", and the one
    diagnostic that told the user what to fix never reached them (#1429,
    PR #1432 re-verification).

    Attached to the EXCEPTION rather than kept in a module global so it is
    scoped to the failing call and safe under concurrent checks.  Storing a
    copy: the pass's own list may keep being mutated by an outer handler.
    """
    try:
        setattr(exc, _PARTIAL_DIAGNOSTICS_ATTR, list(diagnostics))
    except AttributeError:  # pragma: no cover — exotic exception types
        # Some built-in exceptions forbid attribute assignment.  Losing the
        # partial list is strictly better than replacing the original
        # exception with an error about carrying it.
        pass


def partial_diagnostics(exc: BaseException) -> list[Diagnostic]:
    """The diagnostics :func:`attach_partial_diagnostics` carried, if any.

    Returns ``[]`` for an exception that never passed through a recording
    pass, so the caller needs no attribute test of its own.
    """
    found = getattr(exc, _PARTIAL_DIAGNOSTICS_ATTR, None)
    if not isinstance(found, list):
        return []
    return [d for d in found if isinstance(d, Diagnostic)]


#: Default-ignorable code points (Unicode's DerivedCoreProperties) outside
#: the categories above: they display as nothing.
_INVISIBLE_OTHER = frozenset({
    0x034F, 0x115F, 0x1160, 0x17B4, 0x17B5, 0x3164, 0xFFA0,
    *range(0x180B, 0x180E), *range(0xFE00, 0xFE10),
    *range(0xE0100, 0xE01F0),
})


def _name_character(char: str) -> str:
    """*char* as E006 quotes it: itself in quotes when it has a glyph, else
    its code point and name, so a diagnostic never points at nothing.

    No glyph: the Unicode categories ``Cc`` (control), ``Cf`` (format, the
    byte-order mark and the zero-width characters among them), ``Zs`` other
    than the space, ``Zl`` and ``Zp``, and the default-ignorable characters
    of other categories (the combining grapheme joiner, the variation
    selectors, the Hangul fillers) (#1790).
    """
    category = unicodedata.category(char)
    if category in ("Cc", "Cf", "Zl", "Zp") or (
            category == "Zs" and char != " ") or ord(char) in _INVISIBLE_OTHER:
        name = unicodedata.name(char, "").lower() or "control character"
        return f"U+{ord(char):04X} ({name})"
    return f'"{char}"'


def source_lines(source: str, *, keepends: bool = False) -> list[str]:
    """*source*'s lines as a location counts them: cut at ``\\n`` and
    nowhere else, as the lexer counts a line (#1853).

    ``str.splitlines`` also cuts at U+000B, U+000C, U+001C to U+001E,
    U+0085, U+2028 and U+2029, which a comment or a string literal holds
    inside a line (between tokens they are E006), so after one of them the line it returned was not the line the
    location named.  A file is read with universal newlines
    (:func:`vera.parser.read_source`), so its text holds no carriage
    return; a text handed in whole (the language server's, a test's) keeps
    the ``\\r`` of a ``\\r\\n``, which is dropped from each line here as
    ``splitlines`` drops it, and only there.  *keepends* keeps each line's
    ``\\n`` (and that ``\\r``), so the lengths sum to the text's, for a
    caller that turns a line and column into an offset.  A final empty
    piece after a last ``\\n`` is no line, as ``splitlines`` has it."""
    pieces = source.split("\n")
    if keepends:
        lines = [piece + "\n" for piece in pieces[:-1]]
        if pieces[-1]:
            lines.append(pieces[-1])
        return lines
    if pieces[-1] == "":
        pieces.pop()
    return [piece[:-1] if piece.endswith("\r") else piece
            for piece in pieces]


def _get_source_line(source: str, line: int) -> str:
    """Extract a specific line from source text (:func:`source_lines`)."""
    lines = source_lines(source)
    if 1 <= line <= len(lines):
        return lines[line - 1]
    return ""


class Placed(TypedDict):
    """A diagnostic's location and the source line it quotes, built together
    by :func:`locate` and passed to :class:`Diagnostic` as ``**placed``."""

    location: SourceLocation
    source_line: str


class _Point(Protocol):
    """Anything with a 1-based line and column: an ``ast.Span``, a Lark
    token or meta."""

    @property
    def line(self) -> int: ...

    @property
    def column(self) -> int: ...


def locate(file: Optional[str], source: str, line: int = 0,
           column: int = 0) -> Placed:
    """The one way a diagnostic's location and its quoted line are built
    (#1636): *file*, *line* and *column*, with the line of *source* the
    location names.  Spec §0.5.1 requires the file, the line and the column,
    "with the offending source line quoted"; building the two in one place is
    what keeps a stage from shipping one without the other, or a quote of a
    line the location does not name.

    Line 0 is no position (a refusal about the file as a whole): it quotes
    nothing, and the header names the file alone (:class:`SourceLocation`).
    An empty *source* quotes nothing either: a stage that holds no text (the
    transform, before :func:`vera.transform.transform` places its error)."""
    return Placed(
        location=SourceLocation(file=file, line=line, column=column),
        source_line=_get_source_line(source, line),
    )


def locate_at(file: Optional[str], source: str,
              at: _Point | None) -> Placed:
    """:func:`locate` at *at*'s line and column (a span, a token, a Lark
    meta), or at no position when there is none."""
    if at is None or getattr(at, "line", None) is None:
        return locate(file, source)
    return locate(file, source, at.line, at.column)


def span_bounds(source: str, span: Any) -> tuple[int, int] | None:
    """Where the text *span* covers starts and ends in *source*, as offsets
    (1-based line and column, end exclusive), or ``None`` without one.

    The one source slice (#1636), for a diagnostic whose fix splices a
    replacement into the program's own text at a node's offsets.  A message
    that QUOTES an expression, a type or a declaration renders it from the
    node as ``vera fmt`` writes it (:func:`vera.formatter.format_expr_canonical`
    and its siblings; #1573), never from here."""
    if span is None or not source:
        return None
    starts = [0]
    for piece in source_lines(source, keepends=True):
        starts.append(starts[-1] + len(piece))
    if not (1 <= span.line < len(starts) and 1 <= span.end_line < len(starts)):
        return None
    return (starts[span.line - 1] + span.column - 1,
            starts[span.end_line - 1] + span.end_column - 1)


def span_text(source: str, span: Any) -> str | None:
    """The text of *source* that *span* covers (:func:`span_bounds`)."""
    bounds = span_bounds(source, span)
    return None if bounds is None else source[bounds[0]:bounds[1]]


def missing_contract_block(
    file: Optional[str], source: str, line: int, column: int
) -> Diagnostic:
    return Diagnostic(
        description=(
            "Function is missing its contract block. Every function in Vera "
            "must declare requires(), ensures(), and effects() clauses "
            "between the signature and the body."
        ),
        **locate(file, source, line, column),
        rationale=(
            "Vera requires all functions to have explicit contracts so that "
            "every function's behaviour is mechanically checkable."
        ),
        fix=(
            "Add a contract block after the signature:\n"
            "\n"
            "  private fn example(@Int -> @Int)\n"
            "    requires(true)\n"
            "    ensures(@Int.result >= 0)\n"
            "    effects(pure)\n"
            "  {\n"
            "    ...\n"
            "  }"
        ),
        spec_ref='Chapter 5, Section 5.2 "Function Declaration Syntax"',
        error_code="E001",
    )


# The illustrative E001 example shown in every doc mirror (README.md,
# docs/index.html, docs/index.md, spec/00-introduction.md) and used by
# tests/test_errors.py's TestErrorDisplaySync drift guard.  One example,
# one place: "which sample program illustrates E001" cannot fork across
# the docs because every mirror calls `render_e001_doc_example()` (or,
# for docs/index.html, `render_e001_doc_example_html()`) rather than
# hand-copying a rendering of it (#954).
E001_EXAMPLE_FILE = "main.vera"
E001_EXAMPLE_SOURCE = "private fn add(@Int, @Int -> @Int)\n{"
E001_EXAMPLE_LINE = 2
E001_EXAMPLE_COLUMN = 1


def e001_doc_example() -> Diagnostic:
    """The canonical E001 :class:`Diagnostic` every doc mirror renders."""
    return missing_contract_block(
        E001_EXAMPLE_FILE, E001_EXAMPLE_SOURCE, E001_EXAMPLE_LINE, E001_EXAMPLE_COLUMN
    )


def render_e001_doc_example() -> str:
    """Plain-text rendering of the canonical E001 example, byte-identical
    to what ``vera check`` prints for it (modulo trailing whitespace on
    otherwise-blank lines, stripped for the same reason a markdown
    fenced block shouldn't carry invisible trailing spaces).  Embedded
    verbatim in README.md, spec/00-introduction.md, and (via
    ``scripts/build_site.py``) docs/index.md."""
    text = e001_doc_example().format()
    return "\n".join(line.rstrip() for line in text.splitlines())


def render_e001_doc_example_html() -> str:
    """HTML rendering of the canonical E001 example for docs/index.html's
    ``<pre>`` sample block, wrapping each semantic piece of
    :meth:`Diagnostic.format` in the same ``err-*`` span classes the
    page's stylesheet already targets — the HTML mirror of
    :func:`render_e001_doc_example`, built from the same
    :class:`Diagnostic` rather than a hand-copied re-rendering of it.

    Mirrors :meth:`Diagnostic.format`'s own per-section indentation
    (a 2-space indent for the message, 4-space for the fix body) with
    one cosmetic difference: each span's OPENING line has its native
    indent moved to before the ``<span>`` tag rather than inside it —
    matching how the hand-written original was authored, with no
    rendered difference either way.
    """
    diag = e001_doc_example()
    parts: list[str] = [
        f'<span class="err-head">[{diag.error_code}] '
        f"Error at {diag.location}:</span>"
    ]
    if diag.source_line:
        stripped = diag.source_line.rstrip()
        parts.append("")
        parts.append(f'    <span class="err-code">{stripped}</span>')
        if diag.location.column > 0:
            pointer_indent = " " * (diag.location.column - 1 + 4)
            parts.append(f'{pointer_indent}<span class="err-caret">^</span>')

    msg_lines: list[str] = list(diag.description.splitlines())
    if diag.rationale:
        msg_lines.append("")
        msg_lines.extend(diag.rationale.splitlines())
    if msg_lines:
        parts.append("")
        first, *rest = msg_lines
        indented_rest = [f"  {line}" if line else "" for line in rest]
        content = "\n".join([first, *indented_rest])
        parts.append(f'  <span class="err-msg">{content}</span>')

    if diag.fix:
        parts.append("")
        fix_lines = ["Fix:", ""] + [
            f"    {line}" if line else "" for line in diag.fix.splitlines()
        ]
        parts.append(f'  <span class="err-fix">{chr(10).join(fix_lines)}</span>')

    if diag.spec_ref:
        parts.append("")
        parts.append(f'  <span class="err-ref">See: {diag.spec_ref}</span>')

    return "\n".join(parts)


def missing_effect_clause(
    file: Optional[str], source: str, line: int, column: int
) -> Diagnostic:
    return Diagnostic(
        description=(
            "Function is missing its effects() declaration. Every function "
            "in Vera must declare its effects explicitly."
        ),
        **locate(file, source, line, column),
        rationale=(
            "Vera is pure by default. All side effects must be declared in "
            "the function signature so the compiler can track them."
        ),
        fix=(
            "Add an effects clause after the contract block:\n"
            "\n"
            '  effects(pure)              -- for pure functions\n'
            '  effects(<IO>)              -- for functions with IO\n'
            '  effects(<State<Int>>)      -- for stateful functions\n'
            '  effects(<State<Int>, IO>)  -- for multiple effects'
        ),
        spec_ref='Chapter 5, Section 5.5 "Effect Declaration"',
        error_code="E002",
    )


def module_call_dot_syntax(
    file: Optional[str],
    source: str,
    line: int,
    column: int,
) -> Diagnostic:
    """Diagnostic for old dot syntax in module-qualified calls."""
    return Diagnostic(
        description=(
            "Module-qualified calls use '::' between the module path "
            "and the function name, not '.'. "
            "Did you mean to use '::' syntax?"
        ),
        **locate(file, source, line, column),
        rationale=(
            "Vera uses '::' to separate the module path from the function "
            "name in module-qualified calls. The dot-separated module path "
            "is ambiguous with the function name in an LALR(1) grammar, so "
            "'::' provides an unambiguous delimiter."
        ),
        fix=(
            "Use '::' between the module path and the function name:\n"
            "\n"
            "  vera.math::abs(-5)\n"
            "  collections::sort([3, 1, 2])"
        ),
        spec_ref='Chapter 8, Section 8.5.3 "Module-Qualified Calls"',
        error_code="E008",
    )



# The contract clauses spec §5.2 orders before `effects` (#1348).
# `invariant` is NOT among them: the grammar attaches it to `data`
# declarations alone (`data_decl`), so an `invariant` in a function is not
# a misplaced clause but a clause that has no place there — it keeps the
# generic fallback rather than being told to move somewhere it cannot go.
_CONTRACT_CLAUSE_KEYWORDS = frozenset({"requires", "ensures", "decreases"})


def contract_clause_after_effects(
    file: Optional[str],
    source: str,
    line: int,
    column: int,
    keyword: str,
) -> Diagnostic:
    """A contract clause written after the effect clause (#1348).

    The grammar fixes the order — `contract_block` then `effect_clause`
    (spec §10) — so this program is correctly rejected; what was wrong
    was the diagnostic.  It fell to the `unexpected_token` fallback,
    which offered "replace the unexpected token with one of the expected
    tokens, or check for a missing delimiter": inapplicable advice, since
    replacing `decreases` with `,` is not a repair and no delimiter is
    missing.  The repair is a move, and it is stated here.
    """
    return Diagnostic(
        description=(
            f"Contract clause '{keyword}' appears after the 'effects' "
            f"clause. Every contract clause comes first, then 'effects', "
            f"then the body."
        ),
        **locate(file, source, line, column),
        rationale=(
            "A function declaration has a fixed clause order: the "
            "signature, then its contract clauses ('requires', 'ensures' "
            "and 'decreases') in any order among themselves, then "
            "exactly one 'effects' clause, then the body. Once 'effects' "
            "has been read the parser expects the body, so a contract "
            "keyword here begins no construct it can accept."
        ),
        fix=(
            f"Move the '{keyword}(...)' clause above the 'effects' clause, "
            f"so the declaration reads: requires / ensures / decreases, "
            f"then effects, then the body in braces."
        ),
        spec_ref='Chapter 5, Section 5.2 "Function Declaration Syntax"',
        error_code="E032",
    )


# #1349: how a grammar terminal is shown to the reader.
#
# Lark names a terminal the grammar author did not: a literal written
# inline in a rule becomes `__ANON_<n>`.  Those names reached users
# verbatim in `Expected one of:` lists — `__ANON_0` for `->` — telling a
# reader (and a model acting on the message) to supply a token that
# appears nowhere in the language.  The knowledge was already in the
# file, as a special case keyed on `__ANON_9` for `"::"`; what was
# missing is that it applies to every terminal, not one.
#
# The table is DERIVED from the parser's own terminal list rather than
# hand-written, so it cannot fall behind `grammar.lark`: a terminal whose
# pattern is a literal string shows that string (the most useful thing a
# reader can be told), and one whose pattern is a regular expression
# keeps its grammar name, because a class of tokens has no single
# spelling to show.  `tests/test_parse_error_instructions_1348_1349.py`
# walks every terminal the live parser has and fails on any that would
# still render as a raw Lark name.
_TERMINAL_DISPLAY: Optional[dict[str, str]] = None


def _terminal_display_table() -> dict[str, str]:
    """Build (once) the terminal-name → display-form table."""
    global _TERMINAL_DISPLAY
    if _TERMINAL_DISPLAY is None:
        # Imported here, not at module scope: `vera.parser` imports this
        # module for its diagnostics, so a top-level import is a cycle.
        from vera.parser import _get_parser

        table: dict[str, str] = {}
        for term in _get_parser().terminals:
            pattern = term.pattern
            value = getattr(pattern, "value", None)
            if type(pattern).__name__ == "PatternStr" and value:
                table[term.name] = f'"{value}"'
        _TERMINAL_DISPLAY = table
    return _TERMINAL_DISPLAY


def terminal_display(name: str) -> str:
    """The reader-facing form of a grammar terminal name (#1349).

    A literal terminal shows its spelling in quotes (`__ANON_0` → `"->"`,
    `COMMA` → `","`); a pattern terminal and an unknown name are returned
    unchanged, so a caller can always render the result.
    """
    return _terminal_display_table().get(name, name)


def unexpected_token(
    file: Optional[str],
    source: str,
    line: int,
    column: int,
    token: str,
    expected: set[str],
) -> Diagnostic:
    """Fallback diagnostic for unexpected tokens not matching a known pattern."""
    shown = sorted({terminal_display(name) for name in expected})
    expected_str = ", ".join(shown[:8])
    if len(shown) > 8:
        expected_str += ", ..."

    return Diagnostic(
        description=(
            f'Unexpected "{token}" at this position. '
            f"Expected one of: {expected_str}"
        ),
        **locate(file, source, line, column),
        rationale=(
            "The parser reached this position expecting one of the listed "
            "tokens; the token found does not begin any construct valid here."
        ),
        fix=(
            "Replace the unexpected token with one of the expected tokens, "
            "or check for a missing delimiter (such as '}', ')', or ',') "
            "earlier in the construct."
        ),
        spec_ref='Chapter 10, "Formal Grammar"',
        error_code="E005",
    )


# `old` / `new` take an EFFECT reference (spec 7.9.2), so the grammar's
# `old_expr: "old" "(" effect_ref ")"` rejects an expression argument at
# parse time — several tokens to the right of the construct at fault.  A
# model reaching for Dafny's `old(<expr>)` got E005 "Unexpected @ ...
# Expected UPPER_IDENT" with the caret on its own argument (#1173,
# VeraBench VB-T5-009): nothing named `old`, and "expected UPPER_IDENT"
# described the parser's state rather than the misconception.
#
# Keyed by keyword; the value is (code, description, rationale, fix).
_CONTRACT_STATE_ARGS: dict[str, tuple[str, str, str, str]] = {
    "old": (
        "E030",
        "old() takes an effect reference, not an expression. Its only "
        "valid argument is the name of a stateful effect, as in "
        "old(State<Int>), and the call is only valid inside an ensures() "
        "clause.",
        "Vera has no mutable variables: a parameter slot or let binding "
        "holds one value for the whole call, so there is no separate "
        "before-value to ask for. Effect state is the only thing a call "
        "can change, which is why old() names an effect rather than "
        "wrapping an expression. The clause restriction follows from the "
        "same reasoning — requires() and decreases() are evaluated before "
        "the body runs, so every expression in them already observes the "
        "pre-state and old() would have nothing left to refer to.",
        "If you meant the value of a parameter, drop the wrapper — "
        "requires(@Int.0 > 0) says that directly, and the same slot "
        "reads identically in the postcondition. If you meant an "
        "effect's state before the call, name the effect inside an "
        "ensures() clause:\n"
        "\n"
        "  ensures(new(State<Int>) == old(State<Int>) + 1)",
    ),
    "new": (
        "E031",
        "new() takes an effect reference, not an expression. Its only "
        "valid argument is the name of a stateful effect, as in "
        "new(State<Int>), and the call is only valid inside an ensures() "
        "clause.",
        "Vera has no mutable variables: a parameter slot or let binding "
        "holds one value for the whole call, so there is no separate "
        "after-value to ask for. Effect state is the only thing a call "
        "can change, which is why new() names an effect rather than "
        "wrapping an expression. The clause restriction follows from the "
        "same reasoning — requires() and decreases() are evaluated before "
        "the body runs, so the after-state new() names does not exist "
        "yet at that point.",
        "If you meant the value of a parameter, drop the wrapper — "
        "ensures(@Int.result > @Int.0) relates the return value to the "
        "argument directly. If you meant an effect's state after the "
        "call, name the effect inside an ensures() clause:\n"
        "\n"
        "  ensures(new(State<Int>) == old(State<Int>) + 1)",
    ),
}

# Both keywords are three characters; the scan below relies on it.
_CONTRACT_STATE_KEYWORD_LEN = 3


def _line_column(source: str, offset: int) -> tuple[int, int]:
    """Convert a 0-based source offset to a 1-based (line, column)."""
    line = source.count("\n", 0, offset) + 1
    line_start = source.rfind("\n", 0, offset) + 1
    return line, offset - line_start + 1


def _contract_state_arg_at_fault(
    source: str, offset: int | None
) -> tuple[str, int] | None:
    """Is `offset` the first token of an `old(` / `new(` argument?

    Returns `(keyword, keyword_offset)`, or None when the failure is
    something else.  The scan is deliberately narrow: it fires only when
    nothing but whitespace separates the failing token from an `old(` /
    `new(` immediately to its left, which is exactly the position where
    the grammar demands an effect reference.  A failure anywhere later in
    the argument — `old(State<Int> > 0)`, whose real fault is the missing
    `)` — leaves a parsed token in between and falls through to the
    generic diagnostic rather than blaming the wrong construct.

    `source` is the original text while the offset comes from the
    comment-blanked copy `parse()` feeds the grammar. The two agree on
    every offset (blanking preserves length), and they differ in content
    only where a comment sits — so a comment wedged between `old` and its
    argument stops the scan here and falls through to E005. That is the
    conservative direction: a rarely written input keeps the old message
    instead of risking a wrong one.
    """
    if offset is None or not 0 <= offset <= len(source):
        return None
    i = offset - 1
    while i >= 0 and source[i] in " \t\r\n":
        i -= 1
    # A structural precondition, not a filter: everything below reads the
    # keyword as the token *before* `i`, which is only meaningful once `i`
    # is known to be the opening paren.  No input can prove it load-bearing
    # on its own — after the `old` keyword the grammar accepts nothing but
    # `(`, so the parser always fails on the very next token and `i` is
    # always either that paren or the keyword's own last character, and the
    # latter shifts the window off `old` anyway.  Keep it: dropping it would
    # leave the arithmetic below asserting something it never checked.
    if i < 0 or source[i] != "(":
        return None
    j = i - 1
    while j >= 0 and source[j] in " \t\r\n":
        j -= 1
    end = j + 1
    start = end - _CONTRACT_STATE_KEYWORD_LEN
    if start < 0:
        return None
    keyword = source[start:end]
    if keyword not in _CONTRACT_STATE_ARGS:
        return None
    # `keep_old(` ends in the same four characters but is a plain call.
    if start > 0 and (source[start - 1].isalnum() or source[start - 1] == "_"):
        return None
    return keyword, start


def contract_state_argument(
    file: Optional[str], source: str, keyword: str, keyword_offset: int
) -> Diagnostic:
    """Diagnostic for `old(<expr>)` / `new(<expr>)` (#1173)."""
    code, description, rationale, fix = _CONTRACT_STATE_ARGS[keyword]
    line, column = _line_column(source, keyword_offset)
    return Diagnostic(
        description=description,
        **locate(file, source, line, column),
        rationale=rationale,
        fix=fix,
        spec_ref='Chapter 7, Section 7.9.2 "State in Contracts"',
        error_code=code,
    )


_COMMENT_PROBLEMS = {
    "unterminated_block": (
        "E020",
        "Unterminated block comment. The `{-` opened here is never closed.",
        "Block comments nest, so each `{-` needs its own `-}`; this one's "
        "nesting never returns to depth zero, so the comment runs to the end "
        "of the file and swallows the code after it.",
        "Add a matching `-}` for this `{-`. A `{-` *inside* a block comment "
        "opens a nested comment that needs its own closer too. If you meant "
        "a block whose value is negative, separate the delimiters — write "
        "`{ -1 }`, because `{` immediately followed by `-` always opens a "
        "comment.",
    ),
    "unterminated_annotation": (
        "E021",
        "Unterminated annotation comment. The `/*` opened here has no "
        "closing `*/`.",
        "Annotation comments are delimited by `/*` and `*/`; without a "
        "closer the comment extends to the end of the file.",
        "Add a closing `*/`, or use `--` for a comment that runs to the end "
        "of the line.",
    ),
    "nested_annotation": (
        "E023",
        "Annotation comments do not nest. This `/*` sits inside an "
        "annotation comment that already closed at the first `*/`.",
        "Only block comments (`{- -}`) nest; an annotation comment ends at "
        "the first `*/`, so everything after it is parsed as code.",
        "Remove the inner `/*`, or use a block comment `{- ... {- ... -} "
        "... -}` if you need nesting.",
    ),
}


def diagnose_comment_problem(
    kind: CommentProblemKind,
    line: int,
    column: int,
    source: str,
    file: Optional[str] = None,
) -> Diagnostic:
    """Diagnostic for a malformed comment found during the pre-lex scan.

    Without these the grammar only sees the wreckage a malformed comment
    leaves behind and blames the wrong token — an unterminated `/*` is
    reported as an unexpected `/`.
    """
    code, description, rationale, fix = _COMMENT_PROBLEMS[kind]
    return Diagnostic(
        description=description,
        **locate(file, source, line, column),
        rationale=rationale,
        fix=fix,
        spec_ref='Chapter 1, Section 1.3 "Comments"',
        error_code=code,
    )


#: The byte-order marks of the encodings a source that is not UTF-8 most
#: often is, longest first: a UTF-32 mark begins with a UTF-16 one.
_BYTE_ORDER_MARKS: tuple[tuple[bytes, str], ...] = (
    (b"\xff\xfe\x00\x00", "UTF-32"),
    (b"\x00\x00\xfe\xff", "UTF-32"),
    (b"\xff\xfe", "UTF-16"),
    (b"\xfe\xff", "UTF-16"),
)

#: The paths the command line reads stdin through (`vera.cli`'s).
_STDIN_LABELS = frozenset({"-", "/dev/stdin"})


def source_not_utf8(
    raw: bytes, offset: int, file: Optional[str] = None,
) -> Diagnostic:
    """E024: the bytes *raw* of a source file are not UTF-8, and the first
    byte that does not decode is at *offset* (#1666).

    Located at that byte's line and column, counted as the reader counts
    them: lines with universal newlines, and characters, not bytes, along
    the line, since every byte before *offset* decodes.  A leading UTF-8
    byte-order mark is no column and no part of the quoted line: the reader
    drops it (#1790), so the position is the unmarked file's.
    """
    skip = 3 if raw.startswith(b"\xef\xbb\xbf") else 0
    before = raw[skip:offset].decode()
    lines = before.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    line, column = len(lines), len(lines[-1]) + 1
    description = (
        f"Source file is not valid UTF-8: the byte 0x{raw[offset]:02X} at "
        f"offset {offset} (line {line}, column {column}) does not begin a "
        f"valid UTF-8 sequence."
    )
    mark = next((name for bom, name in _BYTE_ORDER_MARKS
                 if raw.startswith(bom)), None)
    if mark is not None:
        description += (
            f" The file begins with a {mark} byte-order mark: it is {mark}, "
            f"not UTF-8."
        )
        source_line, encoding = "", mark
    else:
        start = max(raw[:offset].rfind(b"\n"),
                    raw[:offset].rfind(b"\r"), skip - 1) + 1
        ends = [i for i in (raw.find(b"\n", offset), raw.find(b"\r", offset))
                if i != -1]
        source_line = raw[start:min([*ends, len(raw)])].decode(
            errors="replace")
        encoding = "ISO-8859-1"
    convert = f"iconv -f {encoding} -t UTF-8"
    # A UTF-8 byte-order mark is three bytes the conversion would read as
    # Latin-1 and write as `ï»¿`, which the copy then holds as text: the
    # command for a marked file drops them first (#1763).
    strip = "tail -c +4" if skip else ""
    note = "" if mark is not None else (
        " That command reads the source as Latin-1 (ISO-8859-1); a source in "
        "another encoding names its own after `-f`. In a string literal, a "
        "character can also be written as an escape of its code point, such "
        "as `\\u{E9}` for é."
    )
    if file is None or file in _STDIN_LABELS:
        through = f"{strip} | {convert}" if strip else convert
        fix = (
            f"Convert the source to UTF-8 before `vera` reads it: pipe it "
            f"through `{through}`.{note}"
        )
    else:
        name = Path(file).name
        copy = f"{Path(file).stem}.utf8{Path(file).suffix}"
        command = (f"{strip} {shlex.quote(name)} | {convert}" if strip
                   else f"{convert} {shlex.quote(name)}")
        fix = (
            f"Save the file as UTF-8: in its directory, `{command} > "
            f"{shlex.quote(copy)}` writes a UTF-8 copy, "
            f"which then replaces {name}."
            + (" The command drops the file's UTF-8 byte-order mark before "
               "converting the rest." if strip else "")
            + note
        )
    return Diagnostic(
        description=description,
        # The one quote not cut from decoded text: the file does not decode,
        # so its line is read from the bytes above, and only the location
        # comes from `locate`.
        location=locate(file, "", line, column)["location"],  # pragma: no mutate — only the location is kept; the quote is source_line, read from the bytes
        source_line=source_line,
        rationale=(
            "Vera source is UTF-8: every command reads the program, and "
            "each module it imports, as UTF-8. A byte sequence that is not "
            "UTF-8 names no character, so what the file says is undefined; "
            "a file saved in another encoding, such as Latin-1 or UTF-16, "
            "converts to UTF-8 with its text unchanged."
        ),
        fix=fix,
        spec_ref='Chapter 1, Section 1.1 "Source Encoding"',
        error_code="E024",
    )


# =====================================================================
# Pattern matching for Lark exceptions
# =====================================================================


def diagnose_lark_error(
    exc: Exception,
    source: str,
    file: Optional[str] = None,
) -> Diagnostic:
    """Convert a Lark exception into an LLM-oriented Vera diagnostic.

    Attempts to match against known error patterns first, falling back
    to a generic diagnostic with the raw error info.
    """
    from lark.exceptions import UnexpectedCharacters, UnexpectedToken

    # Pattern: old(<expr>) / new(<expr>) — a contract state form applied
    # to an expression instead of an effect reference (#1173).  Checked
    # before the token-shaped patterns below because the argument can be
    # anything, including a character the lexer rejects outright
    # (`old($x)` raises UnexpectedCharacters, not UnexpectedToken).  A
    # whitespace character the lexer refuses is no argument: it is E006,
    # which names it (#1853).
    if isinstance(exc, UnexpectedToken) or (
            isinstance(exc, UnexpectedCharacters) and not exc.char.isspace()):
        at_fault = _contract_state_arg_at_fault(source, exc.pos_in_stream)
        if at_fault is not None:
            keyword, keyword_offset = at_fault
            return contract_state_argument(file, source, keyword, keyword_offset)

    if isinstance(exc, UnexpectedToken):
        line = exc.line
        column = exc.column
        token = str(exc.token)
        expected = set(exc.expected)

        # Pattern: missing contract block
        # After fn signature, parser expects "requires"/"ensures"/"decreases"
        # but got "{" (the body) or something else
        if token == "{" and expected & {"REQUIRES", "requires", "ENSURES", "ensures"}:  # noqa: S105
            return missing_contract_block(file, source, line, column)

        # Pattern: missing effects clause
        if expected & {"EFFECTS", "effects"}:
            return missing_effect_clause(file, source, line, column)

        # Pattern: old dot syntax for module-qualified calls
        # module_path consumed all idents including the fn name, parser
        # expects "::" (__ANON_9) but got "("
        if token == "(" and "__ANON_9" in expected:  # noqa: S105
            return module_call_dot_syntax(file, source, line, column)

        # Pattern: a contract clause after the effect clause (#1348).
        # Once `effects` is consumed the parser wants the body, so LBRACE
        # in the expected set beside a contract keyword identifies the
        # shape exactly — and a legal program cannot produce it, because
        # a contract clause in its proper place is EXPECTED there rather
        # than surprising.
        if token in _CONTRACT_CLAUSE_KEYWORDS and "LBRACE" in expected:
            return contract_clause_after_effects(
                file, source, line, column, token,
            )

        # Fallback
        return unexpected_token(file, source, line, column, token, expected)

    if isinstance(exc, UnexpectedCharacters):
        line = exc.line
        column = exc.column
        char = exc.char if hasattr(exc, "char") else "?"

        return Diagnostic(
            description=(
                f"Unexpected character {_name_character(char)}. This "
                "character is not valid in Vera source code at this position."
            ),
            **locate(file, source, line, column),
            rationale=(
                "Vera's lexical grammar accepts only a fixed alphabet of "
                "characters; this character is not part of any token."
            ),
            fix=(
                # A whitespace character other than the three that separate
                # tokens (spec 1.2, #1853): removing it would join the tokens.
                "Replace it with a space: only the space, the tab and the "
                "newline separate tokens. Text copied from a rendered page "
                "often carries a no-break space."
                if char.isspace() else
                "Remove the invalid character, or replace it with valid "
                "syntax (for example, use a string literal if the character "
                "was intended as text)."
            ),
            spec_ref='Chapter 1, "Lexical Structure"',
            error_code="E006",
        )

    # Unknown exception type — wrap it
    return Diagnostic(  # diag-fields-exempt: internal fallback for an unrecognised Lark exception; indicates a parser bug, not a user error, so no source-level fix or spec section applies.
        description=f"Internal parser error: {exc}",
        **locate(file, source),
        error_code="E007",
    )


# =====================================================================
# Error code registry
# =====================================================================

ERROR_CODES: dict[str, str] = {
    # W0xx — Warnings
    "W001": "Typed hole",
    "W003": "Unverified assumption (assume statement)",
    "W002": "Async argument evaluates eagerly",
    "W004": "Emitted runtime check not matched by an obligation record",
    "W005": "Runtime checks not reconciled: the program holds typed holes",
    # E0xx — Parse & Transform
    "E001": "Missing contract block",
    "E002": "Missing effect clause",
    "E005": "Unexpected token",
    "E006": "Unexpected character",
    "E007": "Internal parser error",
    "E008": "Module-qualified call uses dot instead of ::",
    "E009": "Invalid string escape sequence",
    "E010": "Unhandled grammar rule",
    # E01x — Module resolution
    "E011": "Circular import detected",
    "E012": "Cannot resolve import (no file found)",
    "E013": "Error parsing imported module",
    "E014": "Module path names two files in one program",
    "E015": "File imported by two module paths",
    # E02x — Lexical: comments, source encoding
    "E020": "Unterminated block comment",
    "E021": "Unterminated annotation comment",
    "E023": "Annotation comments do not nest",
    "E024": "Source file is not valid UTF-8",
    # E03x — Contract constructs (parse)
    "E030": "old() argument is not an effect reference",
    "E031": "new() argument is not an effect reference",
    "E032": "Contract clause after the effects clause",
    # E04x — Expression forms (transform)
    "E040": "Pipe's right operand is not a call",
    "E041": "Float literal too large for Float64",
    # E1xx — Type Checker: Core & Expressions
    "E120": "Data invariant not Bool",
    "E121": "Function body type mismatch",
    "E122": "Pure function performs effects",
    "E123": "Precondition predicate not Bool",
    "E124": "Postcondition predicate not Bool",
    "E125": "Call-site effect mismatch",
    "E126": "Refinement predicate not Bool",
    "E127": "Decreases measure not well-founded",
    "E128": "Quantifier bound not an integer",
    "E129": "Non-regular recursion in a data declaration",
    "E130": "Unresolved slot reference",
    "E131": "Result ref outside ensures",
    "E132": "Cyclic type alias",
    "E133": "Type written with a number of type arguments it does not take",
    "E135": "Array/Map/Set of a type it does not hold, or type arguments given to a data type that takes none",
    "E136": "Unknown type name",
    "E137": "Recursive function declares neither decreases nor Diverge",
    "E138": "Contract calls back into its own function",
    "E139": "Generic instances that grow without bound",
    "E140": "Arithmetic requires numeric operands",
    "E141": "Arithmetic requires matching numeric types",
    "E142": "Cannot compare incompatible types",
    "E143": "Ordering requires orderable operands",
    "E144": "Logical operand not Bool (left)",
    "E145": "Logical operand not Bool (right)",
    "E146": "Unary not requires Bool",
    "E147": "Unary negate requires numeric",
    "E148": "Non-convertible type in string interpolation",
    "E149": "Integer literal out of range for its target type",
    "E150": "Cannot import private declaration",
    "E151": "Function redefines a built-in",
    "E152": "Effect redeclares a built-in effect",
    "E153": "Function name is reserved",
    "E154": "Name is in the library's reserved namespace",
    "E155": "Bare function name supplied by two imports",
    "E156": "Bare data type name supplied by two imports",
    "E157": "Bare constructor name supplied by two imports",
    "E158": "Declaration takes a reserved built-in type name",
    "E159": "Two data declarations share a constructor name",
    "E160": "Array index must be Int or Nat",
    "E161": "Cannot index non-array type",
    "E162": "Array literal element type mismatch",
    "E163": "Result reference does not name the return type",
    "E164": "Index into an array whose element type nothing fixes",
    "E170": "Let binding type mismatch",
    "E171": "Anonymous function body type mismatch",
    "E172": "Assert requires Bool",
    "E173": "Assume requires Bool",
    "E174": "old() outside ensures",
    "E175": "new() outside ensures",
    "E176": "Unknown expression type",
    "E177": "old()/new() names an effect the row does not declare",
    "E178": "Bare call to a where-helper from outside its parent",
    "E179": "Quantifier predicate is not a function of the index to Bool",
    "E180": "Unknown ability in constraint",
    "E181": "Constraint references undeclared type variable",
    "E182": "Slot reference to a zero-size type",
    "E183": "Let binding of a zero-size type",
    "E184": "Name declared twice in one namespace",
    "E185": "Declaration takes a built-in ability's name or operation",
    "E186": "Quantifier index type is not Int or Nat",
    "E187": "Contract predicate performs an effect",
    "E188": "Missing visibility on a top-level declaration",
    "E189": "old()/new() names an effect with no state",
    "E190": "Function value whose parameter is narrower, or result wider, than its function type's",
    "E191": "old()/new() where the clause cannot read the function's cell",
    "E192": "Import list names no importable declaration",
    "E193": "Function value whose result is Never, where its function type's result has a value",
    "E194": "Function has more than one decreases clause",
    # E2xx — Type Checker: Calls
    "E200": "Unresolved function",
    "E201": "Wrong argument count",
    "E202": "Argument type mismatch",
    "E203": "Effect operation wrong argument count",
    "E204": "Effect operation argument type mismatch",
    "E205": "Conflicting type argument inference",
    "E206": "Generic type parameter instantiated at Unit",
    "E207": "Non-literal SQL argument",
    "E208": "SQL placeholder count mismatch",
    "E209": "Unsupported SQL placeholder syntax",
    "E210": "Unknown constructor",
    "E211": "Constructor is nullary",
    "E212": "Constructor wrong field count",
    "E213": "Constructor field type mismatch",
    "E214": "Unknown nullary constructor",
    "E215": "Constructor requires arguments",
    "E216": "Empty tuple type",
    "E217": "Bare effect operation must be qualified or handled",
    "E220": "Unresolved qualified call",
    "E230": "Module not found",
    "E231": "Function not imported from module",
    "E232": "Function is private in module",
    "E233": "Function not found in module",
    "E240": "Ability operation wrong argument count",
    "E241": "Ability operation argument type mismatch",
    "E242": "Ord ability operation on non-orderable type",
    "E243": "Eq ability operation on non-Eq-derivable type",
    "E244": "Hash or Show ability operation on a type that does not satisfy it",
    # E3xx — Type Checker: Control Flow
    "E300": "If condition not Bool",
    "E301": "If branches incompatible types",
    "E302": "Match arm type mismatch",
    "E310": "Unreachable match arm",
    "E311": "Non-exhaustive match (ADT)",
    "E312": "Non-exhaustive match (Bool)",
    "E313": "Non-exhaustive match (infinite type)",
    "E314": "Pattern cannot match the scrutinee's type",
    "E320": "Unknown constructor in pattern",
    "E321": "Pattern constructor wrong arity",
    "E322": "Unknown nullary constructor in pattern",
    "E323": "Empty tuple pattern",
    "E330": "Unknown effect in handler",
    "E331": "Handler state type mismatch",
    "E332": "Effect has no such operation",
    "E333": "Handler with-state but no state declaration",
    "E334": "State update type name mismatch",
    "E335": "State update expression type mismatch",
    "E336": "Handler state diverges from the State<T> cell type",
    "E337": "Builtin effect handler type-argument arity",
    "E338": "Unknown effect in an effect row",
    "E339": "Handler-clause State operation code generation cannot lower",
    "E340": "Code generation cannot lower this construct",
    "E341": "Exn handler clause value incompatible with the handler's",
    "E342": "Handler clause parameter type the operation's value does not fit",
    "E343": "State handler gives its cell no first value",
    # E5xx — Verification
    "E500": "Postcondition verified false",
    "E501": "Call-site precondition violation",
    "E502": "@Nat subtraction underflow obligation not discharged",
    "E503": "@Nat binding-site narrowing may be negative",
    "E504": "@Nat narrowing unverified and not runtime-guarded",
    "E505": "Refinement predicate may be violated at narrowing site",
    "E506": "Refinement narrowing not statically verified (Tier-3)",
    "E507": "Assertion verified false",
    "E520": "Cannot verify contract (generic function with no concrete instantiation)",
    "E521": "Cannot verify precondition (undecidable)",
    "E522": "Cannot verify postcondition (body undecidable)",
    "E523": "Cannot verify postcondition (expression undecidable)",
    "E524": "Cannot verify postcondition (timeout)",
    "E525": "Cannot verify termination metric",
    "E526": "Division or modulo by zero",
    "E527": "Array index out of bounds",
    "E528": "Arithmetic overflow",
    "E529": "Float-to-integer truncation domain (NaN, infinity, or out of i64 range)",
    "E532": "Cannot verify call-site precondition (undecidable)",
    "E535": "Cannot statically verify assertion (runtime-checked)",
    "E534": "Contract holds only from a disclosed fact",
    "E533": "Instantiated handler state diverges from the State<T> cell type",
    "E538": "Premise set unsatisfiable (no call can reach the body)",
    "E539": "Premise set contradictory beyond the author's premises",
    "E540": "Premise satisfiability not established (Tier 1 withheld)",
    "E541": "Runtime-check claim not matched by an emitted check",
    "E543": "Obligation not statically verified and no runtime check can guard it",
    "E544": "Obligation holds only from a fact learned where the program may have stopped early",
    # E6xx — Codegen
    "E600": "Unsupported parameter type",
    "E601": "Unsupported return type",
    "E602": "Unsupported body expression type",
    "E607": "State cell type code generation cannot lower",
    "E612": "Exn with unsupported type",
    "E613": "Type does not satisfy ability constraint",
    "E614": "Program contains typed holes",
    "E615": "Cannot interpolate value of unknown type",
    "E616": "Cannot infer closure return type for call_indirect",
    "E617": "Refinement predicate not compilable to runtime guard",
    "E618": "Nested refinement base unsupported",
    "E620": "Function dropped: skipped callee or no function table",
    "E624": "Call with no target reached code generation",
    "E699": "Internal compiler error",
    # E7xx — Testing
    "E700": "Contract violation during testing",
    "E701": "Cannot generate test inputs",
    "E702": "Test execution error",
    "E703": "Tier 1 proof refuted by a test run",
    # E8xx — Run: a program's own failure while it runs
    "E800": "Runtime trap",
    # E9xx — Command: the command line's own refusals
    "E900": "Source file not found",
    "E901": "Option not accepted by this command",
    "E902": "Options that contradict each other",
    "E903": "Invalid option value",
    "E904": "Command not understood",
    "E905": "Module exports no function",
    "E906": "--fn names no exported function",
    "E907": "Entry function dropped by code generation",
    "E908": "Program does not meet the target's requirements",
    "E909": "Arguments do not fit the function's parameters",
    "E910": "Server cannot bind its address",
    "E911": "Optional dependency not installed",
    "E912": "Output path cannot be written",
    "E913": "Source file cannot be read",
    "E914": "Function to run leaves a State cell unhandled",
}


def close_names(name: str, candidates: Iterable[str]) -> list[str]:
    """The *candidates* a misspelt *name* may have meant, the closest first
    and at most three: the ones that differ in case alone, then by
    similarity.  The one place a fix gets a suggested spelling from."""
    known = sorted(set(candidates))
    same = [c for c in known if c.casefold() == name.casefold()]
    return list(dict.fromkeys(
        [*same, *difflib.get_close_matches(name, known, n=3)]))[:3]
