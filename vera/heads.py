"""The declarations of a library file, read without their bodies (#1731).

Every command needs what the library declares: the names, the signatures,
the ``requires`` a call owes, the data types and the aliases.  Only a
program that takes a file needs the bodies in it, and they are most of its
text.  :func:`read_heads` reads the rest.

It is the grammar's own reading, by the same parser and the same
transformer.  Where the parser has read a declared function's effect
clause and the ``{`` of its body, the lexer is moved to the body's closing
brace, and past the ``where`` block after it.  The parser is given a typed
hole for the body, and the hole is dropped with the body: a
:class:`FnHead` has none, so code that asks a head for a body fails.

For the library's files alone (:mod:`vera.prelude` is the one caller).  A
fault inside a skipped body is not seen here, so a program's own file, or
one it imports, is always read whole (:func:`vera.parser.parse`), and
``tests/test_library_heads_1731.py`` reads every library file whole.
"""

from __future__ import annotations

import functools
import re
from dataclasses import dataclass, fields
from typing import NamedTuple, TypeAlias

from lark.exceptions import LarkError
from lark.lexer import Token

from vera import ast
from vera.errors import ParseError, diagnose_lark_error
from vera.parser import _get_parser, without_block_comments
from vera.transform import transform


@dataclass(frozen=True)
class FnHead:
    """What a library function declares: every field of its
    :class:`vera.ast.FnDecl` but its body, its ``where`` block and the
    spans that cover them, and the library file it is written in."""

    file: str
    name: str
    forall_vars: tuple[str, ...] | None
    forall_constraints: tuple[ast.AbilityConstraint, ...] | None
    params: tuple[ast.TypeExpr, ...]
    return_type: ast.TypeExpr
    contracts: tuple[ast.Contract, ...]
    effect: ast.EffectRow
    name_span: ast.Span | None


#: A library declaration as a command that does not compile it reads it.  A
#: declaration that is not a function has no body, and is the whole one.
Head: TypeAlias = FnHead | ast.Decl


def head_of(fn: ast.FnDecl, file: str) -> FnHead:
    """The head of *fn*, which :func:`read_heads` read with a hole for its
    body.  Any other body is one the reader failed to skip."""
    if fn.body.statements or not isinstance(fn.body.expr, ast.HoleExpr):
        raise ValueError(
            f"library file {file!r}: the body of {fn.name!r} was not skipped")
    return FnHead(file=file, **{
        f.name: getattr(fn, f.name) for f in fields(FnHead)
        if f.name != "file"})


class _Skip(NamedTuple):
    """What the reader asks of the grammar."""

    #: The parser's states after a declared function's effect clause, before
    #: the ``{`` of its body.  A closure's body is the same rule, reached
    #: from another state, so one written in a ``requires`` is read.
    before_body: frozenset[int]
    #: The token type of a typed hole.
    hole: str
    #: One comment, run of space, string or brace, by the grammar's own
    #: terminals; a brace is in the group ``brace``.
    token: re.Pattern[str]
    #: Space and comments, then a ``{``.
    opening: re.Pattern[str]


_PROBE = "fn f(-> @Unit) requires(true) ensures(true) effects(pure) { ? }"


@functools.lru_cache(maxsize=1)
def _skip() -> _Skip:
    parser = _get_parser()
    before: set[int] = set()
    hole = ""
    for probe in (_PROBE, "forall<T> " + _PROBE):
        reader = parser.parse_interactive(probe)
        for token in reader.lexer_thread.lex(  # type: ignore[no-untyped-call]
                reader.parser_state):
            reader.feed_token(token)
            if token.type == "LBRACE":
                before.add(reader.parser_state.state_stack[-2])
            elif token.value == "?":
                hole = token.type
    patterns = {t.name: t.pattern.to_regexp() for t in parser.terminals}
    ignored = "|".join(f"(?:{patterns[name]})" for name in parser.ignore_tokens)
    return _Skip(
        frozenset(before), hole,
        re.compile(rf"{ignored}|(?:{patterns['STRING_LIT']})|(?P<brace>[{{}}])"),
        # Possessive: what is ignored is read once and never given back, so
        # a brace in a comment is not the block's, and a `where` that opens
        # no block is refused in one pass.
        re.compile(rf"(?:{ignored})*+{patterns['LBRACE']}"))


def _closing(text: str, start: int, file: str) -> int:
    """The offset of the ``}`` that closes the block whose text begins at
    *start*.  A brace in a string or a comment is not one."""
    depth = 1
    for token in _skip().token.finditer(text, start):
        if token["brace"] == "{":
            depth += 1
        elif token["brace"] == "}":
            depth -= 1
            if depth == 0:
                return token.start()
    line = text.count("\n", 0, start) + 1
    raise ValueError(
        f"library file {file!r}: the block opened on line {line} is not closed")


def read_heads(source: str, file: str) -> tuple[Head, ...]:
    """The declarations of *source*, the text of the library file *file*,
    in order, each function without its body."""
    skip = _skip()
    text = without_block_comments(source, file)
    reader = _get_parser().parse_interactive(text)
    state = reader.parser_state
    lexing = reader.lexer_thread.state
    assert lexing is not None  # noqa: S101 — it was made with a text
    position = lexing.line_ctr
    last: Token | None = None
    skipped = closed = False
    try:
        for token in reader.lexer_thread.lex(  # type: ignore[no-untyped-call]
                state):
            if closed and token.type == "WHERE":
                opening = skip.opening.match(text, position.char_pos)
                if opening is None:
                    raise ValueError(
                        f"library file {file!r}: `where` on line {token.line}"
                        " opens no block")
                end = _closing(text, opening.end(), file) + 1
                position.feed(text[position.char_pos:end])
                closed = False
                continue
            closed, skipped = skipped, False
            reader.feed_token(token)
            last = token
            if (token.type == "LBRACE"
                    and state.state_stack[-2] in skip.before_body):
                end = _closing(text, position.char_pos, file)
                position.feed(text[position.char_pos:end])
                reader.feed_token(Token.new_borrow_pos(skip.hole, "?", token))
                skipped = True
        tree = reader.feed_eof(last)  # type: ignore[no-untyped-call]
    except LarkError as exc:
        raise ParseError(
            diagnose_lark_error(exc, source, file=file)) from exc
    return tuple(
        head_of(tld.decl, file) if isinstance(tld.decl, ast.FnDecl)
        else tld.decl
        for tld in transform(tree).declarations)
