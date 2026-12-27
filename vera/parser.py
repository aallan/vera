"""Vera parser — Lark LALR(1) frontend.

Parses .vera source into a Lark Tree, with LLM-oriented error diagnostics.
"""

from __future__ import annotations

import errno
from pathlib import Path
from typing import TYPE_CHECKING, Any, Optional

if TYPE_CHECKING:
    from vera.verifier import VerifyResult

from lark import Lark, Tree
from lark.exceptions import LarkError

from vera.errors import (
    Diagnostic,
    ParseError,
    SourceEncodingError,
    diagnose_comment_problem,
    diagnose_lark_error,
    source_not_utf8,
)
from vera.lexical import (
    ANNOTATIONS_ATTR,
    ORIGIN_ATTR,
    annotation_labels,
    blank_block_comments,
    find_comment_problems,
)

_GRAMMAR_PATH = Path(__file__).parent / "grammar.lark"

_parser: Optional[Lark] = None


def _get_parser() -> Lark:
    """Lazily construct the Lark parser (cached)."""
    global _parser
    if _parser is None:
        # Explicit UTF-8 so users on Windows without PYTHONUTF8=1
        # in their shell still get correct grammar loading (the
        # default locale-encoded read would be cp1252 in en-US
        # Windows; harmless for the current pure-ASCII grammar
        # but defensive for future grammar additions).  See #641
        # for the broader cp1252 audit context.
        _parser = Lark(
            _GRAMMAR_PATH.read_text(encoding="utf-8"),
            parser="lalr",
            start="start",
            propagate_positions=True,
        )
    return _parser


#: U+FEFF, the byte-order mark an editor writes at the start of a UTF-8 file.
_BYTE_ORDER_MARK = "\N{ZERO WIDTH NO-BREAK SPACE}"


def _decode_utf8(raw: bytes, file: Optional[str]) -> str:
    """*raw* as UTF-8, or E024 at the first byte that does not decode."""
    try:
        return raw.decode("utf-8")  # pragma: no mutate — equivalent: the codec name is case-insensitive
    except UnicodeDecodeError as exc:
        raise SourceEncodingError(
            source_not_utf8(raw, exc.start, file)) from None


def strip_byte_order_mark(text: str) -> str:
    """*text* without a U+FEFF at its very start (#1790): editors write
    it and the language has no use for it.  A U+FEFF anywhere else is a
    character and stays."""
    return text[1:] if text.startswith(_BYTE_ORDER_MARK) else text


def decode_source(raw: bytes, file: Optional[str] = None) -> str:
    """*raw*, the bytes of a source file, as its text: UTF-8 (spec 1.1).

    The one place a source's bytes become text, for every command, the
    module resolver and so the language server's imports (#1666): bytes
    that are not UTF-8 raise :class:`SourceEncodingError`, E024, located at
    the first byte that does not decode.  A UTF-8 byte-order mark at the
    very start is dropped (:func:`strip_byte_order_mark`), so every route
    that reads a file sees the text without it.
    """
    return strip_byte_order_mark(_decode_utf8(raw, file))


def normalize_line_ends(text: str) -> str:
    """*text* with every line end a ``\\n``: ``\\r\\n`` and a lone ``\\r``
    read as ``\\n``, as ``Path.read_text`` reads a file.  Only line ends
    change, so every column is the column it was."""
    return text.replace("\r\n", "\n").replace("\r", "\n")


def source_text(text: str) -> str:
    """The text the file reader gives for *text*, a source already decoded:
    its leading byte-order mark dropped (:func:`strip_byte_order_mark`) and
    every line end a ``\\n`` (:func:`normalize_line_ends`).

    The one reading rule for the characters of a source: :func:`read_source`
    applies it to a file's decoded bytes, and the language server to an
    editor's buffer before the compiler sees it (#1788), so the compiler
    reads the program `vera check` reads from the same bytes, with its lines
    cut where the protocol cuts them (``\\n``, ``\\r\\n``, a lone ``\\r``).  A
    buffer that begins with the mark holds it as its first character, so a
    column on its first line is one further right in the buffer than in
    this text (:class:`vera.lsp.convert.LineIndex`).
    """
    return normalize_line_ends(strip_byte_order_mark(text))


def read_source(path: str | Path, file: Optional[str] = None) -> str:
    """The text of the source file at *path*, as every command reads one.

    Its bytes as UTF-8, reported under *file* (the path, by default), read
    by :func:`source_text`: the mark dropped and universal newlines.

    Raises:
        SourceEncodingError: If the file is not UTF-8 (E024).
        OSError: If the file cannot be read (``FileNotFoundError`` among
            them).
    """
    path = Path(path)
    return source_text(_decode_utf8(path.read_bytes(),
                                    file if file is not None else str(path)))


#: The errors that say no file is at a path (#1919): nothing is there
#: (ENOENT), a component on the way is not a directory (ENOTDIR), the
#: path's links go round (ELOOP), or the path is too long to name a file
#: (ENAMETOOLONG); EBADF and Windows' "invalid name" and "not ready"
#: errors are those ``pathlib`` reads as no file too.  Any other error
#: (EACCES above all) says the filesystem could not answer.
_NO_FILE_ERRNOS = frozenset(
    {errno.ENOENT, errno.ENOTDIR, errno.ELOOP, errno.ENAMETOOLONG, errno.EBADF})
_NO_FILE_WINERRORS = frozenset({21, 123, 1921})


def says_no_file(error: OSError) -> bool:
    """Whether *error*, raised asking about a source file, says that no file
    is at its path, rather than that the filesystem could not say (#1919).

    The one reading of a filesystem error the module lookup (spec §8.6.1)
    and a command's read of its own file share, so it does not depend on
    the Python that runs the compiler: ``Path.is_file()`` raised EACCES
    under 3.12 and answers ``False`` for it under 3.14.
    """
    return (error.errno in _NO_FILE_ERRNOS
            or getattr(error, "winerror", None) in _NO_FILE_WINERRORS)


def without_block_comments(source: str, file: Optional[str] = None) -> str:
    """*source* as the grammar reads it: each block comment blanked, every
    position kept.  A malformed comment raises its ParseError."""
    # Block comments nest (spec 1.3), which a regular expression cannot
    # express — so they are resolved before the grammar sees the source
    # (#1112).  Blanking preserves length and line structure exactly, so
    # `propagate_positions` offsets, every diagnostic's line/column, and
    # the formatter's span-based comment attachment all stay faithful.
    # A malformed comment is diagnosed here rather than left to the
    # grammar.  The grammar only ever sees the wreckage — an
    # unterminated `/*` reaches it as a stray `/` — so it blames the
    # wrong token, several lines from the delimiter that actually
    # caused the problem (E020/E021/E023).
    for problem in find_comment_problems(source):
        raise ParseError(diagnose_comment_problem(
            problem.kind, problem.line, problem.column, source, file=file,
        ))
    prepared, _ = blank_block_comments(source)
    return prepared


def parse(source: str, file: Optional[str] = None) -> Tree[Any]:
    """Parse Vera source code into a parse tree.

    Args:
        source: Vera source code as a string.
        file: Optional file path for error messages.

    Returns:
        A Lark Tree representing the parsed program.

    Raises:
        ParseError: If the source contains syntax errors.
            The error includes an LLM-oriented diagnostic with
            a description of the problem, the offending source line,
            a fix suggestion, and a spec reference.
    """
    parser = _get_parser()
    prepared = without_block_comments(source, file)
    try:
        tree = parser.parse(prepared)
    except LarkError as exc:
        # Diagnose against the ORIGINAL source: the blanked copy would
        # quote a line of spaces back at the user.
        diagnostic = diagnose_lark_error(exc, source, file=file)
        raise ParseError(diagnostic) from exc

    # Annotation comments are `%ignore`d, so they never reach the tree —
    # but spec 1.3 requires them in the AST.  Carrying them on the parse
    # result lets `transform()` attach them without taking a `source`
    # argument, which would mean updating every one of its call sites and
    # leaving a future caller free to omit it and silently lose labels on
    # that path.  `setattr` because the attribute belongs to Lark's Tree,
    # which we do not own; `transform()` reads it back by the same name.
    setattr(tree, ANNOTATIONS_ATTR, annotation_labels(source))
    # The same carriage, for the same reason, for the file and the text: a
    # transform-stage diagnostic is placed with them (#1636).
    setattr(tree, ORIGIN_ATTR, (file, source))
    return tree


def parse_file(path: str | Path) -> Tree[Any]:
    """Parse a .vera file.

    Args:
        path: Path to the .vera file.

    Returns:
        A Lark Tree representing the parsed program.

    Raises:
        ParseError: If the file contains syntax errors.
        FileNotFoundError: If the file does not exist.
        SourceEncodingError: If the file is not UTF-8 (E024).
    """
    path = Path(path)
    source = read_source(path)
    return parse(source, file=str(path))


def parse_to_ast(source: str, file: str | None = None) -> Any:
    """Parse Vera source code directly to an AST.

    Args:
        source: Vera source code as a string.
        file: Optional file path for error messages.

    Returns:
        A Program AST node.

    Raises:
        ParseError: If the source contains syntax errors.
        TransformError: If the parse tree cannot be transformed.
    """
    from vera.transform import transform

    tree = parse(source, file=file)
    return transform(tree)


def verify_file(path: str | Path) -> "VerifyResult":
    """Parse, transform, type-check, and verify a .vera file.

    Imports are resolved and the program type-checked as `vera verify` does,
    and only a program that passes is verified: the verifier requires a
    type-checked program.  A resolver or type error comes back as the
    result's diagnostics, with an empty summary and no obligations.

    Args:
        path: Path to the .vera file.

    Returns:
        A VerifyResult with diagnostics (the resolver's and the checker's
        first) and a verification summary.

    Raises:
        ParseError: If the file contains syntax errors.
        TransformError: If the parse tree cannot be transformed.
        FileNotFoundError: If the file does not exist.
        SourceEncodingError: If the file is not UTF-8 (E024).
    """
    from vera.checker import typecheck_with_artifacts
    from vera.resolver import ModuleResolver
    from vera.transform import transform
    from vera.typed import build
    from vera.verifier import VerifyResult, VerifySummary, verify

    path = Path(path)
    source = read_source(path)
    tree = parse(source, file=str(path))
    ast = transform(tree)
    # Resolve and check as `vera verify` does (#1513), and stop where it
    # stops: verifying past a resolver or type error reported a program
    # `vera verify` refuses as verified.
    resolver = ModuleResolver(_root=path.parent)
    resolved = resolver.resolve_imports(ast, path)
    check_diags, artifacts = typecheck_with_artifacts(
        ast, source, file=str(path), resolved_modules=resolved,
    )
    type_diags = resolver.errors + check_diags
    if any(d.severity == "error" for d in type_diags):
        return VerifyResult(diagnostics=type_diags, summary=VerifySummary())
    result = verify(build(ast, resolved, artifacts), source, file=str(path))
    result.diagnostics = type_diags + result.diagnostics
    return result


def typecheck_file(path: str | Path) -> list[Diagnostic]:
    """Parse, transform, and type-check a .vera file.

    Args:
        path: Path to the .vera file.

    Returns:
        A list of Diagnostic objects (empty if no issues found).

    Raises:
        ParseError: If the file contains syntax errors.
        TransformError: If the parse tree cannot be transformed.
        FileNotFoundError: If the file does not exist.
        SourceEncodingError: If the file is not UTF-8 (E024).
    """
    from vera.checker import typecheck
    from vera.resolver import ModuleResolver
    from vera.transform import transform

    path = Path(path)
    source = read_source(path)
    tree = parse(source, file=str(path))
    ast = transform(tree)
    # Resolve imports as `vera check` does (#1513): an unresolved call is an
    # error, so a module-blind check would report every imported name.
    resolver = ModuleResolver(_root=path.parent)
    resolved = resolver.resolve_imports(ast, path)
    return resolver.errors + typecheck(
        ast, source, file=str(path), resolved_modules=resolved,
    )
