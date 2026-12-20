"""The HTML parser's host binding (§9.7.4): ``html_parse``.  The
readers, ``html_to_string``, ``html_text`` and ``html_query``, are the
library's own (``vera/library/html.vera``, #1731).

Extracted verbatim from `execute()` in `vera/codegen/api.py` (#421); the host
callbacks call the module-level heap helpers in `vera.runtime.heap`.
"""

from __future__ import annotations

import html as _html
import importlib.util
import re
from html.parser import HTMLParser
from typing import Any

import wasmtime

from vera.runtime.heap import (
    _alloc_attrs,
    _alloc_result_ok_i32,
    _alloc_string,
    _call_alloc,
    _read_wasm_string,
    _ShadowGuard,
    _write_i32,
)


#: A numeric character reference as ``html.unescape`` reads one: ``&#`` and
#: decimal digits, or ``&#x`` and hex digits, then an optional ``;``.  The
#: leading zeros are apart from the digits that give its value.
_NUMERIC_CHARREF = re.compile(r"&#(?:([xX])0*([0-9a-fA-F]+)|0*([0-9]+))(;?)")

#: A reference with more significant digits than this, in either base, is
#: past U+10FFFF.
_CHARREF_DIGITS = 8


def bounded_unescape(text: str) -> str:
    """``html.unescape(text)``, for a numeric character reference of any
    length (#1502).

    ``html.unescape`` converts a reference's digits with ``int()``, which
    Python refuses past 4,300 digits, so a long one raised Python's
    integer-string limit out of the parser.  Each numeric reference is
    written first with its leading zeros dropped, which leaves its value,
    and so its character, as it was; one with more significant digits than
    :data:`_CHARREF_DIGITS` is past U+10FFFF, and is written as the first
    value past it, which ``html.unescape`` reads as U+FFFD, the character
    the HTML standard gives a numeric reference outside the Unicode range,
    as it does for a shorter one."""
    def short(m: re.Match[str]) -> str:
        x, hex_digits, dec_digits, semi = m.groups()
        digits = hex_digits if x else dec_digits
        if len(digits) > _CHARREF_DIGITS:
            return "&#1114112" + semi
        return f"&#{x}{digits}{semi}" if x else f"&#{digits}{semi}"
    return _html.unescape(_NUMERIC_CHARREF.sub(short, text))


def _bounded_html_parser() -> type[HTMLParser]:
    """A private copy of ``html.parser`` whose ``unescape`` is
    :func:`bounded_unescape`.

    ``HTMLParser`` calls the module's own ``unescape`` for text and
    attribute values; a copy of the module, not in ``sys.modules``, lets
    this parser use the bounded one without changing ``html.parser`` for
    any other code in the process."""
    spec = importlib.util.find_spec("html.parser")
    assert spec is not None and spec.loader is not None  # noqa: S101
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.unescape = bounded_unescape  # type: ignore[attr-defined]
    parser: type[HTMLParser] = module.HTMLParser
    return parser


#: ``HTMLParser`` as :func:`_bounded_html_parser` builds it, its own class
#: rather than the standard library's.
_BoundedHTMLParser = _bounded_html_parser()


def register_html(linker: wasmtime.Linker, ops_used: set[str]) -> None:
    """Register the HTML parser on `linker` when the module imports it."""
    from vera.wasm.html_serde import write_html

    class _VeraHTMLParser(_BoundedHTMLParser):  # type: ignore[misc,valid-type]
        """Lenient HTML parser producing a tree of node dicts."""

        def __init__(self) -> None:
            super().__init__(convert_charrefs=True)
            self._root: dict[str, Any] = {
                "tag": "element", "name": "html",
                "attrs": {}, "children": [],
            }
            self._stack: list[dict[str, Any]] = [self._root]

        def handle_starttag(
            self, tag: str, attrs: list[tuple[str, str | None]],
        ) -> None:
            node: dict[str, Any] = {
                "tag": "element",
                "name": tag,
                "attrs": {k: (v or "") for k, v in attrs},
                "children": [],
            }
            self._stack[-1]["children"].append(node)
            # Void elements don't get pushed
            if tag.lower() not in (
                "area", "base", "br", "col", "embed", "hr", "img",
                "input", "link", "meta", "param", "source", "track",
                "wbr",
            ):
                self._stack.append(node)

        def handle_endtag(self, tag: str) -> None:
            # Pop back to matching tag (lenient)
            for i in range(len(self._stack) - 1, 0, -1):
                if self._stack[i]["name"] == tag:
                    self._stack[i + 1:] = []
                    break

        def handle_data(self, data: str) -> None:
            if data:
                self._stack[-1]["children"].append(
                    {"tag": "text", "content": data},
                )

        def handle_comment(self, data: str) -> None:
            self._stack[-1]["children"].append(
                {"tag": "comment", "content": data},
            )

        def get_root(self) -> dict[str, Any]:
            children: list[Any] = self._root["children"]
            if len(children) == 1 and children[0].get("tag") == "element":
                result: dict[str, Any] = children[0]
                return result
            return self._root

    if "html_parse" in ops_used:
        def host_html_parse(
            caller: wasmtime.Caller, ptr: int, length: int,
        ) -> int:
            text = _read_wasm_string(caller, ptr, length)
            # The parser is lenient: no input is malformed to it, so
            # nothing it raises is a parse error with a message of its
            # own.  Whatever it raises reaches the failure-value
            # boundary (``vera.runtime.boundary``, #1502), which
            # returns ``Err`` with the runtime's message, never the
            # library's text; a ``RuntimeInvariantError`` from the
            # marshalling below passes it, and stops the program.
            parser = _VeraHTMLParser()
            parser.feed(text)
            root = parser.get_root()
            # #692: hold the shadow-stack window open across
            # the full tree marshalling AND the final
            # Result.Ok wrapper alloc.
            with _ShadowGuard(caller) as guard:
                html_ptr = write_html(
                    caller, _call_alloc, _write_i32,
                    _alloc_string, _alloc_attrs,
                    guard, root,
                )
                guard.push(html_ptr)
                return _alloc_result_ok_i32(caller, html_ptr)

        linker.define_func(
            "vera", "html_parse",
            wasmtime.FuncType(
                [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
                [wasmtime.ValType.i32()],
            ),
            host_html_parse, access_caller=True,
        )
