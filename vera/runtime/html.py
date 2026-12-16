"""HTML effect host bindings (§9.7.4).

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
    _decode_attrs,
    _read_i32,
    _read_wasm_string,
    _HostRoots,
    _ShadowGuard,
    _rooted_read,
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


#: The elements with no end tag and no children (the HTML standard's void
#: elements).
_VOID_ELEMENTS = frozenset((
    "area", "base", "br", "col", "embed", "hr", "img",
    "input", "link", "meta", "param", "source", "track",
    "wbr",
))


def _html_escape(s: str) -> str:
    """Escape &, <, > for HTML text content."""
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def _html_escape_attr(s: str) -> str:
    """Escape &, <, >, " for HTML attribute values."""
    return (s.replace("&", "&amp;").replace("<", "&lt;")
             .replace(">", "&gt;").replace('"', "&quot;"))


# The walks below are loops over an explicit stack, not recursions, so no
# depth or width of tree ends them (#1502).  Each visits the nodes in the
# order the recursive walk it replaced did, and returns what it returned.


def html_to_string_py(node: dict[str, Any]) -> str:
    """Serialize a Python HtmlNode dict to HTML text (``html_to_string``)."""
    parts: list[str] = []
    # A node dict to write, or an element's end tag as its text.
    pending: list[Any] = [node]
    while pending:
        item = pending.pop()
        if isinstance(item, str):
            parts.append(item)
            continue
        tag = item.get("tag", "text")
        if tag == "text":
            parts.append(_html_escape(str(item.get("content", ""))))
            continue
        if tag == "comment":
            content = str(item.get("content", "")).replace("-->", "-- >")
            parts.append(f"<!--{content}-->")
            continue
        name = item.get("name", "div")
        attrs: dict[str, str] = item.get("attrs", {})
        attr_str = "".join(f' {k}="{_html_escape_attr(v)}"' for k, v in attrs.items())
        parts.append(f"<{name}{attr_str}>")
        if str(name).lower() in _VOID_ELEMENTS:
            continue
        pending.append(f"</{name}>")
        pending.extend(reversed(item.get("children", [])))
    return "".join(parts)


def html_text_py(node: dict[str, Any]) -> str:
    """The text a Python HtmlNode dict holds, in document order
    (``html_text``): an element's is its children's, a comment holds none."""
    parts: list[str] = []
    pending: list[dict[str, Any]] = [node]
    while pending:
        item = pending.pop()
        tag = item.get("tag", "text")
        if tag == "text":
            parts.append(str(item.get("content", "")))
        elif tag != "comment":
            pending.extend(reversed(item.get("children", [])))
    return "".join(parts)


def _html_matches_selector(node: dict[str, Any], sel: str) -> bool:
    """Check if a single element matches a simple selector."""
    if node.get("tag") != "element":
        return False
    name = str(node.get("name", ""))
    attrs: dict[str, str] = node.get("attrs", {})
    if sel.startswith("#"):
        return bool(attrs.get("id", "") == sel[1:])
    if sel.startswith("."):
        classes = str(attrs.get("class", "")).split()
        return sel[1:] in classes
    if sel.startswith("[") and sel.endswith("]"):
        attr_name = sel[1:-1]
        return bool(attr_name in attrs)
    return bool(name == sel)


def html_query_py(node: dict[str, Any], selector: str) -> list[dict[str, Any]]:
    """The elements a simple descendant-combinator selector matches
    (``html_query``), in the order the matching visits them.

    A visit of an element at selector part *depth* that matches it either
    takes the element (at the last part) or visits its children at the
    next part; then, whether or not it matched, it visits its children
    from the first part.  An element reached by more than one visit is
    taken once per visit, as the recursive walk took it."""
    results: list[dict[str, Any]] = []
    parts = selector.strip().split()
    if not parts:
        return results
    last = len(parts) - 1
    pending: list[tuple[dict[str, Any], int]] = [(node, 0)]
    while pending:
        item, depth = pending.pop()
        if item.get("tag") != "element":
            continue
        children = item.get("children", [])
        # Pushed last first: the visits from the first part run after the
        # visits at the next part, as the recursive walk made them.
        pending.extend((child, 0) for child in reversed(children))
        if _html_matches_selector(item, parts[depth]):
            if depth == last:
                results.append(item)
            else:
                pending.extend((child, depth + 1) for child in reversed(children))
    return results


def register_html(linker: wasmtime.Linker, ops_used: set[str]) -> None:
    """Register the requested HTML host functions on `linker`."""
    from vera.wasm.html_serde import read_html, write_html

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
            if tag.lower() not in _VOID_ELEMENTS:
                self._stack.append(node)

        def handle_startendtag(
            self, tag: str, attrs: list[tuple[str, str | None]],
        ) -> None:
            # A ``/`` before a start tag's ``>`` closes nothing: a void
            # element has no children anyway, and on any other element
            # the HTML standard ignores it, so ``<span/>`` opens a span.
            self.handle_starttag(tag, attrs)

        def handle_endtag(self, tag: str) -> None:
            # An end tag closes the nearest open element of its name, and
            # every element opened inside it, so what follows belongs to
            # that element's parent.  One with no open element of its name
            # is ignored (spec §9.7.4).  The root the parser makes, at the
            # bottom of the stack, is never closed.
            for i in range(len(self._stack) - 1, 0, -1):
                if self._stack[i]["name"] == tag:
                    del self._stack[i:]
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
            # #692: hold the roots open across the full tree marshalling
            # AND the final Result.Ok wrapper alloc.  They live in a heap
            # block (#1502), so a tree of any depth and width fits.
            with _HostRoots(caller) as roots:
                html_ptr = write_html(
                    caller, _call_alloc, _write_i32,
                    _alloc_string, _alloc_attrs,
                    roots, root,
                )
                roots.push(html_ptr)
                return _alloc_result_ok_i32(caller, html_ptr)

        linker.define_func(
            "vera", "html_parse",
            wasmtime.FuncType(
                [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
                [wasmtime.ValType.i32()],
            ),
            host_html_parse, access_caller=True,
        )

    if "html_to_string" in ops_used:
        def host_html_to_string(
            caller: wasmtime.Caller, ptr: int,
        ) -> tuple[int, int]:
            node = _rooted_read(caller, ptr, lambda: read_html(
                caller, ptr, _read_i32,
                _read_wasm_string, _decode_attrs,
            ))
            text = html_to_string_py(node)
            return _alloc_string(caller, text)

        linker.define_func(
            "vera", "html_to_string",
            wasmtime.FuncType(
                [wasmtime.ValType.i32()],
                [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
            ),
            host_html_to_string, access_caller=True,
        )

    if "html_query" in ops_used:
        def host_html_query(
            caller: wasmtime.Caller,
            node_ptr: int, sel_ptr: int, sel_len: int,
        ) -> tuple[int, int]:
            selector = _read_wasm_string(caller, sel_ptr, sel_len)
            # The input tree stays rooted across the read, whose map
            # reads allocate, and across the result array's alloc: the
            # matches are the tree's own nodes (#1502), immutable values a
            # result may share, so nothing is written back and no match
            # needs a root of its own.  The returned (arr_ptr, count) pair
            # is unrooted once this returns; the WASM-side caller re-roots
            # it via ``gc_shadow_push`` as the values land in locals
            # (``_translate_html_query`` in ``vera/wasm/calls_markup.py``),
            # with no allocation between the return and the store.
            with _ShadowGuard(caller) as guard:
                guard.push(node_ptr)
                node = read_html(
                    caller, node_ptr, _read_i32,
                    _read_wasm_string, _decode_attrs,
                )
                matches = html_query_py(node, selector)
                count = len(matches)
                arr_ptr = 0
                if count > 0:
                    arr_ptr = _call_alloc(caller, count * 4)
                    for i, m in enumerate(matches):
                        _write_i32(caller, arr_ptr + i * 4, m["ptr"])
            return (arr_ptr, count)

        linker.define_func(
            "vera", "html_query",
            wasmtime.FuncType(
                [wasmtime.ValType.i32(),
                 wasmtime.ValType.i32(), wasmtime.ValType.i32()],
                [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
            ),
            host_html_query, access_caller=True,
        )

    if "html_text" in ops_used:
        def host_html_text(
            caller: wasmtime.Caller, ptr: int,
        ) -> tuple[int, int]:
            node = _rooted_read(caller, ptr, lambda: read_html(
                caller, ptr, _read_i32,
                _read_wasm_string, _decode_attrs,
            ))
            text = html_text_py(node)
            return _alloc_string(caller, text)

        linker.define_func(
            "vera", "html_text",
            wasmtime.FuncType(
                [wasmtime.ValType.i32()],
                [wasmtime.ValType.i32(), wasmtime.ValType.i32()],
            ),
            host_html_text, access_caller=True,
        )
