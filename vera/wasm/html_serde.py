"""WASM memory marshalling for HtmlNode ADT.

Provides bidirectional conversion between Python HTML node dicts
and the WASM HtmlNode ADT memory representation.  Used by host
function bindings in vera.codegen.api.

Write direction (Python -> WASM):
  write_html(caller, alloc, write_i32, alloc_string, map_alloc,
             roots, node) -> int (heap pointer)

Read direction (WASM -> Python):
  read_html(caller, ptr, read_i32, read_string,
            decode_attrs) -> dict

HtmlNode ADT layouts (from prelude injection -> registration.py):
  HtmlElement(String, Map<String,String>, Array<HtmlNode>)
    tag=0  String at +4, Map at +12, Array(ptr,len) at +16  total=24
  HtmlText(String)
    tag=1  String at +4  total=12 (padded to 16 for 8-byte alignment)
  HtmlComment(String)
    tag=2  String at +4  total=12 (padded to 16 for 8-byte alignment)

Python HtmlNode representation:
  {"tag": "element", "name": "div", "attrs": {"class": "foo"}, "children": [...]}
  {"tag": "text", "content": "hello"}
  {"tag": "comment", "content": "<!-- ... -->"}

#692: ``write_html`` takes a ``roots`` parameter — an open
``vera.runtime.heap._HostRoots`` — that roots intermediate WASM heap
pointers (``name_ptr``, ``map_ptr``, ``arr_ptr``) across the node's
children and the final node body alloc.  Without this rooting, an alloc that
triggers ``$gc_collect`` mid-walk reclaims those Python-held
pointers and a subsequent write into freed memory corrupts the
free list (concrete trap: ``Out-of-bounds memory access`` at
``0xfffffffd`` from inside ``$alloc``'s free-list traversal).
"""

from __future__ import annotations

from collections.abc import Callable
from typing import TYPE_CHECKING, Any

import wasmtime

if TYPE_CHECKING:
    # Forward reference: ``_ShadowGuard`` is defined inside
    # ``compile_to_wasm``'s closure in ``vera/codegen/api.py``.
    # Typing as a structural callable (``push(int) -> int``) keeps
    # this module free of an api->wasm import cycle.
    class _Guard:
        def push(self, ptr: int) -> int: ...


# Type aliases for host function callbacks
AllocFn = Callable[[wasmtime.Caller, int], int]
WriteI32Fn = Callable[[wasmtime.Caller, int, int], None]
AllocStringFn = Callable[[wasmtime.Caller, str], tuple[int, int]]
# #1676: map_alloc is ``_alloc_attrs``: an HtmlElement's attributes as a
# ``Map<String, String>`` the module's own ``map_from_arrays$ks_vs`` builds.
MapAllocFn = Callable[[wasmtime.Caller, dict[object, object]], int]
ReadI32Fn = Callable[[wasmtime.Caller, int], int]
ReadStringFn = Callable[[wasmtime.Caller, int, int], str]

# Tag constants matching ADT declaration order
_TAG_HTML_ELEMENT = 0
_TAG_HTML_TEXT = 1
_TAG_HTML_COMMENT = 2


def write_html(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    alloc_string: AllocStringFn,
    map_alloc: MapAllocFn,
    roots: Any,
    node: dict[str, Any],
) -> int:
    """Write a Python HTML node dict to WASM memory as an HtmlNode ADT.

    Returns the heap pointer to the allocated HtmlNode.

    *roots* is an open ``_HostRoots`` (``vera.runtime.heap``).  Each node
    roots its intermediates (name, map, children array, string) in it
    before any subsequent alloc that could trigger ``$gc_collect``, and
    releases them once the node is written, so the roots held at any moment
    are those of the elements on the path from the root to the node being
    written (#692).  They live in a heap block, not on the shadow stack, so
    a tree of any depth and width fits (#1502).

    The walk is a loop over an explicit stack of the open elements, not a
    recursion, so no depth ends it (#1502).  It allocates in the order the
    recursive walk did: an element's name, attributes and children array,
    then each child, then the element's body.

    The returned root pointer is NOT rooted: the caller (``host_html_parse``
    allocating the ``Result.Ok`` wrapper) roots it before the next alloc.
    """
    # An open element: [children, next index, name ptr, name len, map ptr,
    # children array ptr, roots mark].
    frames: list[list[Any]] = []
    current: dict[str, Any] = node
    while True:
        ptr = -1
        tag = current.get("tag", "text")
        if tag == "element":
            # HtmlElement(String, Map<String,String>, Array<HtmlNode>)
            mark = roots.mark()
            name_ptr, name_len = alloc_string(caller, current.get("name", ""))
            if name_ptr != 0:
                roots.push(name_ptr)
            # #1676: ``map_alloc`` (``_alloc_attrs``) builds the attributes
            # with the module's own map functions, in their order.
            map_dict: dict[object, object] = {
                str(k): str(v) for k, v in current.get("attrs", {}).items()}
            map_ptr = roots.push(map_alloc(caller, map_dict))
            children = current.get("children", [])
            arr_ptr = 0
            if children:
                arr_ptr = roots.push(alloc(caller, len(children) * 4))
            frames.append([children, 0, name_ptr, name_len, map_ptr, arr_ptr, mark])
        else:
            # HtmlComment(String) tag=2 or HtmlText(String) tag=1, String at
            # +4, total=16: the string is rooted across the body alloc.
            mark = roots.mark()
            s_ptr, s_len = alloc_string(caller, current.get("content", ""))
            if s_ptr != 0:
                roots.push(s_ptr)
            ptr = alloc(caller, 16)
            write_i32(caller, ptr, _TAG_HTML_COMMENT if tag == "comment" else _TAG_HTML_TEXT)
            write_i32(caller, ptr + 4, s_ptr)
            write_i32(caller, ptr + 8, s_len)
            roots.release(mark)
        # Store each finished node in its parent's rooted children array,
        # close each element whose last child it was, and find the next
        # child to write.
        while True:
            if ptr >= 0:
                if not frames:
                    return ptr
                frame = frames[-1]
                write_i32(caller, frame[5] + 4 * frame[1], ptr)
                frame[1] += 1
            children, i, name_ptr, name_len, map_ptr, arr_ptr, mark = frames[-1]
            if i < len(children):
                current = children[i]
                break
            frames.pop()
            # The HtmlElement body: tag=0, String(name) at +4, Map at +12,
            # Array at +16, total=24.  Its fields are rooted until it is
            # written.
            ptr = alloc(caller, 24)
            write_i32(caller, ptr, _TAG_HTML_ELEMENT)
            write_i32(caller, ptr + 4, name_ptr)
            write_i32(caller, ptr + 8, name_len)
            write_i32(caller, ptr + 12, map_ptr)
            write_i32(caller, ptr + 16, arr_ptr)
            write_i32(caller, ptr + 20, len(children))
            roots.release(mark)


def read_html(
    caller: wasmtime.Caller,
    ptr: int,
    read_i32: ReadI32Fn,
    read_string: ReadStringFn,
    decode_attrs: "Callable[[wasmtime.Caller, int], dict[Any, Any]]",
) -> dict[str, Any]:
    """Read an HtmlNode ADT from WASM memory back to a Python dict.

    Returns a dict with 'tag' key indicating the node type, and a 'ptr'
    key holding the node's own heap pointer, so a query can answer with
    the nodes the tree already holds (#1502).

    ``decode_attrs(caller, map_ptr)`` reads an HtmlElement's
    ``Map<String, String>`` attributes, in the map's order, through the
    module's ``map_keys$ks`` and ``map_values$vs`` exports (#1676).

    The walk is a loop over an explicit stack, not a recursion, so no
    depth ends it (#1502); it reads the nodes in document order, as the
    recursive walk did.
    """
    holder: list[Any] = [None]
    pending: list[tuple[int, list[Any], int]] = [(ptr, holder, 0)]
    while pending:
        node_ptr, container, place = pending.pop()
        container[place] = _read_html_node(
            caller, node_ptr, read_i32, read_string, decode_attrs, pending)
    result: dict[str, Any] = holder[0]
    return result


def _read_html_node(
    caller: wasmtime.Caller,
    ptr: int,
    read_i32: ReadI32Fn,
    read_string: ReadStringFn,
    decode_attrs: "Callable[[wasmtime.Caller, int], dict[Any, Any]]",
    pending: list[tuple[int, list[Any], int]],
) -> dict[str, Any]:
    """The node at *ptr*, an element's children added to *pending*, last
    first, to be read into its list."""
    tag = read_i32(caller, ptr)

    if tag == _TAG_HTML_ELEMENT:
        # String(name) at +4, Map at +12, Array at +16
        name_ptr = read_i32(caller, ptr + 4)
        name_len = read_i32(caller, ptr + 8)
        name = read_string(caller, name_ptr, name_len)
        # HtmlElement's i32 field at offset 12 is the attrs map (see
        # write_html).
        map_ptr = read_i32(caller, ptr + 12)
        arr_ptr = read_i32(caller, ptr + 16)
        arr_len = read_i32(caller, ptr + 20)

        # Decode attributes (Map<String, String>) in the map's order —
        # values are Python strings.
        attrs: dict[str, str] = {}
        for k, v in decode_attrs(caller, map_ptr).items():
            attrs[str(k)] = str(v)

        children: list[Any] = [None] * arr_len
        for i in range(arr_len - 1, -1, -1):
            pending.append((read_i32(caller, arr_ptr + i * 4), children, i))

        return {
            "tag": "element",
            "name": name,
            "attrs": attrs,
            "children": children,
            "ptr": ptr,
        }

    if tag == _TAG_HTML_COMMENT:
        s_ptr = read_i32(caller, ptr + 4)
        s_len = read_i32(caller, ptr + 8)
        content = read_string(caller, s_ptr, s_len)
        return {"tag": "comment", "content": content, "ptr": ptr}

    if tag == _TAG_HTML_TEXT:
        s_ptr = read_i32(caller, ptr + 4)
        s_len = read_i32(caller, ptr + 8)
        content = read_string(caller, s_ptr, s_len)
        return {"tag": "text", "content": content, "ptr": ptr}

    import warnings
    warnings.warn(
        f"read_html: unknown tag {tag} at pointer {ptr}; "
        "possible memory corruption or unsupported HtmlNode layout",
        RuntimeWarning,
        stacklevel=3,
    )
    return {"tag": "text", "content": "", "ptr": ptr}
