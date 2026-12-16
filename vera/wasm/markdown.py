"""WASM memory marshalling for MdInline / MdBlock ADTs.

Provides bidirectional conversion between Python Markdown dataclasses
(vera.markdown) and their WASM memory representations.  Used by the
host function bindings in vera.codegen.api.

Write direction (Python → WASM):
  write_md_inline(caller, alloc, write_i32, alloc_string, roots, inline) → ptr
  write_md_block(caller, alloc, write_i32, write_bytes, alloc_string,
                 roots, block) → ptr

Read direction (WASM → Python):
  read_md_block(caller, ptr) → MdBlock
  read_md_inline(caller, ptr) → MdInline

All layouts match the ConstructorLayout registrations in
vera/codegen/registration.py.

#692: ``roots`` is an open ``_HostRoots`` from ``vera.runtime.heap``,
which holds this walk's roots in a heap block the collector scans
(#1502).  Intermediate heap pointers (strings, child arrays) are pushed
onto it before any subsequent alloc that could trigger ``$gc_collect``,
and each node releases its own once its body is written, so the roots
held are those of the path to the node being written.
The convention applied throughout this module is **allocate
fields first, root them, allocate the body last** — that way
the body's own pointer is never held in a Python local
across another alloc, so the body never needs rooting.

The returned root pointer is NOT pushed — the caller is
responsible for rooting it before the next alloc.
"""

from __future__ import annotations

import struct
from collections.abc import Callable, Generator
from typing import Any

import wasmtime

from vera.markdown import (
    MdBlock,
    MdBlockQuote,
    MdCode,
    MdCodeBlock,
    MdDocument,
    MdEmph,
    MdHeading,
    MdImage,
    MdInline,
    MdLink,
    MdList,
    MdParagraph,
    MdStrong,
    MdTable,
    MdText,
    MdThematicBreak,
)
from vera.runtime.heap import _require_readable, _slice_and_decode
from vera.runtime import RuntimeInvariantError, runtime_item

# Type aliases for the helper functions passed from api.py
AllocFn = Callable[["wasmtime.Caller", int], int]
WriteI32Fn = Callable[["wasmtime.Caller", int, int], None]
WriteI64Fn = Callable[["wasmtime.Caller", int, int], None]
WriteBytesFn = Callable[["wasmtime.Caller", int, bytes], None]
AllocStringFn = Callable[["wasmtime.Caller", str], tuple[int, int]]


# The walks in both directions are written as generators run by one loop
# (:func:`_drive`), not as recursions, so no depth of tree ends them
# (#1502).  A node's generator does the node's own work and, for each node
# it holds, yields a request (``(_INLINE, node)`` or ``(_BLOCK, node)``);
# the loop starts that node's generator on top of an explicit stack of
# them and sends its result back when it finishes.  A node's array
# helpers are delegated to with ``yield from``, which nests generators
# only as deep as one node's own arrays, never as deep as the tree.  Each
# walk does its work in the order the recursive one did.

#: A request for the pointer (write) or value (read) of an ``MdInline``.
_INLINE = 0
#: A request for the pointer (write) or value (read) of an ``MdBlock``.
_BLOCK = 1

_Steps = Generator[tuple[int, Any], Any, Any]


def _drive(start: _Steps, step: Callable[[int, Any], _Steps]) -> Any:
    """Run *start*, and every generator its requests make through *step*,
    to its result."""
    stack: list[_Steps] = [start]
    sent: Any = None
    while True:
        try:
            kind, node = stack[-1].send(sent)
        except StopIteration as done:
            stack.pop()
            if not stack:
                return done.value
            sent = done.value
            continue
        stack.append(step(kind, node))
        sent = None


# =====================================================================
# Write direction: Python → WASM memory
# =====================================================================


def write_md_inline(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    alloc_string: AllocStringFn,
    roots: Any,
    inline: MdInline,
) -> int:
    """Allocate an MdInline ADT node in WASM memory.  Returns the heap pointer."""
    def step(kind: int, node: Any) -> _Steps:
        return _write_md_inline_steps(caller, alloc, write_i32, alloc_string, roots, node)
    result: int = _drive(step(_INLINE, inline), step)
    return result


def write_md_block(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    write_bytes: WriteBytesFn,
    alloc_string: AllocStringFn,
    roots: Any,
    block: MdBlock,
) -> int:
    """Allocate an MdBlock ADT node in WASM memory.  Returns the heap pointer.

    *roots* is an open ``_HostRoots`` (``vera.runtime.heap``); see the
    module docstring for the rooting discipline.
    """
    def step(kind: int, node: Any) -> _Steps:
        if kind == _INLINE:
            return _write_md_inline_steps(caller, alloc, write_i32, alloc_string, roots, node)
        return _write_md_block_steps(
            caller, alloc, write_i32, write_bytes, alloc_string, roots, node)
    result: int = _drive(step(_BLOCK, block), step)
    return result


def _write_md_inline_steps(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    alloc_string: AllocStringFn,
    roots: Any,
    inline: MdInline,
) -> _Steps:
    """Write one MdInline node; its children are requested.

    MdInline layouts (from registration.py):
      MdText(String)           tag=0  (4, i32_pair)  total=16
      MdCode(String)           tag=1  (4, i32_pair)  total=16
      MdEmph(Array<MdInline>)  tag=2  (4, i32_pair)  total=16
      MdStrong(Array<MdInline>)tag=3  (4, i32_pair)  total=16
      MdLink(Array, String)    tag=4  (4, i32_pair) (12, i32_pair)  total=24
      MdImage(String, String)  tag=5  (4, i32_pair) (12, i32_pair)  total=24

    #692: every branch allocates field contents first, roots them, then
    allocates the body last, so the body pointer is never held across
    another alloc; the node's roots are released once its body is written.
    """
    mark = roots.mark()

    if isinstance(inline, (MdText, MdCode)):
        tag = 0 if isinstance(inline, MdText) else 1
        s_ptr, s_len = alloc_string(
            caller, inline.text if isinstance(inline, MdText) else inline.code)
        if s_ptr != 0:
            roots.push(s_ptr)
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, tag)
        write_i32(caller, ptr + 4, s_ptr)
        write_i32(caller, ptr + 8, s_len)
        roots.release(mark)
        return ptr

    if isinstance(inline, (MdEmph, MdStrong)):
        # ``_write_inline_array`` roots its backing buffer.
        arr_ptr, arr_len = yield from _write_inline_array(caller, alloc, write_i32, roots, inline.children)
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, 2 if isinstance(inline, MdEmph) else 3)  # tag
        write_i32(caller, ptr + 4, arr_ptr)
        write_i32(caller, ptr + 8, arr_len)
        roots.release(mark)
        return ptr

    if isinstance(inline, MdLink):
        arr_ptr, arr_len = yield from _write_inline_array(caller, alloc, write_i32, roots, inline.children)
        # ``alloc_string`` does NOT root — root u_ptr explicitly before
        # the final body alloc.
        u_ptr, u_len = alloc_string(caller, inline.url)
        if u_ptr != 0:
            roots.push(u_ptr)
        ptr = alloc(caller, 24)
        write_i32(caller, ptr, 4)  # tag
        write_i32(caller, ptr + 4, arr_ptr)
        write_i32(caller, ptr + 8, arr_len)
        write_i32(caller, ptr + 12, u_ptr)
        write_i32(caller, ptr + 16, u_len)
        roots.release(mark)
        return ptr

    if isinstance(inline, MdImage):
        a_ptr, a_len = alloc_string(caller, inline.alt)
        if a_ptr != 0:
            roots.push(a_ptr)
        s_ptr, s_len = alloc_string(caller, inline.src)
        if s_ptr != 0:
            roots.push(s_ptr)
        ptr = alloc(caller, 24)
        write_i32(caller, ptr, 5)  # tag
        write_i32(caller, ptr + 4, a_ptr)
        write_i32(caller, ptr + 8, a_len)
        write_i32(caller, ptr + 12, s_ptr)
        write_i32(caller, ptr + 16, s_len)
        roots.release(mark)
        return ptr

    raise RuntimeInvariantError(f"Unknown MdInline type: {type(inline)}")  # pragma: no cover


def _write_md_block_steps(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    write_bytes: WriteBytesFn,
    alloc_string: AllocStringFn,
    roots: Any,
    block: MdBlock,
) -> _Steps:
    """Write one MdBlock node; the nodes it holds are requested.

    MdBlock layouts (from registration.py):
      MdParagraph(Array<MdInline>)        tag=0  (4, i32_pair)         total=16
      MdHeading(Nat, Array<MdInline>)     tag=1  (8, i64) (16, i32_pair) total=24
      MdCodeBlock(String, String)         tag=2  (4, i32_pair) (12, i32_pair) total=24
      MdBlockQuote(Array<MdBlock>)        tag=3  (4, i32_pair)         total=16
      MdList(Bool, Array<Array<MdBlock>>) tag=4  (4, i32) (8, i32_pair) total=16
      MdThematicBreak                     tag=5  ()                    total=8
      MdTable(Array<Array<Array<MdInline>>>)  tag=6  (4, i32_pair)     total=16
      MdDocument(Array<MdBlock>)          tag=7  (4, i32_pair)         total=16

    #692: fields-first-then-body convention as in ``_write_md_inline_steps``.
    """
    mark = roots.mark()

    if isinstance(block, MdParagraph):
        arr_ptr, arr_len = yield from _write_inline_array(caller, alloc, write_i32, roots, block.children)
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, 0)  # tag
        write_i32(caller, ptr + 4, arr_ptr)
        write_i32(caller, ptr + 8, arr_len)
        roots.release(mark)
        return ptr

    if isinstance(block, MdHeading):
        arr_ptr, arr_len = yield from _write_inline_array(caller, alloc, write_i32, roots, block.children)
        ptr = alloc(caller, 24)
        write_i32(caller, ptr, 1)  # tag
        # Nat at offset 8 as i64 (8-byte aligned)
        _write_i64(caller, write_bytes, ptr + 8, block.level)
        write_i32(caller, ptr + 16, arr_ptr)
        write_i32(caller, ptr + 20, arr_len)
        roots.release(mark)
        return ptr

    if isinstance(block, MdCodeBlock):
        l_ptr, l_len = alloc_string(caller, block.language)
        if l_ptr != 0:
            roots.push(l_ptr)
        c_ptr, c_len = alloc_string(caller, block.code)
        if c_ptr != 0:
            roots.push(c_ptr)
        ptr = alloc(caller, 24)
        write_i32(caller, ptr, 2)  # tag
        write_i32(caller, ptr + 4, l_ptr)
        write_i32(caller, ptr + 8, l_len)
        write_i32(caller, ptr + 12, c_ptr)
        write_i32(caller, ptr + 16, c_len)
        roots.release(mark)
        return ptr

    if isinstance(block, (MdBlockQuote, MdDocument)):
        arr_ptr, arr_len = yield from _write_block_array(caller, alloc, write_i32, roots, block.children)
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, 3 if isinstance(block, MdBlockQuote) else 7)  # tag
        write_i32(caller, ptr + 4, arr_ptr)
        write_i32(caller, ptr + 8, arr_len)
        roots.release(mark)
        return ptr

    if isinstance(block, MdList):
        # Array<Array<MdBlock>> — outer array of inner arrays.
        arr_ptr, arr_len = yield from _write_array_of_block_arrays(caller, alloc, write_i32, roots, block.items)
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, 4)  # tag
        write_i32(caller, ptr + 4, 1 if block.ordered else 0)  # Bool
        write_i32(caller, ptr + 8, arr_ptr)
        write_i32(caller, ptr + 12, arr_len)
        roots.release(mark)
        return ptr

    if isinstance(block, MdThematicBreak):
        ptr = alloc(caller, 8)
        write_i32(caller, ptr, 5)  # tag
        return ptr

    if isinstance(block, MdTable):
        # Array<Array<Array<MdInline>>> — rows of cells of inlines.
        arr_ptr, arr_len = yield from _write_table_data(caller, alloc, write_i32, roots, block.rows)
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, 6)  # tag
        write_i32(caller, ptr + 4, arr_ptr)
        write_i32(caller, ptr + 8, arr_len)
        roots.release(mark)
        return ptr

    raise RuntimeInvariantError(f"Unknown MdBlock type: {type(block)}")  # pragma: no cover


# -----------------------------------------------------------------
# Array writing helpers
# -----------------------------------------------------------------
#
# #692: each helper roots ``backing`` before requesting the nodes that go
# in it; the root stays until the node holding the array releases its
# roots, once its own body is written.  A node's pointer, sent back from
# its request, lands in the rooted backing before the next allocation.


def _write_i64(
    caller: wasmtime.Caller,
    write_bytes: WriteBytesFn,
    offset: int,
    value: int,
) -> None:
    """Write a little-endian i64 (unsigned) into WASM memory."""
    write_bytes(caller, offset, struct.pack("<Q", value & 0xFFFF_FFFF_FFFF_FFFF))


def _write_inline_array(
    caller: wasmtime.Caller, alloc: AllocFn, write_i32: WriteI32Fn, roots: Any,
    inlines: tuple[MdInline, ...],
) -> Generator[tuple[int, Any], Any, tuple[int, int]]:
    """Write Array<MdInline> — backing buffer of i32 element pointers."""
    count = len(inlines)
    if count == 0:
        return (0, 0)  # pragma: no cover
    backing = roots.push(alloc(caller, count * 4))
    for i, inline in enumerate(inlines):
        elem_ptr = yield (_INLINE, inline)
        write_i32(caller, backing + i * 4, elem_ptr)
    return (backing, count)


def _write_block_array(
    caller: wasmtime.Caller, alloc: AllocFn, write_i32: WriteI32Fn, roots: Any,
    blocks: tuple[MdBlock, ...],
) -> Generator[tuple[int, Any], Any, tuple[int, int]]:
    """Write Array<MdBlock> — backing buffer of i32 element pointers."""
    count = len(blocks)
    if count == 0:
        return (0, 0)  # pragma: no cover
    backing = roots.push(alloc(caller, count * 4))
    for i, block in enumerate(blocks):
        elem_ptr = yield (_BLOCK, block)
        write_i32(caller, backing + i * 4, elem_ptr)
    return (backing, count)


def _write_array_of_block_arrays(
    caller: wasmtime.Caller, alloc: AllocFn, write_i32: WriteI32Fn, roots: Any,
    items: tuple[tuple[MdBlock, ...], ...],
) -> Generator[tuple[int, Any], Any, tuple[int, int]]:
    """Write Array<Array<MdBlock>> — each inner array is an i32_pair."""
    count = len(items)
    if count == 0:
        return (0, 0)  # pragma: no cover
    # Each element is an i32_pair (ptr, len) = 8 bytes
    backing = roots.push(alloc(caller, count * 8))
    for i, item in enumerate(items):
        inner_ptr, inner_len = yield from _write_block_array(caller, alloc, write_i32, roots, item)
        write_i32(caller, backing + i * 8, inner_ptr)
        write_i32(caller, backing + i * 8 + 4, inner_len)
    return (backing, count)


def _write_table_data(
    caller: wasmtime.Caller, alloc: AllocFn, write_i32: WriteI32Fn, roots: Any,
    rows: tuple[tuple[tuple[MdInline, ...], ...], ...],
) -> Generator[tuple[int, Any], Any, tuple[int, int]]:
    """Write Array<Array<Array<MdInline>>> — table rows; the outer backing
    and each row's ``cell_backing`` are rooted."""
    row_count = len(rows)
    if row_count == 0:
        return (0, 0)  # pragma: no cover
    # Each row is an i32_pair (ptr to Array<Array<MdInline>>, len)
    backing = roots.push(alloc(caller, row_count * 8))
    for i, row in enumerate(rows):
        cell_count = len(row)
        if cell_count == 0:  # pragma: no cover
            write_i32(caller, backing + i * 8, 0)
            write_i32(caller, backing + i * 8 + 4, 0)
            continue
        # Each cell is an i32_pair (ptr to Array<MdInline>, len).
        cell_backing = roots.push(alloc(caller, cell_count * 8))
        for j, cell in enumerate(row):
            inline_ptr, inline_len = yield from _write_inline_array(caller, alloc, write_i32, roots, cell)
            write_i32(caller, cell_backing + j * 8, inline_ptr)
            write_i32(caller, cell_backing + j * 8 + 4, inline_len)
        write_i32(caller, backing + i * 8, cell_backing)
        write_i32(caller, backing + i * 8 + 4, cell_count)
    return (backing, row_count)


# =====================================================================
# Read direction: WASM memory → Python
# =====================================================================


def _read_i32(caller: wasmtime.Caller, offset: int) -> int:
    """Read a little-endian i32 from WASM memory.

    Bounds-checked through ``heap._require_readable`` (#1442).  This
    module's markdown-AST walkers follow pointers read out of the tree
    they are decoding (``_read_i32(caller, arr_ptr + i * 4)`` and
    friends), so an offset here is guest data, not an allocator's
    answer, and a raw ctypes slice would read the guard page.
    """
    memory = runtime_item(caller, "memory")
    assert isinstance(memory, wasmtime.Memory)  # noqa: S101
    _require_readable(memory, caller, offset, 4, "i32")
    buf = memory.data_ptr(caller)
    val: int = struct.unpack_from("<I", bytes(buf[offset:offset + 4]))[0]
    return val


def _read_i64(caller: wasmtime.Caller, offset: int) -> int:
    """Read a little-endian i64 from WASM memory.

    Bounds-checked through ``heap._require_readable`` (#1442), as
    :func:`_read_i32` above and for the same reason.
    """
    memory = runtime_item(caller, "memory")
    assert isinstance(memory, wasmtime.Memory)  # noqa: S101
    _require_readable(memory, caller, offset, 8, "i64")
    buf = memory.data_ptr(caller)
    val: int = struct.unpack_from("<Q", bytes(buf[offset:offset + 8]))[0]
    return val


def _read_string(caller: wasmtime.Caller, ptr: int, length: int) -> str:
    """Read a UTF-8 string from WASM memory.

    Delegates the slice-and-decode to
    ``vera.runtime.heap._slice_and_decode`` (#592), so ``errors="replace"``
    surfaces a corrupt String ``(ptr, len)`` pair from an upstream codegen bug
    as U+FFFD characters rather than a raw ``UnicodeDecodeError`` escaping
    through wasmtime's trampoline as a "python exception" cause (#589 -- the same
    single decode home as ``_read_wasm_string`` in ``vera/runtime/heap.py``).
    Invoked from the four Markdown host imports (``host_md_render`` /
    ``host_md_has_heading`` / ``host_md_extract_text`` /
    ``host_md_count_blocks``) which all decode user-supplied String arguments --
    exactly the same surface as ``IO.print``.

    Bounds-checked through ``heap._require_readable`` before the slice
    (#1442): ``(ptr, length)`` is guest data — the host imports receive it as
    i32 arguments and ``_read_string_pair`` reads it out of a guest-built
    AST — and ``_slice_and_decode`` bounds-checks nothing of its own, so a
    pair that leaves linear memory must be refused here, the way
    ``_read_wasm_string`` refuses it for ``IO.print``.
    """
    if length == 0:
        return ""  # pragma: no cover
    memory = runtime_item(caller, "memory")
    assert isinstance(memory, wasmtime.Memory)  # noqa: S101
    _require_readable(memory, caller, ptr, length, "string")
    return _slice_and_decode(memory, caller, ptr, length)


def _read_string_pair(caller: wasmtime.Caller, offset: int) -> str:
    """Read a String (i32_pair: ptr, len) from WASM memory."""
    ptr = _read_i32(caller, offset)
    length = _read_i32(caller, offset + 4)
    return _read_string(caller, ptr, length)


def _read_step(caller: wasmtime.Caller) -> Callable[[int, Any], _Steps]:
    def step(kind: int, ptr: Any) -> _Steps:
        if kind == _INLINE:
            return _read_md_inline_steps(caller, ptr)
        return _read_md_block_steps(caller, ptr)
    return step


def read_md_inline(caller: wasmtime.Caller, ptr: int) -> MdInline:
    """Read an MdInline ADT node from WASM memory."""
    step = _read_step(caller)
    result: MdInline = _drive(step(_INLINE, ptr), step)
    return result


def read_md_block(caller: wasmtime.Caller, ptr: int) -> MdBlock:
    """Read an MdBlock ADT node from WASM memory."""
    step = _read_step(caller)
    result: MdBlock = _drive(step(_BLOCK, ptr), step)
    return result


def _read_md_inline_steps(caller: wasmtime.Caller, ptr: int) -> _Steps:
    """Read one MdInline node; the inlines it holds are requested."""
    tag = _read_i32(caller, ptr)

    if tag == 0:  # MdText(String)
        text = _read_string_pair(caller, ptr + 4)
        return MdText(text)

    if tag == 1:  # MdCode(String)
        code = _read_string_pair(caller, ptr + 4)
        return MdCode(code)

    if tag == 2:  # MdEmph(Array<MdInline>)
        children = yield from _read_inline_array(caller, ptr + 4)
        return MdEmph(children)

    if tag == 3:  # MdStrong(Array<MdInline>)
        children = yield from _read_inline_array(caller, ptr + 4)
        return MdStrong(children)

    if tag == 4:  # MdLink(Array<MdInline>, String)
        children = yield from _read_inline_array(caller, ptr + 4)
        url = _read_string_pair(caller, ptr + 12)
        return MdLink(children, url)

    if tag == 5:  # MdImage(String, String)
        alt = _read_string_pair(caller, ptr + 4)
        src = _read_string_pair(caller, ptr + 12)
        return MdImage(alt, src)

    raise RuntimeInvariantError(f"Unknown MdInline tag: {tag}")  # pragma: no cover


def _read_md_block_steps(caller: wasmtime.Caller, ptr: int) -> _Steps:
    """Read one MdBlock node; the nodes it holds are requested."""
    tag = _read_i32(caller, ptr)

    if tag == 0:  # MdParagraph(Array<MdInline>)
        inlines_0 = yield from _read_inline_array(caller, ptr + 4)
        return MdParagraph(inlines_0)

    if tag == 1:  # MdHeading(Nat, Array<MdInline>)
        level = _read_i64(caller, ptr + 8)
        inlines_1 = yield from _read_inline_array(caller, ptr + 16)
        return MdHeading(level, inlines_1)

    if tag == 2:  # MdCodeBlock(String, String)
        language = _read_string_pair(caller, ptr + 4)
        code = _read_string_pair(caller, ptr + 12)
        return MdCodeBlock(language, code)

    if tag == 3:  # MdBlockQuote(Array<MdBlock>)
        blocks_3 = yield from _read_block_array(caller, ptr + 4)
        return MdBlockQuote(blocks_3)

    if tag == 4:  # MdList(Bool, Array<Array<MdBlock>>)
        ordered = _read_i32(caller, ptr + 4) != 0
        items = yield from _read_array_of_block_arrays(caller, ptr + 8)
        return MdList(ordered, items)

    if tag == 5:  # MdThematicBreak
        return MdThematicBreak()

    if tag == 6:  # MdTable(Array<Array<Array<MdInline>>>)
        rows = yield from _read_table_data(caller, ptr + 4)
        return MdTable(rows)

    if tag == 7:  # MdDocument(Array<MdBlock>)
        blocks_7 = yield from _read_block_array(caller, ptr + 4)
        return MdDocument(blocks_7)

    raise RuntimeInvariantError(f"Unknown MdBlock tag: {tag}")  # pragma: no cover


# -----------------------------------------------------------------
# Array reading helpers
# -----------------------------------------------------------------


def _read_inline_array(
    caller: wasmtime.Caller, offset: int,
) -> Generator[tuple[int, Any], Any, tuple[MdInline, ...]]:
    """Read Array<MdInline> from an i32_pair at the given offset."""
    arr_ptr = _read_i32(caller, offset)
    arr_len = _read_i32(caller, offset + 4)
    if arr_len == 0:
        return ()  # pragma: no cover
    result: list[MdInline] = []
    for i in range(arr_len):
        elem_ptr = _read_i32(caller, arr_ptr + i * 4)
        result.append((yield (_INLINE, elem_ptr)))
    return tuple(result)


def _read_block_array(
    caller: wasmtime.Caller, offset: int,
) -> Generator[tuple[int, Any], Any, tuple[MdBlock, ...]]:
    """Read Array<MdBlock> from an i32_pair at the given offset."""
    arr_ptr = _read_i32(caller, offset)
    arr_len = _read_i32(caller, offset + 4)
    if arr_len == 0:
        return ()  # pragma: no cover
    result: list[MdBlock] = []
    for i in range(arr_len):
        elem_ptr = _read_i32(caller, arr_ptr + i * 4)
        result.append((yield (_BLOCK, elem_ptr)))
    return tuple(result)


def _read_array_of_block_arrays(
    caller: wasmtime.Caller, offset: int,
) -> Generator[tuple[int, Any], Any, tuple[tuple[MdBlock, ...], ...]]:
    """Read Array<Array<MdBlock>> from an i32_pair at the given offset."""
    arr_ptr = _read_i32(caller, offset)
    arr_len = _read_i32(caller, offset + 4)
    if arr_len == 0:
        return ()  # pragma: no cover
    result: list[tuple[MdBlock, ...]] = []
    for i in range(arr_len):
        inner = yield from _read_block_array(caller, arr_ptr + i * 8)
        result.append(inner)
    return tuple(result)


def _read_table_data(
    caller: wasmtime.Caller, offset: int,
) -> Generator[tuple[int, Any], Any, tuple[tuple[tuple[MdInline, ...], ...], ...]]:
    """Read Array<Array<Array<MdInline>>> from an i32_pair."""
    arr_ptr = _read_i32(caller, offset)
    arr_len = _read_i32(caller, offset + 4)
    if arr_len == 0:
        return ()  # pragma: no cover
    rows: list[tuple[tuple[MdInline, ...], ...]] = []
    for i in range(arr_len):
        cell_ptr = _read_i32(caller, arr_ptr + i * 8)
        cell_len = _read_i32(caller, arr_ptr + i * 8 + 4)
        cells: list[tuple[MdInline, ...]] = []
        for j in range(cell_len):
            inline_arr = yield from _read_inline_array(caller, cell_ptr + j * 8)
            cells.append(inline_arr)
        rows.append(tuple(cells))
    return tuple(rows)
