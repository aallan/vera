"""Mixin for WAT module assembly.

Assembles the final WAT module text from compiled functions, imports,
memory, data sections, and closure infrastructure.
"""

from __future__ import annotations

import json
import re

from vera.heap_layout import (
    ALLOC_REQUEST_LIMIT,
    EXTEND_GROWTH,
    EXTEND_TRAILER,
    HANDLE_MASK,
    HANDLE_TAG,
    HEADER_EXTENDABLE,
    HEADER_LOW_BITS,
    HEADER_SIZE_UNIT,
    HEAP_CEILING,
)
from vera.builtins import (
    HOST_BYTE_FAILURE,
    HOST_BYTE_RESULT,
    HOST_FAMILIES,
    Gate,
    declaration_lines,
    family_rows,
    host_import,
)
from vera.codegen.function_table import FunctionTable
from vera.envflags import flag_enabled
from vera.binding import symbol
from vera.prelude import HOST_CALLED
from vera.runtime import UNEXPORTED_SECTION, runtime_export
from vera.monomorphize import mangle_type_name
from vera.skip import CodegenInvariantError
from vera.trap_registry import signal_instructions
from vera.wasm import helpers as wasm_helpers
from vera.wasm.helpers import (
    MAX_INLINE_I32_VALUE,
    WORK_COUNTERS,
    gc_shadow_push,
    work_count,
    work_counters_enabled,
)

# The fixed regions between the data section and the GC heap are the shadow
# stack's first chunk (`GC_STACK_CHUNK` in `vera/wasm/helpers.py`, #1719),
# the worklist and, with host-backed values, the wrapper table's first home.
# Named because the #1255 heap-start invariant argues FROM them: they are
# compile-time constants, so `$gc_heap_start` clears the inline i32 scalar
# range whatever the data section holds — the guard below is what turns
# that argument into something a layout change cannot silently invalidate.

# The GC mark phase's worklist.  Its size bounds the collector's memory,
# not the heap it can mark (#1510): a push that finds it full is dropped
# and the object being scanned recorded as dirty, and once the worklist
# empties the dirty objects are scanned again, so marking completes for any
# heap (`_emit_gc_collect`).  A root the seed finds no room for is marked
# and recorded the same way (#1719), so the worklist need not hold the
# shadow stack, which has no bound of its own.
GC_WORKLIST_SIZE = 65536  # 64 KiB worklist (16 384 entries)
# #573: the wrapper table — 16 bytes per entry (header / kind / handle /
# reserved).  The layout's region holds its first 4 096 entries; #1719:
# when a collection leaves the table more than half full it moves to a heap
# block twice its size, so its capacity is bounded by the heap alone
# (`_emit_register_wrapper`).
GC_WRAPTABLE_SIZE = 65536
GC_WRAPTABLE_ENTRY_SIZE = 16

#: The WebAssembly page: the unit a memory's size is declared and grown in.
WASM_PAGE_SIZE = 65536


def initial_pages(layout_end: int) -> int:
    """The pages a module's memory declares at start, for a layout whose
    fixed regions end at *layout_end* (#2008).

    Everything the layout places below the heap is written or read before
    the allocator first grows memory: the data segments at instantiation,
    the shadow stack from the first pointer a function roots, the worklist
    at the first collection.  So the declaration holds all of it, at least
    one page; the heap above grows on demand (`$alloc`).
    """
    return max(1, -(-layout_end // WASM_PAGE_SIZE))


def heap_trap(indent: str) -> str:
    """The allocator's heap-exhaustion trap as WAT text, at *indent* (#1479).

    ``$alloc`` and ``$gc_collect`` are runtime functions, emitted once per
    module and belonging to no source site, so they render the signal
    directly rather than through ``WasmContext._emit_trap``; the import is
    declared whenever they are (``_needs_alloc``)."""
    return "".join(
        f"{indent}{instr}\n" for instr in signal_instructions("heap_exhausted"))


#: The one place the size of a result is computed (#1502): ``$alloc_n(count,
#: size)`` allocates ``count`` elements of ``size`` bytes each.  ``count`` is
#: an i64 (a length, or a sum of lengths widened before it was added), and
#: the product is formed in 64 bits, where it cannot wrap: a count below
#: 2^31 times a size below 2^32 is below 2^63.  A request of
#: ``ALLOC_REQUEST_LIMIT`` bytes or more is handed to ``$alloc`` as exactly
#: that limit, which ``$alloc`` refuses as ``heap_exhausted`` (its bit-31
#: test), so the refusal is the allocator's own and is raised in one place.
#: A built-in that sized its result in 32 bits reduced it modulo 2^32, was
#: handed a block smaller than the elements it then wrote, and wrote past it
#: until memory ended.  A zero ``size`` asks for nothing, whatever the count.
_ALLOC_N = (
    "  (func $alloc_n (param $count i64) (param $size i32) (result i32)\n"
    "    (local $req i64)\n"
    "    local.get $count\n"
    f"    i64.const {ALLOC_REQUEST_LIMIT:#x}\n"
    "    i64.lt_u\n"
    "    if (result i64)\n"
    "      local.get $count\n"
    "      local.get $size\n"
    "      i64.extend_i32_u\n"
    "      i64.mul\n"
    "    else\n"
    "      ;; count >= 2^31: no request below the limit unless size is 0\n"
    "      local.get $size\n"
    "      i32.eqz\n"
    "      if (result i64)\n"
    "        i64.const 0\n"
    "      else\n"
    f"        i64.const {ALLOC_REQUEST_LIMIT:#x}\n"
    "      end\n"
    "    end\n"
    "    local.tee $req\n"
    f"    i64.const {ALLOC_REQUEST_LIMIT:#x}\n"
    "    i64.lt_u\n"
    "    if (result i32)\n"
    "      local.get $req\n"
    "      i32.wrap_i64\n"
    "    else\n"
    f"      i32.const {ALLOC_REQUEST_LIMIT:#x}\n"
    "    end\n"
    "    return_call $alloc\n"
    "  )\n"
)


def _wat_lines(indent: str, *lines: str) -> str:
    return "".join(f"{indent}{line}\n" for line in lines)


#: A header's payload size, from the header on the stack (spec §12.5.2):
#: every reader of a size takes it this one way, past the mark and the
#: extendable flag (`vera.heap_layout`).
def header_size(indent: str) -> str:
    return _wat_lines(indent, f"i32.const {~HEADER_LOW_BITS}", "i32.and",
                      "i32.const 1", "i32.shr_u")


#: The header of a block handed out for a request of the size on the stack:
#: the size rounded up to a word, shifted past the mark (unmarked) and the
#: flag (clear).  `$alloc` and `$alloc_take` write it.
_HEADER_OF_SIZE = _wat_lines(
    "    ", f"i32.const {HEADER_SIZE_UNIT - 1}", "i32.add", "i32.const 1",
    "i32.shl", f"i32.const {~HEADER_LOW_BITS}", "i32.and")


def _scan_extent(indent: str) -> str:
    """The mark scan's extent of the object at ``$obj_ptr``, given its
    ``$header`` and its payload size in ``$obj_size``: an extendable block
    is scanned over the words wholly inside its used length, which no
    value's bytes pass, so no byte of its spare capacity or of the
    used-length word itself is read as part of a pointer
    (`vera.heap_layout`).  The used length rounded down to a word drops
    only a word that ends past it, which holds no pointer a value holds:
    a value's pointer is a whole word at a word offset, below its length.
    The drain and the rescan both take the extent from here."""
    return _wat_lines(
        indent,
        "local.get $header", f"i32.const {HEADER_EXTENDABLE}", "i32.and",
        "if",
        "  local.get $obj_ptr", "  local.get $obj_size", "  i32.add",
        f"  i32.const {EXTEND_TRAILER}", "  i32.sub", "  i32.load",
        f"  i32.const {-HEADER_SIZE_UNIT}", "  i32.and",
        "  local.set $obj_size",
        "end")


def _copy() -> str:
    """``$copy(dst, src, n)``: the module's one byte copy.  Every built-in,
    and every runtime function, copies every run of bytes it copies
    unchanged through it (``vera.wasm.helpers.copy_bytes``), so the
    ``copied_bytes`` work counter, added to here, counts them all; a
    built-in that transforms bytes as it writes them (a reversal, a case
    change, an encoding, an escape) writes them itself."""
    return (
        "  (func $copy (param $dst i32) (param $src i32) (param $n i32)\n"
        + work_count("copied_bytes", ["local.get $n"], "    ")
        + "    local.get $dst\n"
        "    local.get $src\n"
        "    local.get $n\n"
        "    memory.copy\n"
        "  )"
    )


#: The bytes `$extend` refuses: a value that long has no block, its
#: capacity rounded up to a word with the used length beside it.
_EXTEND_LIMIT = ALLOC_REQUEST_LIMIT - 2 * HEADER_SIZE_UNIT

#: What `$extend` adds to a capacity for the span of the block `$alloc`
#: bumps for it, before the span's alignment to 8: the used length and
#: the header, and 7 to round up (``align_up(capacity + 4 + 4, 8)``, as
#: every walk steps).
#: `$extend` computes the grown capacity and its span in an i32, for any
#: value below `_EXTEND_LIMIT` bytes, and neither wraps
#: (`tests/test_extend_in_place_1731.py` holds the bound).
_SPAN_OVER_CAPACITY = EXTEND_TRAILER + 4 + 7


def _emit_extend() -> str:
    """``$extend(p, n, k) -> q``: the one way a built-in extends a value.

    *p* and *n* are a value's address and its length in bytes; *k* is the
    bytes to follow them.  The result *q* is a block whose first *n* bytes
    are the value's and whose used length is ``n + k``; the caller writes
    the *k* bytes at ``q + n`` before it allocates again.  The caller has
    rooted *p* (and whatever it copies after), as it would around a
    ``$alloc``.

    In place, ``q`` is *p*: when *p* is an extendable block's address, its
    used length is *n* and its capacity holds ``n + k``.  No other value
    can see that write.  A value is an address and a length, and the
    address of one held in the heap is its block's (the collector keeps a
    block alive through its address alone, so no built-in returns an
    address inside a block).  So every value whose address is *p* reads
    the bytes below its own length; `$extend` is the only code that makes
    one longer than the block's values before it, and it sets the used
    length to that length.  The used length is therefore the longest any
    value of *p* holds, the write lands at or past it, below the capacity,
    on bytes no value reads, and any other holder of a value of length *n*
    (the same value kept twice, an older version, one a closure, a data
    structure or a host holds) now finds the used length longer than its
    own, so extending it copies.

    Otherwise *q* is a new extendable block: exactly ``n + k`` bytes, or
    EXTEND_GROWTH times that when *p* was the newest value of an
    extendable block that is full (the next extension of the result is
    then in place) and the grown block, bumped from ``$heap_ptr``, would
    end below the heap's ceiling, the bound ``$alloc_with`` holds every
    bump to (spec §12.5.2).  So the grown request never passes the
    ceiling where the exact one would not, and the capacity is the exact
    one wherever the grown one does not fit (near the request limit among
    them).  The block comes from ``$alloc``, which keeps the mark
    bitmap's room for it (``$gc_heap_need``); ``$extend`` never moves
    ``$heap_ptr`` or grows memory itself.  Under a memory limit the host
    sets, the grown block can need a growth the limit refuses where the
    exact one would not: ``$alloc`` then traps ``heap_exhausted`` after its
    collection, which the cap contract allows (spec §12.5.4).  An empty
    value names no block, so it is always copied.
    """
    size = header_size("          ")
    word = _wat_lines("    ", f"i32.const {HEADER_SIZE_UNIT - 1}", "i32.add",
                      f"i32.const {-HEADER_SIZE_UNIT}", "i32.and")
    return (
        "  (func $extend (param $p i32) (param $n i32) (param $k i32)"
        " (result i32)\n"
        "    (local $tot i32) (local $h i32) (local $cap i32)"
        " (local $grow i32) (local $q i32)\n"
        "    local.get $n\n"
        "    local.get $k\n"
        "    i32.add\n"
        "    local.set $tot\n"
        "    local.get $n\n"
        "    if\n"
        "      local.get $p\n"
        "      global.get $gc_heap_start\n"
        "      i32.ge_u\n"
        "      local.get $p\n"
        "      global.get $heap_ptr\n"
        "      i32.lt_u\n"
        "      i32.and\n"
        "      if\n"
        "        local.get $p\n"
        "        i32.const 4\n"
        "        i32.sub\n"
        "        i32.load\n"
        "        local.tee $h\n"
        f"        i32.const {HEADER_EXTENDABLE}\n"
        "        i32.and\n"
        "        if\n"
        "          local.get $h\n"
        + size
        + f"          i32.const {EXTEND_TRAILER}\n"
        "          i32.sub\n"
        "          local.set $cap\n"
        "          ;; The newest value of its block: n is its used length\n"
        "          local.get $p\n"
        "          local.get $cap\n"
        "          i32.add\n"
        "          i32.load\n"
        "          local.get $n\n"
        "          i32.eq\n"
        "          if\n"
        "            local.get $tot\n"
        "            local.get $cap\n"
        "            i32.le_u\n"
        "            if\n"
        "              local.get $p\n"
        "              local.get $cap\n"
        "              i32.add\n"
        "              local.get $tot\n"
        "              i32.store\n"
        "              local.get $p\n"
        "              return\n"
        "            end\n"
        "            i32.const 1\n"
        "            local.set $grow\n"
        "          end\n"
        "        end\n"
        "      end\n"
        "    end\n"
        "    ;; A copy, into a new extendable block\n"
        "    local.get $tot\n"
        f"    i32.const {_EXTEND_LIMIT:#x}\n"
        "    i32.ge_u\n"
        "    if\n"
        + heap_trap("      ")
        + "    end\n"
        "    ;; Its capacity, a whole number of words: the bytes times\n"
        "    ;; the growth when the value was the newest of a full block\n"
        "    ;; and the grown block, bumped from $heap_ptr, ends below\n"
        "    ;; the heap's ceiling (the bound $alloc holds every bump\n"
        "    ;; to), else the bytes\n"
        "    local.get $tot\n"
        f"    i32.const {EXTEND_GROWTH}\n"
        "    i32.mul\n"
        + word
        + "    local.tee $cap\n"
        "    local.get $tot\n"
        + word
        + "    local.get $grow\n"
        "    local.get $cap\n"
        f"    i32.const {_SPAN_OVER_CAPACITY}\n"
        "    i32.add\n"
        "    i32.const -8\n"
        "    i32.and\n"
        f"    i32.const {HEAP_CEILING:#x}\n"
        "    global.get $heap_ptr\n"
        "    i32.sub\n"
        "    i32.lt_u\n"
        "    i32.and\n"
        "    select\n"
        "    local.tee $cap\n"
        "    ;; The block's size, through $alloc_n as every result's is\n"
        "    ;; (#1502); here it is below 2^31 and exact either way\n"
        "    i64.extend_i32_u\n"
        f"    i64.const {EXTEND_TRAILER}\n"
        "    i64.add\n"
        "    i32.const 1\n"
        "    call $alloc_n\n"
        "    local.tee $q\n"
        "    local.get $cap\n"
        "    i32.add\n"
        "    local.get $tot\n"
        "    i32.store\n"
        "    local.get $q\n"
        "    i32.const 4\n"
        "    i32.sub\n"
        "    local.get $q\n"
        "    i32.const 4\n"
        "    i32.sub\n"
        "    i32.load\n"
        f"    i32.const {HEADER_EXTENDABLE}\n"
        "    i32.or\n"
        "    i32.store\n"
        "    local.get $q\n"
        "    local.get $p\n"
        "    local.get $n\n"
        "    call $copy\n"
        "    local.get $q\n"
        "  )"
    )


#: The bytes past a block's first word from which `_CLEAR_SPAN` clears them
#: with ``memory.fill`` and not eight at a time.
_CLEAR_BY_FILL = 128

#: `$alloc_with`'s one exit: the block at ``$ptr``, reused or bumped, whose
#: span is ``$total`` bytes from its header, cleared past the header, the
#: slack included, and returned.  The promise (spec §12.5.2) is that a block
#: is handed out zero, whoever wrote there before: an earlier block, or
#: whatever uses the memory above ``$heap_ptr`` between allocations (the
#: collector's bitmap, the walk of ``$dec_size_<T>``).  So a word a builder
#: leaves unwritten (a constructor's or a closure's alignment gap, the slack)
#: never holds an old address, which the conservative scan would follow, and
#: no other code clears for the allocator.  A block ``$extend`` grows in
#: place was handed out once, and its spare capacity is never read.  The
#: first word is 4 past an 8-aligned address, so the ``$total - 8`` bytes
#: after it start 8-aligned.
_CLEAR_SPAN = f"""\
    local.get $ptr
    i32.const 0
    i32.store
    local.get $total
    i32.const 8
    i32.sub
    local.tee $total
    if
      local.get $total
      i32.const {_CLEAR_BY_FILL}
      i32.ge_u
      if
        local.get $ptr
        local.get $total
        return_call $alloc_clear_long
      end
      loop $clear
        local.get $ptr
        local.get $total
        i32.const 8
        i32.sub
        local.tee $total
        i32.add
        i64.const 0
        i64.store offset=4
        local.get $total
        br_if $clear
      end
    end
    local.get $ptr
"""

#: `_CLEAR_SPAN`'s end for a long block: ``$n`` bytes past the first word.
#: Tail-called, so the short blocks' path keeps nothing across a call.
_ALLOC_CLEAR_LONG = """\
  (func $alloc_clear_long (param $ptr i32) (param $n i32) (result i32)
    local.get $ptr
    i32.const 4
    i32.add
    i32.const 0
    local.get $n
    memory.fill
    local.get $ptr
  )
"""

#: `$alloc_with`'s reuse of the free block at ``$node`` (payload ``$node_size``
#: bytes, ``$prev`` the node before it on the free list, 0 when it is the
#: head) for a request of ``$size`` bytes (#2016).  A block occupies
#: ``align_up(size + 4, 8)`` bytes from its header, so the free block's
#: span and the request's are multiples of 8 and differ by a multiple of 8.
#: The header says ``$size`` rounded up to a word (the span is the same;
#: no load of the mark scan starts at or past the request's end, though
#: the last word it loads
#: can take up to 3 bytes of alignment slack past it, as for a bump
#: allocation: `_emit_gc_scan`).  When the spans differ, the request
#: keeps the front and the rest becomes a block of its own: a header whose
#: payload is the rest less its 4-byte header, so the heap stays a chain of
#: blocks from ``$gc_heap_start`` to ``$heap_ptr`` that the collector's
#: walks step through, and the rest takes the node's place on the free list
#: (its payload's first word is the link), so Phase 1b finds it and
#: ``$gc_is_base`` refuses it.  The smallest rest is 8 bytes: a header and
#: the link.  So a reused block is never more than the 7 bytes of
#: alignment slack longer than the request, as a bump allocation is; before
#: this the whole block went to the request, and a small value kept alive
#: held every byte of the larger block it was given.
#:
#: The invariant every reader of a FREE block's header relies on: it states
#: the block's whole payload, its span less the 4-byte header.  The two
#: places a free block is made keep it: the sweep writes each free run's
#: header as the run's payload (a lone freed block's too, whose object may
#: have asked for up to 7 bytes less than its span), and the rest here is
#: written as ``rest - 4``.  So ``$alloc``'s fit test, ``node_size >=
#: size``, holds exactly when the request's span fits the block's: a block
#: whose object asked for 9 bytes is reused by a request for 12, both spans
#: being 16.  A block handed OUT has the opposite header, the size its
#: request asked for rounded up to a word, so no load of the mark scan
#: starts past the request.
#:
#: Where a walk starts: ``$gc_fl_prev``, the node before the block the last
#: walk took (the rest, or the taken block's successor, follows it now) or
#: the last node the last walk passed when it found nothing (0: the head).
#: The sweep resets it to 0.  Between two sweeps the walks therefore pass
#: each free block at most once, and allocating costs the list's length
#: plus a step an allocation, not the list's length an allocation: a first
#: fit from the head over an address-ordered list of split-off rests
#: visited about 4,700 blocks an allocation on #1676's 100,000-insert fold.
#: A walk that finds nothing has skipped the blocks from the head to where
#: it started, so when the bump would also run past memory ``$alloc``
#: searches those before it collects or grows memory: one more pass of the
#: list each time memory runs out (a block found there moves the start
#: back, and the walks after it pass the blocks beyond it again).
#: Nothing else unlinks a node, so ``$gc_fl_prev`` is always 0 or a node on
#: the list.
_ALLOC_TAKE = """\
  (func $alloc_take (param $prev i32) (param $node i32) (param $node_size i32)
      (param $size i32) (result i32)
    (local $next i32) (local $total i32) (local $rest i32)
    local.get $node
    i32.load
    local.set $next
    ;; total = align_up(size + 4, 8); rest = align_up(node_size + 4, 8) - total
    local.get $size
    i32.const 11
    i32.add
    i32.const -8
    i32.and
    local.set $total
    local.get $node_size
    i32.const 11
    i32.add
    i32.const -8
    i32.and
    local.get $total
    i32.sub
    local.tee $rest
    if
      ;; The rest's header: payload rest - 4, unmarked
      local.get $node
      local.get $total
      i32.add
      i32.const 4
      i32.sub
      local.get $rest
      i32.const 4
      i32.sub
      i32.const 1
      i32.shl
      i32.store
      ;; It links to the node's successor and replaces the node
      local.get $node
      local.get $total
      i32.add
      local.get $next
      i32.store
      local.get $node
      local.get $total
      i32.add
      local.set $next
    end
    ;; The next walk starts here: after prev, at the rest or next
    local.get $prev
    global.set $gc_fl_prev
    ;; Unlink: prev.next (or the head) = next
    local.get $prev
    i32.eqz
    if
      local.get $next
      global.set $gc_free_head
    else
      local.get $prev
      local.get $next
      i32.store
    end
    ;; The header: the size asked for, the mark clear.  Its span is the
    ;; block's either way, and no load of the mark scan starts past it.
    local.get $node
    i32.const 4
    i32.sub
    local.get $size
""" + _HEADER_OF_SIZE + """\
    i32.store
    local.get $node
  )"""

#: The growth rule's fraction (spec §12.5.4, Memory growth): after a
#: collection ``$alloc`` runs, the heap's free space is at least
#: ``NUM / DEN`` of the bytes that survived it.  One, chosen by counting:
#: on JSON documents of 1 and 10 MB parsed and written back, the
#: collector walked and marked 19 to 30 bytes per allocated byte with a
#: half (free space left in holes too small for the next request brings
#: the next collection early), 7.5 to 9 with three quarters, and 4.2 to
#: 5.5 with one, against 24 to 39 with growth by the request alone; one
#: costs 13 to 40% more memory than that.
GC_FREE_FRACTION = (1, 1)


#: ``$gc_heap_need(top)``: where memory must end for a heap that ends at
#: *top*: *top* plus the mark bitmap's room for that heap, a bit for each
#: 8-byte granule from ``$gc_heap_start`` to *top*, rounded up to a byte
#: (spec §12.5.4, A collection allocates no memory).  The one place the
#: bitmap's size is computed: ``$gc_collect`` sizes the bitmap it builds by
#: it, and ``$alloc_with``'s trigger, its growth by the request and the
#: growth rule reserve the room by it.  In 64 bits, so no sum wraps; *top*
#: is never below ``$gc_heap_start``.
_GC_HEAP_NEED = """\
  (func $gc_heap_need (param $top i64) (result i64)
    local.get $top
    local.get $top
    global.get $gc_heap_start
    i64.extend_i32_u
    i64.sub
    i64.const 63
    i64.add
    i64.const 6
    i64.shr_u
    i64.add
  )"""

#: ``$gc_grow_to(end) -> i32``: grows memory by the fewest pages that make
#: it end at or past *end*, and returns what ``memory.grow`` returns (-1:
#: the host refused), or 0 when memory already reaches *end*.  The one
#: ``memory.grow`` of the allocator: its growth by a request and the
#: growth rule's both call it.  *end* is below 2^33 (a heap below 2^32
#: and its bitmap's room), so the page count is below 2^17.
_GC_GROW_TO = """\
  (func $gc_grow_to (param $end i64) (result i32)
    (local $have i64)
    memory.size
    i64.extend_i32_u
    i64.const 16
    i64.shl
    local.set $have
    local.get $end
    local.get $have
    i64.le_u
    if
      i32.const 0
      return
    end
    ;; pages = ceil((end - have) / 65536)
    local.get $end
    local.get $have
    i64.sub
    i64.const 65535
    i64.add
    i64.const 16
    i64.shr_u
    i32.wrap_i64
    memory.grow
  )"""


def _gc_grow_heap() -> str:
    """``$gc_grow_heap``: the growth rule, run after the collection
    ``$alloc_with`` runs when memory runs out (spec §12.5.4).

    The heap's usable end it wants is ``$gc_heap_start`` plus the
    surviving bytes ``$gc_live`` plus ``GC_FREE_FRACTION`` of them,
    rounded up, and at most ``HEAP_CEILING``; memory grows to that end
    plus the mark bitmap's room for a heap that ends there
    (``$gc_heap_need``, ``$gc_grow_to``).  In 64 bits, so no sum wraps.  A
    growth the host refuses (a memory cap) is dropped: ``$alloc_with``
    then goes on as it would without the rule, growing by what its
    request lacks, and only a refusal of that traps ``heap_exhausted``.
    Never called by the shadow stack's push, which does not collect."""
    num, den = GC_FREE_FRACTION
    if num < 0 or den < 1:
        # The `i64.div_u` below is registered as safe on a nonzero
        # denominator (trap_registry.SAFE_NATIVE_SITES).
        raise CodegenInvariantError(f"GC_FREE_FRACTION {num}/{den}")
    return (
        "  (func $gc_grow_heap\n"
        "    (local $want i64)\n"
        "    ;; want = heap_start + live + ceil(live * NUM / DEN)\n"
        "    global.get $gc_heap_start\n"
        "    i64.extend_i32_u\n"
        "    global.get $gc_live\n"
        "    i64.extend_i32_u\n"
        "    i64.add\n"
        "    global.get $gc_live\n"
        "    i64.extend_i32_u\n"
        f"    i64.const {num}\n"
        "    i64.mul\n"
        f"    i64.const {den - 1}\n"
        "    i64.add\n"
        f"    i64.const {den}\n"
        "    i64.div_u\n"
        "    i64.add\n"
        "    local.tee $want\n"
        "    ;; never past the heap ceiling\n"
        f"    i64.const {HEAP_CEILING:#x}\n"
        "    i64.gt_u\n"
        "    if\n"
        f"      i64.const {HEAP_CEILING:#x}\n"
        "      local.set $want\n"
        "    end\n"
        "    ;; memory to that end and the bitmap's room; a refusal is dropped\n"
        "    local.get $want\n"
        "    call $gc_heap_need\n"
        "    call $gc_grow_to\n"
        "    drop\n"
        "  )"
    )


# #1433: the two ways a module BINDS a function identifier — a definition,
# `(func $name ...)` opening its line, and a function import,
# `(import "m" "f" (func $name ...))`.  Both are in the one function index
# space, so any two binding one name is wasm-tools' `duplicate func
# identifier`.  An export `(export "x" (func $name))`, an `elem` segment's
# `func $a $b` and a `call $name` REFERENCE an identifier and bind none.
_WAT_FUNC_DEF_RE = re.compile(r"^[ \t]*\(func \$([^\s()]+)", re.MULTILINE)
_WAT_FUNC_IMPORT_RE = re.compile(
    r'^[ \t]*\(import "[^"]*" "[^"]*" \(func \$([^\s()]+)', re.MULTILINE,
)


# What a module's text holds that is not its code: a string (a data segment,
# an import or export name, a custom section) and a comment, each matched
# whole.  Any of them may hold the program's own text, which can spell an
# instruction or a name of the runtime's.  A block comment is read to its
# first `;)`: the compiler nests none.
_WAT_NOT_CODE = r'"(?:[^"\\]|\\.)*"|;;[^\n]*|\(;.*?;\)'
_WAT_NOT_CODE_RE = re.compile(_WAT_NOT_CODE, re.DOTALL)


def names_in_code(wat: str, name: str) -> bool:
    """Whether the code of *wat* holds the identifier ``$name``: one a
    string or a comment holds is text (#2112)."""
    return _code_holds(wat, rf"(?<![^\s()])\${re.escape(name)}", name)


def calls_function(wat: str, name: str) -> bool:
    """Whether the code of *wat* calls ``$name``, as `names_in_code` reads
    it."""
    return _code_holds(wat, rf"call \${re.escape(name)}", name)


def _code_holds(wat: str, pattern: str, name: str) -> bool:
    # Most text spells the name nowhere, and is not read token by token.
    return f"${name}" in wat and re.search(
        pattern + r"(?![^\s()])",
        _WAT_NOT_CODE_RE.sub(" ", wat)) is not None


# #1900: a module's text, read token by token.  What is not code and an
# identifier are each consumed whole, so text inside them that looks like an
# instruction is never read as one; only what is left can match `instr`.
_WAT_MEMORY_SCAN_RE = re.compile(
    _WAT_NOT_CODE +
    r"|\$[^\s()]+"
    r"|(?P<instr>(?<![\w.])(?:"
    r"(?:i32|i64|f32|f64|v128)\.(?:load|store)\w*"
    r"|memory\.(?:size|grow|copy|fill|init)"
    r"|data\.drop"
    r")(?![\w.]))",
    re.DOTALL,
)


def holds_memory_instruction(wat: str) -> bool:
    """Whether *wat* holds an instruction that reads or writes linear memory.

    A load, a store and the `memory.*` instructions name memory 0
    implicitly, so assembly resolves no name for them and a module that
    holds one without declaring memory assembles and does not validate
    (#1900).  The module's memory is therefore derived from these
    instructions, the text that states the need, where it is assembled.
    """
    return any(m.group("instr") for m in _WAT_MEMORY_SCAN_RE.finditer(wat))


class AssemblyMixin:
    """Methods for assembling the WAT module."""

    def _declare_host_imports(self, parts: list[str]) -> None:
        """Declare the host imports the module calls, from the registry.

        ``_host_imports_used`` holds the import name of every call the
        module's emitted code makes, each emitter's, so a call
        code generation never emits declares nothing and raises no flag.
        A family the module calls by name declares its rows among them.
        The wrap table's helpers and the two signals are declared by flag.

        Every flag an import in use sets is set before anything is declared:
        the wrap table's helpers come before the fused-async imports,
        whose use declares them too.
        """
        named: dict[str, list[str]] = {}
        for name in self._host_imports_used:
            row = host_import(name)
            if row is None:
                continue
            named.setdefault(row.family, []).append(name)
            if row.needs_alloc:
                self._needs_alloc = True
            if row.needs_memory:
                # Implied by `needs_alloc` on every such row (the allocator's
                # text declares the memory), which a test pins; the census
                # with this set removed moves no module (#1900).
                self._needs_memory = True  # pragma: no mutate
            if row.needs_wrap_table:
                # #573: the 64 KiB wrap table, `$register_wrapper`, phase 2c
                # of `$gc_collect` and the destructor import declared below.
                self._needs_wrap_table = True
        flagged = {
            "wrap": self._needs_wrap_table,
            "contract": self._needs_contract_fail,
            # #1479: a check called the signal, or the allocator reports
            # heap exhaustion through it.
            "trap": self._needs_trap or self._needs_alloc,
        }
        for family in HOST_FAMILIES:
            if family.gate is Gate.NAMES:
                parts.extend(declaration_lines(family.name, named.get(family.name, ())))
            elif flagged[family.name]:
                parts.extend(declaration_lines(
                    family.name,
                    [row.name for row in family_rows(family.name)]))

    @staticmethod
    def _assert_unique_func_names(wat: str) -> None:
        """Refuse a module that binds one function identifier twice (#1433).

        Run over the ASSEMBLED module — every definition and every function
        import, user code and generated code alike — because that is the
        whole set wasm-tools will bind, and nothing short of it is.  Two
        declarations of one name are refused at check (E184); this is the
        backstop behind that rule, because the failure it replaces was
        reached with ``check`` and ``verify`` both passing, and surfaced as
        ``duplicate func identifier`` against a symbol the author never
        wrote.

        It raises :class:`~vera.skip.CodegenInvariantError`, which
        ``_compile_program`` reports as E699: reaching here is a compiler bug
        rather than a property of the program — the posture `vera/skip.py`
        documents for codegen invariants.
        """
        seen: set[str] = set()
        for match in (*_WAT_FUNC_IMPORT_RE.finditer(wat),
                      *_WAT_FUNC_DEF_RE.finditer(wat)):
            name = match.group(1)
            if name in seen:
                raise CodegenInvariantError(
                    f"the module binds the function identifier ${name} "
                    f"twice, which WebAssembly refuses as a duplicate func "
                    f"identifier. Two declarations of one name in one "
                    f"namespace are refused at check (E184), so a module "
                    f"reaching here either bypassed the checker or has a "
                    f"declaration named after a symbol code generation also "
                    f"emits."
                )
            seen.add(name)

    def _assemble_module(self, functions: list[str]) -> str:
        """Assemble a complete WAT module from compiled functions."""
        parts: list[str] = ["(module"]

        # The host imports: every declaration is the registry's
        # (`vera.builtins`, #735), in the order its families list them.
        self._declare_host_imports(parts)

        # #2112: why each public function the module does not export has no
        # export, for a host that holds the module alone: the browser
        # runtime's `call()` gives it.  Written from the record
        # `CompileResult.dropped_fns` publishes.  No file or position: the
        # module says nothing of where it was built.
        # A diagnostic with no fix has no `Fix:` heading.
        reasons = {
            name: "\n\n".join([
                f"[{d.error_code}] {d.description}", d.rationale,
                *([f"Fix:\n\n{d.fix}"] if d.fix else [])])
            for name, d in self._dropped_fns.items() if d is not None}
        if reasons:
            parts.append(
                f'  (@custom "{UNEXPORTED_SECTION}" '
                f'"{self._escape_wat_string(json.dumps(reasons))}")')

        # Exception tags for Exn<E>
        for type_name, wasm_t in self._exn_types:
            parts.append(
                f"  (tag $exn_{mangle_type_name(type_name)} (param {wasm_t}))"
            )

        # State cells (#2105): each is one global of the module, exported
        # for an embedder or a debugger to read.  The reference runtime and
        # the browser's neither report nor set it (spec §12.4.2).
        # WebAssembly requires an initialiser, and this one is no value of
        # the cell: a handler writes the cell before anything reads it.
        for cell in self._state_cells:
            parts.append(
                f"  (global {cell.symbol} "
                f'(export "{self._escape_wat_string(cell.export)}") '
                f"(mut {cell.wasm_type}) ({cell.wasm_type}.const 0))")

        # Memory: declared below, once the module's text is assembled, at
        # this position (before the data segments that need it).
        memory_at = len(parts)

        # #1731: the decoder a call of a byte-result import is followed by,
        # held by the module whose code calls it, as `$extend` is.  Its
        # `"EOF"` is interned here, before the data segments are written.
        byte_result = (
            self._emit_host_byte_result()
            if any(calls_function(text, HOST_BYTE_RESULT)
                   for text in (*functions, *self._closure_fns_wat))
            else None
        )

        # Data section (string constants)
        for value, offset, _length in self.string_pool.entries():
            # Escape special characters for WAT string literals
            escaped = self._escape_wat_string(value)
            parts.append(f'  (data (i32.const {offset}) "{escaped}")')

        # The end of the regions the layout fixes: the data alone, or, with
        # the allocator, the GC regions above it too (#2008: the memory
        # declared below is derived from it, and from nothing else).
        data_end = self.string_pool.heap_offset
        layout_end = data_end

        # GC infrastructure: globals, allocator, and collector
        if self._needs_alloc:
            # #1719: the shadow stack's first chunk, aligned to its size,
            # as every chunk is (`gc_shadow_push`); later chunks are heap
            # blocks `$gc_push_slow` links.  Never at address 0, which is
            # the end of the chain: a module with no data would put it there.
            gc_stack_chunk = wasm_helpers.GC_STACK_CHUNK
            gc_stack_base = -(-max(data_end, 1) // gc_stack_chunk) * gc_stack_chunk
            gc_stack_size = gc_stack_chunk
            gc_worklist_size = GC_WORKLIST_SIZE
            # #573: wrap-table region for host-handle ADT wrappers, 16
            # bytes per entry: the table's first 4 096 entries.  Sweep
            # compacts in place, so the table holds *live* wrappers, not
            # total allocations, and #1719: a table its live wrappers
            # fill moves to a heap block twice its size
            # (`_emit_register_wrapper`).  Programs that don't use any
            # wrap-table-backed type pay no memory cost —
            # `_needs_wrap_table` gates inclusion of both this region and
            # the corresponding sweep pass.
            #
            # It holds the values `vera.trap_registry.WRAP_TABLE_VALUES`
            # lists: pending async requests.  Every other value is a
            # plain heap object.
            gc_wraptable_size = GC_WRAPTABLE_SIZE
            wrap_enabled = self._needs_wrap_table
            wraptable_overhead = gc_wraptable_size if wrap_enabled else 0
            gc_worklist_base = gc_stack_base + gc_stack_size
            gc_wraptable_base = gc_worklist_base + gc_worklist_size
            gc_heap_start = gc_wraptable_base + wraptable_overhead
            layout_end = gc_heap_start
            # #1255: the heap starts ABOVE every value an inline i32 scalar
            # can hold, which is what makes a scalar that reaches the shadow
            # stack harmless — the mark phase's first guard is `val >=
            # $gc_heap_start + 4`, so a `@Byte` (0..255) or `@Bool` (0/1) is
            # rejected before alignment or header is ever read.  The
            # classification that decides which values are pushed resolves
            # aliases now (`is_gc_pointer_base`), so nothing SHOULD arrive
            # here needing that rejection; this keeps the property true by
            # construction rather than by the string pool's presence, which
            # is what it rested on when #1255 was filed.  The margin is
            # structural — `gc_worklist_size` alone is 64 KiB of
            # compile-time constant before `data_end` contributes anything —
            # so the guard can only fire if those constants are reworked,
            # which is exactly when the argument needs re-deriving.  A raise
            # rather than an assert: `python -O` must not strip it (ruff S).
            if gc_heap_start <= MAX_INLINE_I32_VALUE + 4:
                raise CodegenInvariantError(
                    f"GC heap starts at {gc_heap_start}, inside the inline "
                    f"i32 scalar range (0..{MAX_INLINE_I32_VALUE}): the "
                    "conservative mark phase could not distinguish a @Byte "
                    "or @Bool value on the shadow stack from a heap pointer"
                )
            parts.append(
                f"  (global $heap_ptr (export \"{runtime_export('heap_ptr')}\") "
                f"(mut i32) (i32.const {gc_heap_start}))"
            )
            # #692: $gc_sp is exported so a host builder of several blocks
            # (an array of strings, a request's headers) can root the
            # intermediate WASM heap pointers across allocations: it pushes
            # through the module's `$gc_push` export (#1719) and pops by
            # restoring the `$gc_sp` it saved.  Without that, a pointer held
            # only in the host is invisible to the conservative GC scan; if a
            # later allocation triggers `$gc_collect` the block gets reclaimed
            # and the next write scribbles into freed memory.  It starts past
            # the first chunk's header.
            parts.append(
                f"  (global $gc_sp (export \"{runtime_export('gc_sp')}\") (mut i32) "
                f"(i32.const {gc_stack_base + wasm_helpers.GC_STACK_CHUNK_HEADER}))"
            )
            parts.append(
                f"  (global $gc_stack_base i32 "
                f"(i32.const {gc_stack_base}))"
            )
            parts.append(
                f"  (global $gc_heap_start i32 "
                f"(i32.const {gc_heap_start}))"
            )
            # #573: dedicated worklist constants.  The mark phase bounds
            # the worklist by its end rather than by ``$gc_heap_start``,
            # so no region placed between the worklist and the heap could
            # be taken for worklist capacity (#573 put the wrap table's
            # first region there).
            parts.append(
                f"  (global $gc_worklist_base i32 "
                f"(i32.const {gc_worklist_base}))"
            )
            gc_worklist_end = gc_worklist_base + gc_worklist_size
            parts.append(
                f"  (global $gc_worklist_end i32 "
                f"(i32.const {gc_worklist_end}))"
            )
            parts.append(
                "  (global $gc_free_head (mut i32) (i32.const 0))"
            )
            # #2016: where $alloc's next walk of the free list starts.
            parts.append(
                "  (global $gc_fl_prev (mut i32) (i32.const 0))"
            )
            # The bytes of the blocks the last collection's sweep found
            # marked, which `$gc_grow_heap` sizes the free space by (spec
            # §12.5.4, Memory growth).
            parts.append(
                "  (global $gc_live (mut i32) (i32.const 0))"
            )
            # #1382: origin of the transient object-base bitmap, rebuilt
            # at the top of every collection (see ``_emit_gc_collect``
            # Phase 0).  It lives immediately above ``$heap_ptr`` — scratch
            # that the next ``$alloc`` bump is free to overwrite, because
            # the bitmap is only live for the duration of one collection.
            parts.append(
                "  (global $gc_bm_base (mut i32) (i32.const 0))"
            )
            # #1510: the mark phase's dirty range — the header of the lowest
            # object a full worklist dropped a child of, the word it dropped
            # at, and the header of the highest — and its resume point: the
            # header of the object the last walk stopped in, the word it
            # stopped at, and the header of the highest drop recorded below
            # that object since (`_emit_gc_collect`).  Module globals rather
            # than `$gc_collect` locals: only the collector's cold paths
            # touch them, and as locals they stayed live across the drain
            # loop and cost every collection 10-20% with nothing dropped.
            parts.extend(
                f"  (global ${name} (mut i32) (i32.const 0))"
                for name in ("gc_rs_lo", "gc_rs_off", "gc_rs_hi",
                             "gc_rs_stop", "gc_rs_stop_off", "gc_rs_below")
            )
            if wrap_enabled:
                # #1719: the table's start, the end of its entries and
                # its end, all mutable: they start at the layout's region
                # and move to each heap block the table grows into.
                gc_wraptable_end = gc_wraptable_base + gc_wraptable_size
                for name, value in (("gc_wrap_base", gc_wraptable_base),
                                    ("gc_wrap_ptr", gc_wraptable_base),
                                    ("gc_wrap_end", gc_wraptable_end)):
                    parts.append(
                        f"  (global ${name} (mut i32) (i32.const {value}))")
            # The work counters (`VERA_WORK_COUNTERS`): an exported i64 each,
            # added to at its one site by `work_count`; none without it.
            if work_counters_enabled():
                parts.extend(
                    f'  (global $work_{name} (export '
                    f'"{runtime_export("work." + name)}") (mut i64) (i64.const 0))'
                    for name in WORK_COUNTERS)
            parts.append(self._emit_alloc())
            parts.extend(self._emit_shadow_push())
            if wrap_enabled:
                parts.append(self._emit_register_wrapper())
            parts.append(self._emit_gc_base_bitmap_helpers())
            parts.append(self._emit_gc_root_helpers())
            parts.append(self._emit_gc_collect())

        # #1172: per-guarded-function termination-measure state.  Each
        # function with a `decreases` clause gets one i64 baseline global
        # per lexicographic component plus an activation flag; the entry
        # guard in `_compile_decreases_entry` checks and updates them,
        # and every exit restores what the activation saved.  Emitted
        # unconditionally of the GC machinery — a pure scalar-recursive
        # function is guarded without needing an allocator.
        # A function dropped from the module (E602, E620, or one only a
        # dropped function needed) takes its guard state with it, its
        # globals and the rank helpers its guard called: the state is in
        # its declaration record, which the module never takes (#1795,
        # `_merge_surviving_records`).
        for dec_fn, n_comps in sorted(self._dec_guard_fns.items()):
            for k in range(n_comps):
                parts.append(
                    f"  (global $dec_prev_{dec_fn}_{k} "
                    f"(mut i64) (i64.const 0))"
                )
            parts.append(
                f"  (global $dec_active_{dec_fn} "
                f"(mut i32) (i32.const 0))"
            )
            # #1883: an ADT component's baseline is a pointer; beside it
            # the baseline's size once a compare has worked it out (-1
            # until then), and the flag a self-tail hop sets for the
            # callee's entry.
            adt_comps = self._dec_adt_components.get(dec_fn, ())
            for k in adt_comps:
                parts.append(
                    f"  (global $dec_rank_{dec_fn}_{k} "
                    f"(mut i64) (i64.const -1))"
                )
            if adt_comps:
                parts.append(
                    f"  (global $dec_hop_{dec_fn} "
                    f"(mut i32) (i32.const 0))"
                )

        # Export $alloc when the heap allocator is compiled in: a host
        # import that allocates in the module's memory set the flag when it
        # was declared (its registry row's `needs_alloc`), and so does
        # anything else that allocates (e.g. String params need allocation
        # for CLI argument passing)
        if self._needs_alloc:
            parts.append(
                f'  (export "{runtime_export("alloc")}" (func $alloc))')
            # The WASI adapter sizes what it allocates through it (#1502)
            parts.append(
                f'  (export "{runtime_export("alloc_n")}" (func $alloc_n))')

        # Closure type declarations (for call_indirect)
        for sig_content, sig_name in self._closure_sigs.items():
            parts.append(f"  (type {sig_name} (func {sig_content}))")

        # Function table (for indirect calls via closures)
        if self._needs_table and self._closure_table:
            parts += FunctionTable(len(self._closure_table)).core_fields(
                self._closure_table)

        # Functions (user-defined)
        for fn_wat in functions:
            parts.append(fn_wat)

        # Lifted closure functions
        for closure_wat in self._closure_fns_wat:
            parts.append(closure_wat)

        # #773: generated structural-Eq helper functions ($eq_<type>, plus the
        # shared $eq_String content comparator).  Deduped by name across the
        # whole module; sorted for deterministic output.
        for _name, eq_wat in sorted(self._adt_eq_helpers.items()):
            parts.append(eq_wat)

        # #1542: composite-coercion walk helpers ($coerce_<digest>), deduped
        # by name and sorted, like the Eq helpers above.
        for _name, walk_wat in sorted(self._coercion_helpers.items()):
            parts.append(walk_wat)

        # #1172: rank helpers for ADT decreases measures ($dec_size_<T>
        # and, #1883, $dec_cmp_<T>) — same dedupe-by-name/sorted discipline
        # as the Eq helpers above.
        for _name, size_wat in sorted(self._dec_rank_helpers.items()):
            if size_wat:
                parts.append(size_wat)

        # #924: generated recursive show/hash helper functions ($show_<type> /
        # $hash_<type>).  Deduped by name across the whole module; sorted for
        # deterministic output.
        for _name, sh_wat in sorted(self._show_hash_helpers.items()):
            parts.append(sh_wat)

        # #1676: the generated Map and Set functions.
        for _name, coll_wat in sorted(self._collection_helpers.items()):
            parts.append(coll_wat)
        # The library functions a handler's host calls (spec 9.5.6), under
        # their own names: `CompileResult.exports` is the program's alone.
        for name in HOST_CALLED:
            if name in self._typed.library:
                parts.append(f'  (export "{name}" (func ${symbol(name)}))')

        if byte_result is not None:
            parts.append(byte_result)

        # The runtime's extension and its byte copy, which the built-ins
        # and the runtime functions call (`_emit_extend`, `_copy`): held
        # by the module that calls them, read from the code as the memory
        # below is, so no emitter has a flag to set.
        calls_extend = any(calls_function(part, "extend") for part in parts)
        if calls_extend:
            parts.append(_emit_extend())
        if calls_extend or any(
                calls_function(part, "copy") for part in parts):
            parts.append(_copy())

        # #1900: the module declares memory when its text holds an
        # instruction that reads or writes it, a data segment (the string
        # pool's), or when its host contract says so (`_needs_memory`: a
        # memory effect in a function's row, or a host import whose row
        # says so), whatever its code holds.  The instructions are read
        # from the text itself, so no emitter has a flag to set, and the
        # module's validation (`compile_program`) refuses any module this
        # derivation gets wrong.  Its size is the layout's (#2008): the
        # pages that hold the data and the GC regions, never a constant.
        if (self._needs_memory or self.string_pool.has_strings()
                or any(holds_memory_instruction(part) for part in parts)):
            parts.insert(
                memory_at,
                f'  (memory (export "{runtime_export("memory")}") '
                f'{initial_pages(layout_end)})')

        parts.append(")")
        return "\n".join(parts)

    # -----------------------------------------------------------------
    # GC infrastructure helpers
    # -----------------------------------------------------------------

    def _emit_host_byte_result(self) -> str:
        """``$host_byte_result``: the one place the number a byte-result
        import returns (:attr:`vera.builtins.HostImport.byte_result`)
        becomes the operation's ``Result<Byte, String>`` (#1731).

        ``0..255`` is ``Ok`` of that byte and ``-1`` is ``Err("EOF")``; any
        other value is the address of the ``Err`` the host built for a
        failure, whose sentence this function replaces by
        :data:`~vera.builtins.HOST_BYTE_FAILURE` followed by the host's own,
        so a failure is never ``Err("EOF")``, whichever host's words it
        carries (a WASI stream error's text is the stream's own).  The two
        it builds are laid out by the constructor layout a program's own
        ``Ok(b)`` and ``Err(s)`` take (``field_layout``,
        ``constructed_size``), with ``Result``'s own tags.  A heap address
        is never below 256, so the three cannot be confused.

        The failure's new sentence is allocated with the host's ``Err``
        rooted, since the allocation may collect and nothing else holds
        it; the host's sentence is reachable through the ``Err``.
        """
        ctors = self._adt_layouts.get("Result", {})
        ok, err = ctors.get("Ok"), ctors.get("Err")
        if ok is None or err is None:
            raise CodegenInvariantError(
                "a byte-result import is called, and the module holds no "
                "layout for Result's Ok and Err")
        if not self._needs_alloc:
            raise CodegenInvariantError(
                "a byte-result import is called, and the module holds no "
                "allocator or shadow stack for the Result it builds")
        byte_at, ok_end = wasm_helpers.field_layout(4, "i32")
        str_at, err_end = wasm_helpers.field_layout(4, "i32_pair")
        len_at = str_at + wasm_helpers.PAIR_LEN_FIELD_OFFSET
        eof_ptr, eof_len = self.string_pool.intern("EOF")
        pre_ptr, pre_len = self.string_pool.intern(HOST_BYTE_FAILURE)
        failure = [
            ";; A failure: its sentence is the prefix, then the host's.",
            "local.get $v", f"i32.load offset={str_at}", "local.set $s",
            "local.get $v", f"i32.load offset={len_at}", "local.set $n",
            "global.get $gc_sp", "local.set $sp",
            *gc_shadow_push("$v"),
            *wasm_helpers.alloc_elements(
                [*wasm_helpers.widen_count(["local.get $n"]),
                 f"i64.const {pre_len}", "i64.add"], 1),
            "local.set $q",
            "local.get $sp", "global.set $gc_sp",
            *wasm_helpers.copy_bytes(
                ["local.get $q"], [f"i32.const {pre_ptr}"],
                [f"i32.const {pre_len}"]),
            *wasm_helpers.copy_bytes(
                ["local.get $q", f"i32.const {pre_len}", "i32.add"],
                ["local.get $s"], ["local.get $n"]),
            "local.get $v", "local.get $q", f"i32.store offset={str_at}",
            "local.get $v", f"i32.const {pre_len}", "local.get $n", "i32.add",
            f"i32.store offset={len_at}",
            "local.get $v",
        ]
        return _wat_lines(
            "  ",
            f"(func ${HOST_BYTE_RESULT} (param $v i32) (result i32)",
            "  (local $p i32) (local $s i32) (local $n i32) (local $sp i32)"
            " (local $q i32)",
            "  local.get $v",
            "  i32.const 256",
            "  i32.lt_u",
            "  if (result i32)",
            f"    i32.const {wasm_helpers.constructed_size(ok_end)}",
            "    call $alloc",
            "    local.tee $p",
            f"    i32.const {ok.tag}",
            "    i32.store",
            "    local.get $p",
            "    local.get $v",
            f"    i32.store offset={byte_at}",
            "    local.get $p",
            "  else",
            "    local.get $v",
            "    i32.const -1",
            "    i32.ne",
            "    if (result i32)",
            *(f"      {line}" for line in failure),
            "    else",
            f"      i32.const {wasm_helpers.constructed_size(err_end)}",
            "      call $alloc",
            "      local.tee $p",
            f"      i32.const {err.tag}",
            "      i32.store",
            "      local.get $p",
            f"      i32.const {eof_ptr}",
            f"      i32.store offset={str_at}",
            "      local.get $p",
            f"      i32.const {eof_len}",
            f"      i32.store offset={len_at}",
            "      local.get $p",
            "    end",
            "  end",
            ")",
        ).rstrip("\n")

    def _emit_alloc(self) -> str:
        """Emit the allocator: ``$alloc_with`` and its entry ``$alloc``.

        $alloc_with(payload_size, collect) -> ptr  (ptr points past the
        4-byte header).  ``$alloc(payload_size)`` is
        ``$alloc_with(payload_size, 1)``: every allocation a program or a
        host makes may collect.  ``$gc_push_slow`` passes 0, so the chunk a
        push links is allocated without a collection (#1719: a push never
        collects, ``gc_shadow_push``).  The choice is an argument, not
        module state, so a trap inside the allocation leaves nothing behind
        for a later call on the same instance to read.

        Algorithm:
          1. Try the free list (next fit from ``$gc_fl_prev``, #2016).
          2. Bump-allocate with a 4-byte object header, to an end whose
             heap, with the mark bitmap's room (``$gc_heap_need``), fits.
          3. If OOM: search the free list from the head to where step 1
             started (#2016), else (when *collect*) run $gc_collect and
             ``$gc_grow_heap`` (the growth rule below), retry the free
             list, else grow memory by the pages the request and the
             bitmap's room lack (``$gc_grow_to``).

        When a collection runs and how much memory grows are decided here
        and nowhere else: neither host has a copy.  A collection runs when
        no free block fits a request and the bump would pass the heap's
        usable end, the end of memory less the bitmap's room.  Every growth
        keeps that room, so the bitmap a collection builds above
        ``$heap_ptr`` always fits and a collection never grows memory
        (spec §12.5.4, A collection allocates no memory).  After it,
        ``$gc_grow_heap`` grows memory until the heap's free space (its
        bytes from ``$gc_heap_start`` to the usable end that no surviving
        block holds) is at least ``GC_FREE_FRACTION`` of
        the bytes that survived (``$gc_live``, the sweep's sum), never past
        ``HEAP_CEILING``; a growth the host refuses is dropped, and the
        allocation goes on as it would without the rule (spec §12.5.4,
        Memory growth).  Growing by the request alone kept the bytes
        allocated between collections about constant while each collection
        walked the whole heap, so the collector's work was the heap's size
        times the collections: quadratic in a value being built.

        Diagnostic mode: when ``VERA_EAGER_GC=1`` (case-insensitive,
        also accepts ``true``/``yes``/``on``) is set in the environment
        at compile time, emit ``call $gc_collect`` as the first
        instruction of the function body — immediately after the
        ``(local ...)`` declarations, since WAT requires locals at the
        top — so a collection runs on EVERY allocation.  This converts
        latent missing-shadow-root bugs from "fires occasionally at
        scale" into "fires on the very next allocation," giving a sharp
        signal for debugging GC-rooting regressions (#593).  Slow —
        orders of magnitude slower than normal — never enable in
        production.  That collection is not followed by the growth rule:
        only the collection step 3 runs is, so eager mode grows memory
        where an ordinary module does, when memory runs out.

        Every way it can run out of heap — a request of 2 GiB or more, a
        growth by the request the host refuses, after the collection has
        finished, a heap that would pass the 2 GiB ceiling — signals
        ``heap_exhausted`` through ``vera.trap`` before
        trapping (#1479), so the runtime names the limit and the remedy
        instead of the generic ``unreachable``.
        """
        eager = flag_enabled("VERA_EAGER_GC")
        eager_prefix = (
            "    ;; VERA_EAGER_GC=1 — force GC on every alloc to surface\n"
            "    ;; missing shadow-stack roots (debugging knob, see\n"
            "    ;; AssemblyMixin._emit_alloc docstring).\n"
            "    local.get $collect\n"
            "    if\n"
            "      call $gc_collect\n"
            "    end\n"
            if eager
            else ""
        )
        return (
            "  (func $alloc_with (param $size i32) (param $collect i32) (result i32)\n"
            "    (local $total i32)\n"
            "    (local $ptr i32)\n"
            "    (local $prev i32)\n"
            "    (local $node i32)\n"
            "    (local $node_size i32)\n"
            "    (local $start i32)\n"
            + eager_prefix
            + "    ;; Enforce the 31-bit size invariant: the header packs\n"
            "    ;; the size, rounded up to a word, shifted left one bit,\n"
            "    ;; so size >= 2^31 would wrap out of the i32 and produce\n"
            "    ;; a short header.  Trap cleanly instead.\n"
            "    local.get $size\n"
            f"    i32.const {ALLOC_REQUEST_LIMIT:#x}\n"
            "    i32.and\n"
            "    if\n"
            + heap_trap("      ")
            + "    end\n"
            "    ;; total = align_up(size + 4, 8)\n"
            "    local.get $size\n"
            "    i32.const 4\n"
            "    i32.add\n"
            "    i32.const 7\n"
            "    i32.add\n"
            "    i32.const -8\n"
            "    i32.and\n"
            "    local.set $total\n"
            + work_count("alloc_calls", ["i32.const 1"], "    ")
            + work_count("alloc_bytes", ["local.get $total"], "    ")
            + "\n"
            "    ;; Every way to a block leaves $got with it\n"
            "    block $got (result i32)\n"
            "    ;; --- Try free list (next fit, #2016) ---\n"
            "    ;; The walk starts after $gc_fl_prev, the node before\n"
            "    ;; where the last walk took a block or ran out (0: the\n"
            "    ;; head).  The sweep resets it, so between collections\n"
            "    ;; the walks pass each free block once.  $start keeps\n"
            "    ;; it: the blocks up to it are the ones this walk skips.\n"
            "    global.get $gc_fl_prev\n"
            "    local.tee $start\n"
            "    local.tee $prev\n"
            "    if (result i32)\n"
            "      local.get $prev\n"
            "      i32.load\n"
            "    else\n"
            "      global.get $gc_free_head\n"
            "    end\n"
            "    local.set $node\n"
            "    block $fl_done\n"
            "    loop $fl_loop\n"
            "      local.get $node\n"
            "      i32.eqz\n"
            "      br_if $fl_done\n"
            + work_count("free_list_steps", ["i32.const 1"], "      ")
            + "      ;; node_size = header.size (bits 3-31, in words)\n"
            "      local.get $node\n"
            "      i32.const 4\n"
            "      i32.sub\n"
            "      i32.load\n"
            + header_size("      ")
            + "      local.set $node_size\n"
            "      ;; if node_size >= requested size, reuse block (a free\n"
            "      ;; block's header states its whole payload, #2016)\n"
            "      local.get $node_size\n"
            "      local.get $size\n"
            "      i32.ge_u\n"
            "      if\n"
            "        ;; Unlink it, split off what the request leaves (#2016)\n"
            "        local.get $prev\n"
            "        local.get $node\n"
            "        local.get $node_size\n"
            "        local.get $size\n"
            "        call $alloc_take\n"
            "        br $got\n"
            "      end\n"
            "      ;; Advance: prev = node, node = node.next\n"
            "      local.get $node\n"
            "      local.set $prev\n"
            "      local.get $node\n"
            "      i32.load\n"
            "      local.set $node\n"
            "      br $fl_loop\n"
            "    end\n"
            "    end\n"
            "    ;; Ran out: until the next sweep, walks start at the end\n"
            "    local.get $prev\n"
            "    global.set $gc_fl_prev\n"
            "\n"
            "    ;; --- Bump allocate ---\n"
            "    ;; Only to an end whose heap, with the mark bitmap's room\n"
            "    ;; for it, fits in memory (spec §12.5.4): the bitmap a\n"
            "    ;; collection builds above $heap_ptr then always fits.\n"
            "    global.get $heap_ptr\n"
            "    i64.extend_i32_u\n"
            "    local.get $total\n"
            "    i64.extend_i32_u\n"
            "    i64.add\n"
            "    call $gc_heap_need\n"
            "    memory.size\n"
            "    i64.extend_i32_u\n"
            "    i64.const 16\n"
            "    i64.shl\n"
            "    i64.gt_u\n"
            "    if\n"
            "      ;; OOM.  Before collecting or growing, every free block\n"
            "      ;; has been looked at: the walk above passed those after\n"
            "      ;; $start, so pass the head up to $start now (#2016), as\n"
            "      ;; a collection costs a walk of the heap where a block\n"
            "      ;; would do.\n"
            "      ;; One pass a collection attempt: the walk that finds a\n"
            "      ;; block here leaves the next to start before it.\n"
            "      local.get $start\n"
            "      if\n"
            "        i32.const 0\n"
            "        local.set $prev\n"
            "        global.get $gc_free_head\n"
            "        local.set $node\n"
            "        block $hd_done\n"
            "        loop $hd_loop\n"
            "          local.get $node\n"
            "          i32.eqz\n"
            "          br_if $hd_done\n"
            + work_count("free_list_steps", ["i32.const 1"], "          ")
            + "          local.get $node\n"
            "          i32.const 4\n"
            "          i32.sub\n"
            "          i32.load\n"
            + header_size("          ")
            + "          local.set $node_size\n"
            "          local.get $node_size\n"
            "          local.get $size\n"
            "          i32.ge_u\n"
            "          if\n"
            "            local.get $prev\n"
            "            local.get $node\n"
            "            local.get $node_size\n"
            "            local.get $size\n"
            "            call $alloc_take\n"
            "            br $got\n"
            "          end\n"
            "          ;; $start was the last block the walk skipped\n"
            "          local.get $node\n"
            "          local.get $start\n"
            "          i32.eq\n"
            "          br_if $hd_done\n"
            "          local.get $node\n"
            "          local.set $prev\n"
            "          local.get $node\n"
            "          i32.load\n"
            "          local.set $node\n"
            "          br $hd_loop\n"
            "        end\n"
            "        end\n"
            "      end\n"
            "      ;; No free block fits: collect, unless the caller is a\n"
            "      ;; push linking a chunk (#1719)\n"
            "      local.get $collect\n"
            "      if\n"
            "        call $gc_collect\n"
            "        call $gc_grow_heap\n"
            "      end\n"
            "      ;; Retry free list after GC\n"
            "      i32.const 0\n"
            "      local.set $prev\n"
            "      global.get $gc_free_head\n"
            "      local.set $node\n"
            "      block $fl2_done\n"
            "      loop $fl2_loop\n"
            "        local.get $node\n"
            "        i32.eqz\n"
            "        br_if $fl2_done\n"
            + work_count("free_list_steps", ["i32.const 1"], "        ")
            + "        local.get $node\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        i32.load\n"
            + header_size("        ")
            + "        local.set $node_size\n"
            "        local.get $node_size\n"
            "        local.get $size\n"
            "        i32.ge_u\n"
            "        if\n"
            "          local.get $prev\n"
            "          local.get $node\n"
            "          local.get $node_size\n"
            "          local.get $size\n"
            "          call $alloc_take\n"
            "          br $got\n"
            "        end\n"
            "        local.get $node\n"
            "        local.set $prev\n"
            "        local.get $node\n"
            "        i32.load\n"
            "        local.set $node\n"
            "        br $fl2_loop\n"
            "      end\n"
            "      end\n"
            "      local.get $prev\n"
            "      global.set $gc_fl_prev\n"
            "      ;; Still OOM: grow memory, in one call, by the pages the\n"
            "      ;; request and the bitmap's room for the heap it ends\n"
            "      ;; lack (#487: never by one page whatever the shortage).\n"
            "      global.get $heap_ptr\n"
            "      i64.extend_i32_u\n"
            "      local.get $total\n"
            "      i64.extend_i32_u\n"
            "      i64.add\n"
            "      call $gc_heap_need\n"
            "      call $gc_grow_to\n"
            "      i32.const -1\n"
            "      i32.eq\n"
            "      if\n"
            + heap_trap("        ")
            + "      end\n"
            "    end\n"
            "\n"
            "    ;; #578: heap-ceiling guard.  heap_ptr + total must\n"
            f"    ;; stay below {HEAP_CEILING:#x} (2 GiB) so wrapper handles\n"
            "    ;; tagged with bit 31 in their in-heap field remain\n"
            "    ;; outside the conservative-scan heap-range check.\n"
            "    ;; Without this guard, a >2 GiB heap would let real\n"
            f"    ;; heap pointers reach {HEAP_CEILING:#x}+ and start colliding\n"
            "    ;; with the tagged-handle pattern, reintroducing the\n"
            "    ;; spurious-retention bug.  Programs we have measured\n"
            "    ;; stay well below the 2 GiB ceiling; this trap fires\n"
            "    ;; only when something has gone very wrong.\n"
            # Two-step overflow-safe form:
            # 1. Reject ``total >= 0x80000000`` outright (the
            #    single allocation is larger than the ceiling).
            # 2. Verify ``heap_ptr >= 0x80000000 - total`` via
            #    SUBTRACTION (not addition).  The ``i32.add`` form
            #    we used initially could wrap on overflow — e.g.
            #    ``heap_ptr=0xFFFFFFFF, total=10`` wraps to
            #    ``0x09``, which is ``< 0x80000000``, so the guard
            #    would silently pass and the heap would overflow
            #    past 2 GiB.  Upstream ``memory.grow`` makes the
            #    wraparound unreachable in practice but the
            #    algebraic gap is real and worth closing.  Step 1
            #    guarantees ``0x80000000 - total`` doesn't underflow
            #    so step 2 is well-defined.
            "    ;; Step 1: total < 2 GiB\n"
            "    local.get $total\n"
            f"    i32.const {HEAP_CEILING:#x}\n"
            "    i32.ge_u\n"
            "    if\n"
            + heap_trap("      ")
            + "    end\n"
            f"    ;; Step 2: heap_ptr < {HEAP_CEILING:#x} - total\n"
            "    global.get $heap_ptr\n"
            f"    i32.const {HEAP_CEILING:#x}\n"
            "    local.get $total\n"
            "    i32.sub\n"
            "    i32.ge_u\n"
            "    if\n"
            + heap_trap("      ")
            + "    end\n"
            "\n"
            "    ;; Bump: store header, advance heap_ptr, return payload\n"
            "    global.get $heap_ptr\n"
            "    local.set $ptr\n"
            "    ;; Header: the size, rounded up to a word, shifted past\n"
            "    ;; the mark (0) and the extendable flag (0)\n"
            "    local.get $ptr\n"
            "    local.get $size\n"
            + _HEADER_OF_SIZE
            + "    i32.store\n"
            "    ;; Advance heap_ptr\n"
            "    global.get $heap_ptr\n"
            "    local.get $total\n"
            "    i32.add\n"
            "    global.set $heap_ptr\n"
            "    ;; The payload pointer (past header)\n"
            "    local.get $ptr\n"
            "    i32.const 4\n"
            "    i32.add\n"
            "    end\n"
            "    local.set $ptr\n"
            + _CLEAR_SPAN
            + "  )\n"
            "  (func $alloc (param $size i32) (result i32)\n"
            "    local.get $size\n"
            "    i32.const 1\n"
            "    return_call $alloc_with\n"
            "  )\n"
            + _ALLOC_N
            + _ALLOC_CLEAR_LONG
            + _ALLOC_TAKE
            + "\n"
            + _GC_HEAP_NEED
            + "\n"
            + _GC_GROW_TO
            + "\n"
            + _gc_grow_heap()
        )

    @staticmethod
    def _emit_shadow_push() -> list[str]:
        """The shadow stack's push, as the module holds it (#1719).

        ``$gc_push_slow(v)`` is the push's slow path, which
        ``gc_shadow_push`` takes when ``$gc_sp`` stands at its chunk's end:
        it moves to the chunk after this one, allocating and linking one
        when none is linked yet, stores ``v`` there and leaves ``$gc_sp``
        past it.  The allocation does not collect: it calls
        ``$alloc_with`` with *collect* 0, so a push never collects (the
        invariant ``gc_shadow_push`` states), and a trap inside the
        allocation leaves no state that turns a later call's collections
        off.  The only trap it can meet is the allocation's own
        (``heap_exhausted``, or the engine's ``stack_exhausted`` at the
        call), which comes before the chunk is linked or ``$gc_sp`` moves,
        so the stack is left whole: ``$gc_sp`` at the full chunk's end, and
        that chunk's link still 0.  A new chunk is a heap block of twice the chunk
        size, so a chunk aligned to its size fits inside it whatever the
        block's address; its header names the block, which the collector
        marks without scanning, so the sweep keeps it.  A chunk once linked
        is reused by every later push that reaches it, and never freed, so
        no ``$gc_sp`` a frame saved stops naming a live chunk.  The chunk
        allocation is the one way the stack's growth can fail, as
        ``heap_exhausted``.

        ``$gc_push(v)`` is ``gc_shadow_push`` as a function, exported for
        the hosts and the WASI adapter, so every writer of the stack pushes
        through the same sequence.
        """
        chunk = wasm_helpers.GC_STACK_CHUNK
        header = wasm_helpers.GC_STACK_CHUNK_HEADER
        slow = (
            "  (func $gc_push_slow (param $v i32)\n"
            "    (local $chunk i32)\n"
            "    (local $next i32)\n"
            "    (local $block i32)\n"
            "    ;; $gc_sp is the end of the chunk that is full.\n"
            "    global.get $gc_sp\n"
            f"    i32.const {chunk}\n"
            "    i32.sub\n"
            "    local.tee $chunk\n"
            "    i32.load\n"
            "    local.tee $next\n"
            "    i32.eqz\n"
            "    if\n"
            "      ;; No chunk after it yet: allocate one, aligned to its\n"
            "      ;; size inside a block of twice that, and link it.\n"
            "      ;; The allocation does not collect (the push's invariant).\n"
            f"      i32.const {2 * chunk}\n"
            "      i32.const 0\n"
            "      call $alloc_with\n"
            "      local.tee $block\n"
            f"      i32.const {chunk - 1}\n"
            "      i32.add\n"
            f"      i32.const {-chunk}\n"
            "      i32.and\n"
            "      local.tee $next\n"
            "      ;; Its link, the word before, is 0: a block is handed\n"
            "      ;; out zero (_CLEAR_SPAN)\n"
            "      local.get $block\n"
            "      i32.store offset=4\n"
            "      local.get $chunk\n"
            "      local.get $next\n"
            "      i32.store\n"
            "    end\n"
            "    local.get $next\n"
            "    local.get $v\n"
            f"    i32.store offset={header}\n"
            "    local.get $next\n"
            f"    i32.const {header + 4}\n"
            "    i32.add\n"
            "    global.set $gc_sp\n"
            "  )"
        )
        push = (
            "  (func $gc_push (param $v i32)\n"
            + "".join(f"    {line}\n" for line in gc_shadow_push("$v"))
            + "  )"
        )
        export = f'  (export "{runtime_export("gc_push")}" (func $gc_push))'
        return [slow, push, export]

    def _emit_register_wrapper(self) -> str:
        """Emit ``$register_wrapper(ptr, kind, handle)`` for #573.

        Appends a 16-byte entry to the wrap table:

        ::

            offset 0: header (i32) — the wrapper ADT's header address,
                      its body pointer less 4
            offset 4: kind   (i32) — 4=Future
            offset 8: handle (i32) — index into the host-side store, with
                      bit 31 set
            offset 12: reserved (zero)

        No word of an entry is a payload address the mark phase would take
        for a pointer (#1719): a header address is 8-aligned where a body
        is 4 past an 8-aligned address, a kind is below the heap, and a
        handle with bit 31 set lies above the 2 GiB heap ceiling, as in the
        wrapper's own body (#578).  So a table in a heap block, which
        nothing points to, marks no wrapper if a stale word reaches it.

        The table grows (#1719).  ``$gc_wrap_base`` is its start,
        ``$gc_wrap_ptr`` the end of its entries and ``$gc_wrap_end`` its
        end.  It starts in the layout's region of 4 096 entries
        (``GC_WRAPTABLE_SIZE``), so a program that never holds more than
        that many live wrappers registers and collects exactly as it did
        when the table was fixed.  A registration that finds the table full
        takes the slow path:

        1. It roots the in-flight wrapper on the shadow stack: the wrapper
           is in no table yet and its body was just allocated by the
           caller, so a collection would otherwise sweep it.
        2. It collects: Phase 2c drops the entries of dead wrappers and
           compacts the survivors (``_emit_phase_2c``).
        3. When the survivors fill more than half of the table, it
           allocates a heap block twice the table's size, copies the
           entries (counted again, since the ``$alloc`` may itself have
           collected), and moves the three globals to it.  The block past
           the entries is zero, as every block is handed out
           (``_CLEAR_SPAN``).  An old heap block is referenced by nothing and
           the next sweep frees it; the layout's region is left unused.
        4. It pops the root, restoring the ``$gc_sp`` it saved.

        So the table holds as many live wrappers as the heap holds, and a
        collection the table starts frees at least half of it or is
        followed by a doubling: registrations cost amortised constant
        time.  When memory runs out, ``$alloc`` traps ``heap_exhausted``,
        the kind every other allocation reports (a block of 2 GiB or more
        included).  A collection never starts sooner than it did with the
        fixed table: the first table has its capacity, and later ones more.

        The destructor side (firing ``host_decref_handle`` for
        unmarked wrappers) lives in ``$gc_collect`` Phase 2c, which also
        marks a heap block holding the table so the sweep keeps it.
        """
        return (
            "  (func $register_wrapper "
            "(param $ptr i32) (param $kind i32) (param $handle i32)\n"
            "    (local $cap i32)\n"
            "    (local $used i32)\n"
            "    (local $new i32)\n"
            "    (local $sp i32)\n"
            "    global.get $gc_wrap_ptr\n"
            "    global.get $gc_wrap_end\n"
            "    i32.ge_u\n"
            "    if\n"
            "      ;; Slow path: root the in-flight wrapper.  Without the\n"
            "      ;; push, a collection here or in the $alloc below marks\n"
            "      ;; it unreachable and the sweep frees it.\n"
            "      global.get $gc_sp\n"
            "      local.set $sp\n"
            + "".join(f"      {line}\n" for line in gc_shadow_push("$ptr"))
            + "      ;; Compact: Phase 2c drops the dead wrappers' entries\n"
            "      ;; and moves $gc_wrap_ptr back.\n"
            "      call $gc_collect\n"
            "      global.get $gc_wrap_end\n"
            "      global.get $gc_wrap_base\n"
            "      i32.sub\n"
            "      local.set $cap\n"
            "      ;; #1719: grow when the live entries fill more than\n"
            "      ;; half of the table.\n"
            "      global.get $gc_wrap_ptr\n"
            "      global.get $gc_wrap_base\n"
            "      i32.sub\n"
            "      i32.const 1\n"
            "      i32.shl\n"
            "      local.get $cap\n"
            "      i32.gt_u\n"
            "      if\n"
            "        ;; A block twice the table: two of $cap bytes, which\n"
            "        ;; $alloc_n refuses as heap_exhausted at 2 GiB or more.\n"
            "        local.get $cap\n"
            "        i64.extend_i32_u\n"
            "        i32.const 2\n"
            "        call $alloc_n\n"
            "        local.set $new\n"
            "        local.get $cap\n"
            "        i32.const 1\n"
            "        i32.shl\n"
            "        local.set $cap\n"
            "        ;; The $alloc may have collected: count the entries now.\n"
            "        global.get $gc_wrap_ptr\n"
            "        global.get $gc_wrap_base\n"
            "        i32.sub\n"
            "        local.set $used\n"
            "        local.get $new\n"
            "        global.get $gc_wrap_base\n"
            "        local.get $used\n"
            "        call $copy\n"
            "        local.get $new\n"
            "        global.set $gc_wrap_base\n"
            "        local.get $new\n"
            "        local.get $used\n"
            "        i32.add\n"
            "        global.set $gc_wrap_ptr\n"
            "        local.get $new\n"
            "        local.get $cap\n"
            "        i32.add\n"
            "        global.set $gc_wrap_end\n"
            "      end\n"
            "      ;; Pop the temporary root.\n"
            "      local.get $sp\n"
            "      global.set $gc_sp\n"
            "    end\n"
            "    ;; entry[0] = the wrapper's header address\n"
            "    global.get $gc_wrap_ptr\n"
            "    local.get $ptr\n"
            "    i32.const 4\n"
            "    i32.sub\n"
            "    i32.store offset=0\n"
            "    ;; entry[4] = kind\n"
            "    global.get $gc_wrap_ptr\n"
            "    local.get $kind\n"
            "    i32.store offset=4\n"
            "    ;; entry[8] = handle, bit 31 set\n"
            "    global.get $gc_wrap_ptr\n"
            "    local.get $handle\n"
            f"    i32.const {HANDLE_TAG:#x}\n"
            "    i32.or\n"
            "    i32.store offset=8\n"
            "    ;; entry[12] = 0 (reserved; explicit init covers re-use\n"
            "    ;; of compacted-out slots that may carry stale bytes).\n"
            "    global.get $gc_wrap_ptr\n"
            "    i32.const 0\n"
            "    i32.store offset=12\n"
            "    ;; Advance write pointer by 16 bytes.\n"
            "    global.get $gc_wrap_ptr\n"
            "    i32.const 16\n"
            "    i32.add\n"
            "    global.set $gc_wrap_ptr\n"
            "  )"
        )

    def _emit_phase_2c(self) -> str:
        """Emit Phase 2c of ``$gc_collect`` for #573.

        First, when the table has grown into a heap block (#1719), it marks
        that block: nothing points to it, so the mark phase left it
        unmarked, and the sweep would free it.  Setting the bit without
        scanning the block keeps the entries from marking the wrappers they
        index; their words are not payload addresses anyway
        (``_emit_register_wrapper``).  The table's first home, the layout's
        region below the heap, is no heap object and needs nothing.

        Then it walks the wrap-table side index of host-handle wrapper
        objects.  After Phase 2b has completed marking, every
        wrapper-object's mark bit reflects reachability from the
        live root set.  For each entry:

        * **Marked** → wrapper is reachable.  Copy entry to the
          compaction write pointer (``$wrap_write``) and advance.
        * **Unmarked** → wrapper is unreachable.  Call the
          ``host_decref_handle(kind, handle)`` host import with the
          handle's bit 31 cleared, which evicts the corresponding entry
          from the Python-side (or browser-side) store.  Drop the entry
          by *not* copying it forward.

        After the walk, ``$gc_wrap_ptr := $wrap_write``, so the
        wrap table tracks live wrappers only.  Runs **before**
        Phase 3 (sweep) so an unmarked wrapper's body is still
        intact when its kind/handle are read; Phase 3 then links
        the unmarked wrapper object itself into the free list
        like any other unreachable allocation.
        """
        return (
            "    ;; === Phase 2c: Walk wrap table — fire destructors ===\n"
            "    ;; #1719: keep a heap block holding the table (a heap\n"
            "    ;; object nothing points to): mark it, without scanning\n"
            "    ;; it.  The layout's first region is no heap object.\n"
            "    global.get $gc_wrap_base\n"
            "    global.get $gc_heap_start\n"
            "    i32.ge_u\n"
            "    if\n"
            "      global.get $gc_wrap_base\n"
            "      i32.const 4\n"
            "      i32.sub\n"
            "      global.get $gc_wrap_base\n"
            "      i32.const 4\n"
            "      i32.sub\n"
            "      i32.load\n"
            "      i32.const 1\n"
            "      i32.or\n"
            "      i32.store\n"
            "    end\n"
            "    ;; #573: each wrap-table entry is 16 bytes:\n"
            "    ;;   [0] header  — the wrapper's header address\n"
            "    ;;   [4] kind    — 4=Future\n"
            "    ;;   [8] handle  — host-side store index, bit 31 set\n"
            "    ;;   [12] reserved\n"
            "    ;; Compact in place: write pointer trails read.\n"
            "    global.get $gc_wrap_base\n"
            "    local.set $wrap_read\n"
            "    global.get $gc_wrap_base\n"
            "    local.set $wrap_write\n"
            "    block $wt_done\n"
            "    loop $wt_loop\n"
            "      local.get $wrap_read\n"
            "      global.get $gc_wrap_ptr\n"
            "      i32.ge_u\n"
            "      br_if $wt_done\n"
            "      ;; Load entry fields.\n"
            "      local.get $wrap_read\n"
            "      i32.load offset=0\n"
            "      local.set $obj_ptr\n"
            "      local.get $wrap_read\n"
            "      i32.load offset=4\n"
            "      local.set $wrap_kind\n"
            "      local.get $wrap_read\n"
            "      i32.load offset=8\n"
            "      local.set $wrap_handle\n"
            "      ;; The mark bit is in the header the entry names.\n"
            "      local.get $obj_ptr\n"
            "      i32.load\n"
            "      i32.const 1\n"
            "      i32.and\n"
            "      if\n"
            "        ;; Marked → keep.  Copy to compaction position.\n"
            "        local.get $wrap_write\n"
            "        local.get $obj_ptr\n"
            "        i32.store offset=0\n"
            "        local.get $wrap_write\n"
            "        local.get $wrap_kind\n"
            "        i32.store offset=4\n"
            "        local.get $wrap_write\n"
            "        local.get $wrap_handle\n"
            "        i32.store offset=8\n"
            "        local.get $wrap_write\n"
            "        i32.const 0\n"
            "        i32.store offset=12\n"
            "        local.get $wrap_write\n"
            "        i32.const 16\n"
            "        i32.add\n"
            "        local.set $wrap_write\n"
            "      else\n"
            "        ;; Unmarked → fire destructor.  Evicts entry from\n"
            "        ;; Python/JS host store; the wrapper-ADT object\n"
            "        ;; itself is reclaimed by Phase 3 below like any\n"
            "        ;; other unreachable allocation.\n"
            "        local.get $wrap_kind\n"
            "        local.get $wrap_handle\n"
            f"        i32.const 0x{HANDLE_MASK:X}\n"
            "        i32.and\n"
            "        call $vera.host_decref_handle\n"
            "      end\n"
            "      local.get $wrap_read\n"
            "      i32.const 16\n"
            "      i32.add\n"
            "      local.set $wrap_read\n"
            "      br $wt_loop\n"
            "    end\n"
            "    end\n"
            "    ;; Truncate wrap table to compacted live entries.\n"
            "    local.get $wrap_write\n"
            "    global.set $gc_wrap_ptr\n"
            "\n"
        )

    def _emit_gc_base_bitmap_helpers(self) -> str:
        """Emit ``$gc_set_base`` / ``$gc_is_base`` for #1382.

        The conservative mark phase classifies a word as a heap pointer
        from two cheap tests — heap range and ``(val - $gc_heap_start) &
        7 == 4``.  Those are sound for *reads* (a false positive costs
        retention, nothing more) but the mark phase also **writes**: it
        ORs the mark bit into the word four bytes below the candidate.
        A false positive that lands in the interior or the tail padding
        of a live object therefore corrupts live data — observed as an
        ``Array<Int>`` element whose high word flipped from 0 to 1
        because a candidate's "header" read as 0 and ``0 | 1`` was
        stored over it.

        The fix is to make the *write* conditional on the candidate
        actually being an object base.  Phase 1 already walks every
        object along the exact ``align_up(size + 4, 8)`` chain that
        ``$alloc`` bumps by, so it knows every valid body address for
        free; it records them here, one bit per 8-byte granule, and both
        the Phase 2 shadow-stack seed and the Phase 2b transitive scan
        consult the bit before enqueueing (and therefore before any mark
        store).  Reads stay conservative; only the write is narrowed.

        Bit for body address ``p`` is granule ``(p - $gc_heap_start) >>
        3``, held in byte ``$gc_bm_base + (granule >> 3)`` at position
        ``granule & 7``.  Callers must range-check ``p`` first — both
        call sites do, inside the existing heap-range guards.

        ``$gc_clear_base`` takes a recorded base back out (#1718): Phase
        1b calls it for every block on the free list, which holds no
        object, so ``$gc_is_base`` refuses a free block and the mark
        phase never pushes or marks one.  Its ``p`` is a free-list node,
        a body address Phase 1 recorded.
        """
        index = (
            "    local.get $p\n"
            "    global.get $gc_heap_start\n"
            "    i32.sub\n"
            "    i32.const 3\n"
            "    i32.shr_u\n"
            "    local.set $bi\n"
            "    global.get $gc_bm_base\n"
            "    local.get $bi\n"
            "    i32.const 3\n"
            "    i32.shr_u\n"
            "    i32.add\n"
        )
        return (
            "  (func $gc_set_base (param $p i32)\n"
            "    (local $bi i32)\n"
            "    (local $ba i32)\n"
            + index
            + "    local.set $ba\n"
            "    local.get $ba\n"
            "    local.get $ba\n"
            "    i32.load8_u\n"
            "    i32.const 1\n"
            "    local.get $bi\n"
            "    i32.const 7\n"
            "    i32.and\n"
            "    i32.shl\n"
            "    i32.or\n"
            "    i32.store8\n"
            "  )\n"
            "  (func $gc_clear_base (param $p i32)\n"
            "    (local $bi i32)\n"
            "    (local $ba i32)\n"
            + index
            + "    local.set $ba\n"
            "    local.get $ba\n"
            "    local.get $ba\n"
            "    i32.load8_u\n"
            "    i32.const 1\n"
            "    local.get $bi\n"
            "    i32.const 7\n"
            "    i32.and\n"
            "    i32.shl\n"
            "    i32.const -1\n"
            "    i32.xor\n"
            "    i32.and\n"
            "    i32.store8\n"
            "  )\n"
            "  (func $gc_is_base (param $p i32) (result i32)\n"
            "    (local $bi i32)\n"
            + index
            + "    i32.load8_u\n"
            "    i32.const 1\n"
            "    local.get $bi\n"
            "    i32.const 7\n"
            "    i32.and\n"
            "    i32.shl\n"
            "    i32.and\n"
            "    i32.const 0\n"
            "    i32.ne\n"
            "  )"
            + (self._emit_gc_assert_base()
               if flag_enabled("VERA_GC_CHECK_MARKS") else "")
        )

    @staticmethod
    def _emit_gc_unbase_free() -> str:
        """Emit Phase 1b of ``$gc_collect`` for #1718: a free block is no
        object.

        Phase 1 records every block on the allocation chain as an object
        base, the free ones too.  The sweep links a freed block through its
        first payload word and leaves the rest of its payload, so a live
        object allocated into a reused block can hold an old word it never
        wrote.  A word that
        equals a free block's address, stale or an integer, would mark that
        block, and through its link the free chain behind it with every
        stale graph those blocks still name.  Walking the free list and
        clearing each node's bit makes ``$gc_is_base`` refuse a free block
        at the seed, the drain and the rescan, so none is pushed or marked.
        The list is intact here: ``$alloc`` unlinks a block it reuses, and
        only the sweep rebuilds the list, after marking.  One step per free
        block, per collection; nothing per allocation.
        """
        return (
            "    ;; === Phase 1b (#1718): a block on the free list is no object ===\n"
            "    ;; Phase 1 recorded every block as a base.  A free block keeps\n"
            "    ;; its old payload behind the free-list link, so a word naming\n"
            "    ;; it would mark the free chain and every stale graph behind\n"
            "    ;; it; with its bit cleared, $gc_is_base refuses it.\n"
            "    global.get $gc_free_head\n"
            "    local.set $ptr\n"
            "    block $fb_done\n"
            "    loop $fb_loop\n"
            "      local.get $ptr\n"
            "      i32.eqz\n"
            "      br_if $fb_done\n"
            "      local.get $ptr\n"
            "      call $gc_clear_base\n"
            "      local.get $ptr\n"
            "      i32.load\n"
            "      local.set $ptr\n"
            "      br $fb_loop\n"
            "    end\n"
            "    end\n"
            "\n"
        )

    def _emit_gc_assert_base(self) -> str:
        """Emit ``$gc_assert_base`` — the ``VERA_GC_CHECK_MARKS`` invariant.

        Traps unless ``$p`` is a real object body address, established the
        only way that does not itself depend on the bitmap: by walking the
        heap from ``$gc_heap_start`` along the same
        ``align_up(size + 4, 8)`` chain ``$alloc`` bumps by.  Deliberately
        base-independent, so the same assertion can be dropped into a
        pre-#1382 collector and will fire there — which is what makes it a
        red-first check rather than a restatement of the fix.  It also traps
        when ``$p`` is a block on the free list (#1718), found by walking the
        list from ``$gc_free_head`` rather than by reading the bitmap Phase
        1b clears, so dropped into a collector without Phase 1b it fires on
        the first free block marked.  O(heap) per mark store: a debugging
        knob, never production.
        """
        return (
            "\n  (func $gc_assert_base (param $p i32)\n"
            "    (local $w i32)\n"
            "    block $ab_bad\n"
            "    ;; #1718: a block on the free list is no object.\n"
            "    global.get $gc_free_head\n"
            "    local.set $w\n"
            "    block $ab_free_done\n"
            "    loop $ab_free\n"
            "      local.get $w\n"
            "      i32.eqz\n"
            "      br_if $ab_free_done\n"
            "      local.get $w\n"
            "      local.get $p\n"
            "      i32.eq\n"
            "      br_if $ab_bad\n"
            "      local.get $w\n"
            "      i32.load\n"
            "      local.set $w\n"
            "      br $ab_free\n"
            "    end\n"
            "    end\n"
            "    global.get $gc_heap_start\n"
            "    local.set $w\n"
            "    block $ab_found\n"
            "    loop $ab_walk\n"
            "      local.get $w\n"
            "      global.get $heap_ptr\n"
            "      i32.ge_u\n"
            "      br_if $ab_bad\n"
            "      local.get $w\n"
            "      i32.const 4\n"
            "      i32.add\n"
            "      local.get $p\n"
            "      i32.eq\n"
            "      br_if $ab_found\n"
            "      local.get $w\n"
            "      i32.load\n"
            + header_size("      ")
            + "      i32.const 11\n"
            "      i32.add\n"
            "      i32.const -8\n"
            "      i32.and\n"
            "      local.get $w\n"
            "      i32.add\n"
            "      local.set $w\n"
            "      br $ab_walk\n"
            "    end\n"
            "    end\n"
            "    return\n"
            "    end\n"
            "    unreachable\n"
            "  )"
        )

    @staticmethod
    def _emit_gc_root_helpers() -> str:
        """The mark phase's two shared pieces (#1719).

        ``$gc_note_drop(header, word)`` records the object at *header* as
        dirty from *word* on, for the rescan of #1510: the lowest dirty
        object's header in ``$gc_rs_lo`` with the word in ``$gc_rs_off``,
        the highest in ``$gc_rs_hi``, and a drop below the object the last
        walk stopped in (``$gc_rs_stop``) raises ``$gc_rs_below``, the
        highest drop recorded below it.  A scan that finds the worklist full
        calls it (``_emit_gc_scan``), and so does the seed.

        ``$gc_seed(val, wl) -> wl`` takes one root: when *val* is an object
        base it goes on the worklist at *wl*, and the worklist's new top is
        returned.  The shadow stack has no bound, so its roots can outnumber
        the worklist's entries: a root that finds the worklist full is
        marked at once and recorded dirty from its first word, and the
        rescan scans it.  A root is never dropped.

        #578 invariant (do not weaken without revisiting the
        spurious-retention proof): wrapper-handle fields are stored with
        bit 31 set (`handle | 0x80000000`), and the $alloc heap-ceiling guard
        keeps heap_ptr below 0x80000000, so a tagged value fails
        `val < heap_ptr`.  tests/test_codegen_collections.py::
        TestWrapperHandleTagging578 pins the bit and the ceiling.
        """
        note = (
            "  (func $gc_note_drop (param $h i32) (param $off i32)\n"
            "    local.get $h\n"
            "    global.get $gc_rs_lo\n"
            "    i32.lt_u\n"
            "    if\n"
            "      local.get $h\n"
            "      global.set $gc_rs_lo\n"
            "      local.get $off\n"
            "      global.set $gc_rs_off\n"
            "    end\n"
            "    local.get $h\n"
            "    global.get $gc_rs_hi\n"
            "    i32.gt_u\n"
            "    if\n"
            "      local.get $h\n"
            "      global.set $gc_rs_hi\n"
            "    end\n"
            "    ;; A drop below the object the last walk stopped in raises\n"
            "    ;; the highest such drop, where the next walk jumps to that\n"
            "    ;; object.\n"
            "    local.get $h\n"
            "    global.get $gc_rs_stop\n"
            "    i32.lt_u\n"
            "    if\n"
            "      local.get $h\n"
            "      global.get $gc_rs_below\n"
            "      i32.gt_u\n"
            "      if\n"
            "        local.get $h\n"
            "        global.set $gc_rs_below\n"
            "      end\n"
            "    end\n"
            "  )"
        )
        seed = (
            "  (func $gc_seed (param $val i32) (param $wl i32) (result i32)\n"
            "    (local $h i32)\n"
            "    (local $hd i32)\n"
            "    local.get $val\n"
            "    global.get $gc_heap_start\n"
            "    i32.const 4\n"
            "    i32.add\n"
            "    i32.ge_u\n"
            "    if\n"
            "      local.get $val\n"
            "      global.get $heap_ptr\n"
            "      i32.lt_u\n"
            "      if\n"
            "        ;; Aligned as a payload, (val - gc_heap_start) % 8 == 4,\n"
            "        ;; and (issues #515, #1382) a REAL object base: the mark\n"
            "        ;; writes through it.\n"
            "        local.get $val\n"
            "        global.get $gc_heap_start\n"
            "        i32.sub\n"
            "        i32.const 7\n"
            "        i32.and\n"
            "        i32.const 4\n"
            "        i32.eq\n"
            "        local.get $val\n"
            "        call $gc_is_base\n"
            "        i32.and\n"
            "        if\n"
            "          local.get $wl\n"
            "          global.get $gc_worklist_end\n"
            "          i32.lt_u\n"
            "          if\n"
            "            local.get $wl\n"
            "            local.get $val\n"
            "            i32.store\n"
            "            local.get $wl\n"
            "            i32.const 4\n"
            "            i32.add\n"
            "            return\n"
            "          end\n"
            "          ;; The worklist is full: mark the root now and leave\n"
            "          ;; its scan to the rescan of the dirty range.\n"
            "          local.get $val\n"
            "          i32.const 4\n"
            "          i32.sub\n"
            "          local.tee $h\n"
            "          i32.load\n"
            "          local.tee $hd\n"
            "          i32.const 1\n"
            "          i32.and\n"
            "          i32.eqz\n"
            "          if\n"
            "            local.get $h\n"
            "            local.get $hd\n"
            "            i32.const 1\n"
            "            i32.or\n"
            "            i32.store\n"
            "            local.get $h\n"
            "            i32.const 0\n"
            "            call $gc_note_drop\n"
            "          end\n"
            "        end\n"
            "      end\n"
            "    end\n"
            "    local.get $wl\n"
            "  )"
        )
        return note + "\n" + seed

    @staticmethod
    def _emit_gc_scan(done: str, drop: str, loop: str, indent: str) -> str:
        """The mark phase's scan of one object's words, as WAT text.

        Scans the payload of ``$obj_ptr`` (``$obj_size`` bytes) from word
        offset ``$scan_ptr`` and pushes every word that is an unmarked
        object base onto the worklist.  A push that finds the worklist full
        is dropped (#1510): the value stays unmarked, the scan stops — every
        later push would be dropped too — and the object is recorded as
        dirty from that word, the lowest dirty object's header in
        ``$gc_rs_lo`` with the word in ``$gc_rs_off``, the highest in
        ``$gc_rs_hi``; a drop below the object the last walk stopped in
        (``$gc_rs_stop``) also raises ``$gc_rs_below``, the highest drop
        recorded below it.  The loop leaves for the recording by a bare
        ``br_if`` to *drop*, so the recording stays out of the loop the
        collector spends its time in, and the range is held in module
        globals, which no register carries through that loop.  The Phase 2b
        drain and its rescan of the dirty range both scan through this,
        under labels of their own; the recording is ``$gc_note_drop``, which
        the seed shares (``_emit_gc_root_helpers``).
        """
        lines = (
            f"block {done}",
            f"block {drop}",
            f"loop {loop}",
            "  local.get $scan_ptr",
            "  local.get $obj_size",
            "  i32.ge_u",
            f"  br_if {done}",
            "  ;; Layer 1 (issue #515): defence-in-depth bound check.",
            "  ;; Never load from an address >= heap_ptr.  Cheap (a single",
            "  ;; ge_u) relative to the i32.load it guards.",
            "  local.get $obj_ptr",
            "  local.get $scan_ptr",
            "  i32.add",
            "  i32.const 4",
            "  i32.add",
            "  global.get $heap_ptr",
            "  i32.gt_u",
            f"  br_if {done}",
            "  ;; val = load(obj_ptr + scan_ptr)",
            "  local.get $obj_ptr",
            "  local.get $scan_ptr",
            "  i32.add",
            "  i32.load",
            "  local.set $val",
            "  ;; Valid heap pointer check",
            "  local.get $val",
            "  global.get $gc_heap_start",
            "  i32.const 4",
            "  i32.add",
            "  i32.ge_u",
            "  if",
            "    local.get $val",
            "    global.get $heap_ptr",
            "    i32.lt_u",
            "    if",
            "      local.get $val",
            "      global.get $gc_heap_start",
            "      i32.sub",
            "      i32.const 7",
            "      i32.and",
            "      i32.const 4",
            "      i32.eq",
            "      ;; Layer 2 (issues #515, #1382): and it must be a REAL",
            "      ;; object base.  The mark store writes through this",
            "      ;; candidate, so a false positive that merely looks",
            "      ;; aligned would corrupt whatever it points into.",
            "      local.get $val",
            "      call $gc_is_base",
            "      i32.and",
            "      if",
            "        ;; Not already marked? Push to worklist.",
            "        local.get $val",
            "        i32.const 4",
            "        i32.sub",
            "        i32.load",
            "        i32.const 1",
            "        i32.and",
            "        i32.eqz",
            "        if",
            "          ;; #1510: a full worklist drops the push, leaving",
            "          ;; $val unmarked and $scan_ptr at this word.",
            "          local.get $wl_ptr",
            "          local.get $wl_end",
            "          i32.ge_u",
            f"          br_if {drop}",
            "          local.get $wl_ptr",
            "          local.get $val",
            "          i32.store",
            "          local.get $wl_ptr",
            "          i32.const 4",
            "          i32.add",
            "          local.set $wl_ptr",
            "        end",
            "      end",
            "    end",
            "  end",
            "  local.get $scan_ptr",
            "  i32.const 4",
            "  i32.add",
            "  local.set $scan_ptr",
            f"  br {loop}",
            "end",
            "end",
            ";; Reached only from a dropped push: this object is dirty from",
            ";; word $scan_ptr on, so the rescan reaches the value dropped.",
            "local.get $obj_ptr",
            "i32.const 4",
            "i32.sub",
            "local.get $scan_ptr",
            "call $gc_note_drop",
            "end",
        )
        return "".join(f"{indent}{line}\n" for line in lines)

    def _emit_gc_collect(self) -> str:
        """Emit the $gc_collect function: mark-sweep garbage collector.

        Three phases (plus Phase 2c when the wrap table is enabled):
          1. Clear all mark bits in the heap, recording every block as an
             object base; 1b. (#1718) take each block on the free list back
             out of the base set (``_emit_gc_unbase_free``).
          2. Mark from the roots (iterative, conservative), which are the
             shadow stack's slots and the global of each State cell that
             holds a heap pointer (#2105): seed the worklist from the
             roots, drain it, and — when a
             full worklist dropped a push (#1510) — rescan the dirty
             objects and drain again, until a drain drops nothing.
          2c. (#573) Walk the wrap table: fire ``host_decref_handle``
              for unmarked wrapper entries; compact survivors in
              place.  Only emitted when ``self._needs_wrap_table``
              is true.
          3. Sweep: link unmarked objects into the free list.
        """
        wrap_enabled = self._needs_wrap_table
        wrap_locals = (
            "    (local $wrap_read i32)\n"
            "    (local $wrap_write i32)\n"
            "    (local $wrap_kind i32)\n"
            "    (local $wrap_handle i32)\n"
            if wrap_enabled
            else ""
        )
        cell_seeds = "".join(
            f"    global.get {cell.symbol}\n"
            "    local.get $wl_ptr\n"
            "    call $gc_seed\n"
            "    local.set $wl_ptr\n"
            for cell in self._state_cells if cell.pointer)
        if cell_seeds:
            cell_seeds = (
                "    ;; The State cells whose values are heap pointers.\n"
                + cell_seeds)
        # Worklist region sits right after shadow stack, sized to match
        return (
            "  (func $gc_collect\n"
            "    (local $ptr i32)\n"
            "    (local $header i32)\n"
            "    (local $obj_size i32)\n"
            "    (local $scan_ptr i32)\n"
            "    (local $val i32)\n"
            "    (local $wl_base i32)\n"
            "    (local $wl_ptr i32)\n"
            "    (local $wl_end i32)\n"
            "    (local $obj_ptr i32)\n"
            "    (local $free_head i32)\n"
            "    (local $bm_bytes i32)\n"
            "    (local $rs_end i32)\n"
            "    (local $run i32)\n"
            "    (local $end i32)\n"
            "    (local $tail i32)\n"
            "    (local $ck_block i32)\n"
            "    (local $live i32)\n"
            + wrap_locals
            + work_count("collections", ["i32.const 1"], "    ")
            + work_count("walked_bytes", ["global.get $heap_ptr",
                                          "global.get $gc_heap_start",
                                          "i32.sub"], "    ")
            + "\n"
            "    ;; Worklist region: gc_worklist_base .. gc_worklist_end.\n"
            "    ;; #573: bounded by the dedicated worklist-end\n"
            "    ;; constant, not by $gc_heap_start.\n"
            "    global.get $gc_worklist_base\n"
            "    local.set $wl_base\n"
            "    local.get $wl_base\n"
            "    local.set $wl_ptr\n"
            "    global.get $gc_worklist_end\n"
            "    local.set $wl_end\n"
            "\n"
            "    ;; === Phase 0 (#1382): reset the object-base bitmap ===\n"
            "    ;; Transient scratch immediately above $heap_ptr — one bit\n"
            "    ;; per 8-byte heap granule.  $heap_ptr cannot move during a\n"
            "    ;; collection (the only caller allocates after we return),\n"
            "    ;; so the region is stable here and free for the next bump\n"
            "    ;; to reuse afterwards.  Phase 1 fills it as it walks.  The\n"
            "    ;; allocator keeps its room in memory (spec §12.5.4: a\n"
            "    ;; collection allocates no memory), so nothing grows here.\n"
            "    global.get $heap_ptr\n"
            "    global.set $gc_bm_base\n"
            "    global.get $heap_ptr\n"
            "    i64.extend_i32_u\n"
            "    call $gc_heap_need\n"
            "    global.get $heap_ptr\n"
            "    i64.extend_i32_u\n"
            "    i64.sub\n"
            "    i32.wrap_i64\n"
            "    local.set $bm_bytes\n"
            "    global.get $gc_bm_base\n"
            "    i32.const 0\n"
            "    local.get $bm_bytes\n"
            "    memory.fill\n"
            "\n"
            "    ;; === Phase 1: Clear all mark bits ===\n"
            "    global.get $gc_heap_start\n"
            "    local.set $ptr\n"
            "    block $c_done\n"
            "    loop $c_loop\n"
            "      local.get $ptr\n"
            "      global.get $heap_ptr\n"
            "      i32.ge_u\n"
            "      br_if $c_done\n"
            "      ;; Clear mark bit (bit 0)\n"
            "      local.get $ptr\n"
            "      local.get $ptr\n"
            "      i32.load\n"
            "      i32.const -2\n"
            "      i32.and\n"
            "      i32.store\n"
            "      ;; #1382: record body = ptr + 4 as a real object base.\n"
            "      local.get $ptr\n"
            "      i32.const 4\n"
            "      i32.add\n"
            "      call $gc_set_base\n"
            "      ;; Advance: ptr += align_up(size + 4, 8)\n"
            "      local.get $ptr\n"
            "      i32.load\n"
            + header_size("      ")
            + "      i32.const 11\n"
            "      i32.add\n"
            "      i32.const -8\n"
            "      i32.and\n"
            "      local.get $ptr\n"
            "      i32.add\n"
            "      local.set $ptr\n"
            "      br $c_loop\n"
            "    end\n"
            "    end\n"
            "\n"
            + self._emit_gc_unbase_free()
            + "    ;; === Phase 2: Seed worklist from the shadow stack ===\n"
            "    ;; #1510's dirty range starts empty; a root the seed finds no\n"
            "    ;; worklist room for is recorded in it ($gc_seed).\n"
            "    i32.const -1\n"
            "    global.set $gc_rs_lo\n"
            "    i32.const 0\n"
            "    global.set $gc_rs_hi\n"
            "    i32.const 0\n"
            "    global.set $gc_rs_stop\n"
            "    i32.const 0\n"
            "    global.set $gc_rs_stop_off\n"
            "    i32.const 0\n"
            "    global.set $gc_rs_below\n"
            "    ;; #1719: the stack is a chain of chunks from $gc_stack_base.\n"
            "    ;; Mark the heap block of each linked chunk, without scanning\n"
            "    ;; it, so the sweep keeps it: its slots above $gc_sp are no\n"
            "    ;; roots.  Marked before the drain, so no word that names\n"
            "    ;; the block has it scanned.  A rescan of #1510's dirty\n"
            "    ;; range does scan a marked block in its range, a chunk's\n"
            "    ;; too: a stale slot there over-retains for that\n"
            "    ;; collection only (spec 12.5.4, Mark).\n"
            "    global.get $gc_stack_base\n"
            "    local.set $run\n"
            "    block $ck_done\n"
            "    loop $ck_loop\n"
            "      local.get $run\n"
            "      i32.load offset=4\n"
            "      local.tee $ck_block\n"
            "      if\n"
            "        local.get $ck_block\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        local.get $ck_block\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        i32.load\n"
            "        i32.const 1\n"
            "        i32.or\n"
            "        i32.store\n"
            "      end\n"
            "      local.get $run\n"
            "      i32.load\n"
            "      local.tee $run\n"
            "      i32.eqz\n"
            "      br_if $ck_done\n"
            "      br $ck_loop\n"
            "    end\n"
            "    end\n"
            "    ;; The chunk $gc_sp is in: the one whose slots end at or\n"
            "    ;; past it.  Every chunk before it on the chain is full.\n"
            "    global.get $gc_sp\n"
            "    i32.const 1\n"
            "    i32.sub\n"
            f"    i32.const {-wasm_helpers.GC_STACK_CHUNK}\n"
            "    i32.and\n"
            "    local.set $rs_end\n"
            "    global.get $gc_stack_base\n"
            "    local.set $run\n"
            "    block $s_done\n"
            "    loop $s_chunk\n"
            "      ;; The chain ends before the chunk $gc_sp is in: a stack\n"
            "      ;; no push built.  A runtime tripwire.\n"
            "      local.get $run\n"
            "      i32.eqz\n"
            "      if\n"
            "        unreachable\n"
            "      end\n"
            "      local.get $run\n"
            f"      i32.const {wasm_helpers.GC_STACK_CHUNK_HEADER}\n"
            "      i32.add\n"
            "      local.set $scan_ptr\n"
            "      ;; A full chunk's slots end at its end, the current one's\n"
            "      ;; at $gc_sp.\n"
            "      local.get $run\n"
            f"      i32.const {wasm_helpers.GC_STACK_CHUNK}\n"
            "      i32.add\n"
            "      global.get $gc_sp\n"
            "      local.get $run\n"
            "      local.get $rs_end\n"
            "      i32.ne\n"
            "      select\n"
            "      local.set $end\n"
            "      block $s_cdone\n"
            "      loop $s_loop\n"
            "        local.get $scan_ptr\n"
            "        local.get $end\n"
            "        i32.ge_u\n"
            "        br_if $s_cdone\n"
            "        local.get $scan_ptr\n"
            "        i32.load\n"
            "        local.get $wl_ptr\n"
            "        call $gc_seed\n"
            "        local.set $wl_ptr\n"
            "        local.get $scan_ptr\n"
            "        i32.const 4\n"
            "        i32.add\n"
            "        local.set $scan_ptr\n"
            "        br $s_loop\n"
            "      end\n"
            "      end\n"
            "      local.get $run\n"
            "      local.get $rs_end\n"
            "      i32.eq\n"
            "      br_if $s_done\n"
            "      local.get $run\n"
            "      i32.load\n"
            "      local.set $run\n"
            "      br $s_chunk\n"
            "    end\n"
            "    end\n"
            + cell_seeds
            + "\n"
            "    ;; === Phase 2b: Mark — drain, then rescan the drops ===\n"
            "    ;; #1510: a child push that finds the worklist full is\n"
            "    ;; dropped and the object being scanned recorded as dirty\n"
            "    ;; (`_emit_gc_scan`), so the dirty objects' headers lie in\n"
            "    ;; [$gc_rs_lo, $gc_rs_hi] along the allocation chain, the\n"
            "    ;; lowest dirty from word $gc_rs_off.  A round drains the\n"
            "    ;; worklist, then walks the dirty range, scanning each marked\n"
            "    ;; object again, which pushes the children it dropped.\n"
            "    ;; Marking is complete when a drain ends with nothing dirty.\n"
            "    ;; A walk starts on an empty worklist, so it either pushes\n"
            "    ;; nothing, and the next drain ends clean, or gives that\n"
            "    ;; drain an unmarked object to mark: the rounds end.\n"
            "    ;; A drop during a walk stops it there, and its object and\n"
            "    ;; word become the resume point, $gc_rs_stop from\n"
            "    ;; $gc_rs_stop_off: a walk scans that object from that word.\n"
            "    ;; A drop recorded below the resume object lowers the range's\n"
            "    ;; bottom but not the resume point, and raises $gc_rs_below.\n"
            "    ;; The invariant: below the resume object, the only dirty\n"
            "    ;; objects are drops recorded since the walk that set it\n"
            "    ;; stopped, all in [$gc_rs_lo, $gc_rs_below].  It holds at\n"
            "    ;; the stop, the walk's first drop: every dirty object below\n"
            "    ;; it lay in the walk's range, which the walk scanned up to\n"
            "    ;; the stop, jumping only a stretch the invariant left\n"
            "    ;; clean; and the recording keeps it for every drop since.\n"
            "    ;; So a walk jumps from past $gc_rs_below straight to the\n"
            "    ;; resume object.  A walk that stops below the resume object\n"
            "    ;; stops inside [$gc_rs_lo, $gc_rs_below] and keeps both;\n"
            "    ;; one that stops at or above it moves the resume point to\n"
            "    ;; its stop, with nothing below dirty; one that reaches its\n"
            "    ;; range's end leaves nothing pending and clears all three.\n"
            "    ;; The range starts as the seed left it (Phase 2).\n"
            "    block $mk_done\n"
            "    loop $mk_loop\n"
            "      block $m_done\n"
            "      loop $m_loop\n"
            "        ;; Pop from worklist\n"
            "        local.get $wl_ptr\n"
            "        local.get $wl_base\n"
            "        i32.le_u\n"
            "        br_if $m_done\n"
            "        local.get $wl_ptr\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        local.set $wl_ptr\n"
            "        local.get $wl_ptr\n"
            "        i32.load\n"
            "        local.set $obj_ptr\n"
            "        ;; Load header\n"
            "        local.get $obj_ptr\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        i32.load\n"
            "        local.set $header\n"
            "        ;; Compute obj_size early so we can sanity-check it.\n"
            "        local.get $header\n"
            + header_size("        ")
            + "        local.set $obj_size\n"
            + _scan_extent("        ")
            + "        ;; Layer 2 (issue #515): conservative-GC sanity check.\n"
            "        ;; The Phase 2 worklist push only guards on alignment\n"
            "        ;; and range, not on header validity.  A non-pointer i32\n"
            "        ;; in payload data can satisfy those guards, in which\n"
            "        ;; case #1382: the pre-#1382 guard here (skip when\n"
            "        ;;   obj_ptr + obj_size > heap_ptr) existed only to\n"
            "        ;;   stop a false-positive candidate's garbage header\n"
            "        ;;   from driving an out-of-bounds scan and a mark\n"
            "        ;;   store into a random payload word.  It caught only\n"
            "        ;;   the LARGE-size false positive; a candidate whose\n"
            "        ;;   header read as 0 passed it and corrupted live\n"
            "        ;;   data.  Candidates are now validated against the\n"
            "        ;;   object-base bitmap before they are ever enqueued,\n"
            "        ;;   so $obj_ptr is a real body address and $header a\n"
            "        ;;   real header: the bound holds by construction and\n"
            "        ;;   the partial guard is gone (one mechanism).\n"
            "        ;; Already marked? Skip.\n"
            "        local.get $header\n"
            "        i32.const 1\n"
            "        i32.and\n"
            "        if\n"
            "          br $m_loop\n"
            "        end\n"
            + (
                "        local.get $obj_ptr\n"
                "        call $gc_assert_base\n"
                if flag_enabled("VERA_GC_CHECK_MARKS")
                else ""
            )
            + "        ;; Set mark bit\n"
            "        local.get $obj_ptr\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        local.get $header\n"
            "        i32.const 1\n"
            "        i32.or\n"
            "        i32.store\n"
            "        ;; Conservative scan: check every i32-aligned word\n"
            "        i32.const 0\n"
            "        local.set $scan_ptr\n"
            + self._emit_gc_scan("$sc_done", "$sc_drop", "$sc_loop",
                                 "        ")
            + "        br $m_loop\n"
            "      end\n"
            "      end\n"
            "      ;; The worklist is empty.  Nothing dirty: marking is done.\n"
            "      global.get $gc_rs_lo\n"
            "      global.get $gc_rs_hi\n"
            "      i32.gt_u\n"
            "      br_if $mk_done\n"
            "      ;; Walk the dirty range, the first object from its\n"
            "      ;; dropped word, with the range emptied for this walk's\n"
            "      ;; own drops.\n"
            "      global.get $gc_rs_lo\n"
            "      local.set $ptr\n"
            "      global.get $gc_rs_hi\n"
            "      local.set $rs_end\n"
            "      global.get $gc_rs_off\n"
            "      local.set $scan_ptr\n"
            "      i32.const -1\n"
            "      global.set $gc_rs_lo\n"
            "      i32.const 0\n"
            "      global.set $gc_rs_hi\n"
            "      block $rw_done\n"
            "      loop $rw_loop\n"
            "        ;; Past its range's end the walk is complete: nothing it\n"
            "        ;; was given is pending, so no object resumes.\n"
            "        local.get $ptr\n"
            "        local.get $rs_end\n"
            "        i32.gt_u\n"
            "        if\n"
            "          i32.const 0\n"
            "          global.set $gc_rs_stop\n"
            "          i32.const 0\n"
            "          global.set $gc_rs_stop_off\n"
            "          i32.const 0\n"
            "          global.set $gc_rs_below\n"
            "          br $rw_done\n"
            "        end\n"
            "        local.get $ptr\n"
            "        i32.load\n"
            "        local.set $header\n"
            "        ;; Only a marked object can hold a dropped child.\n"
            "        local.get $header\n"
            "        i32.const 1\n"
            "        i32.and\n"
            "        if\n"
            "          local.get $ptr\n"
            "          i32.const 4\n"
            "          i32.add\n"
            "          local.set $obj_ptr\n"
            "          local.get $header\n"
            + header_size("          ")
            + "          local.set $obj_size\n"
            + _scan_extent("          ")
            + "          ;; The resume object is scanned from its word.\n"
            "          local.get $ptr\n"
            "          global.get $gc_rs_stop\n"
            "          i32.eq\n"
            "          if\n"
            "            global.get $gc_rs_stop_off\n"
            "            local.set $scan_ptr\n"
            "          end\n"
            + self._emit_gc_scan("$rs_scan_done", "$rs_scan_drop",
                                 "$rs_scan_loop", "          ")
            + "          ;; A dropped push ends the walk here, the rest of\n"
            "          ;; the range dirty for the next.  A stop at or above\n"
            "          ;; the resume object becomes the resume point, with\n"
            "          ;; nothing below it dirty; a stop below it, inside\n"
            "          ;; [$gc_rs_lo, $gc_rs_below], keeps it.\n"
            "          global.get $gc_rs_lo\n"
            "          global.get $gc_rs_hi\n"
            "          i32.le_u\n"
            "          if\n"
            "            local.get $ptr\n"
            "            global.get $gc_rs_stop\n"
            "            i32.ge_u\n"
            "            if\n"
            "              local.get $ptr\n"
            "              global.set $gc_rs_stop\n"
            "              local.get $scan_ptr\n"
            "              global.set $gc_rs_stop_off\n"
            "              i32.const 0\n"
            "              global.set $gc_rs_below\n"
            "            end\n"
            "            local.get $rs_end\n"
            "            global.set $gc_rs_hi\n"
            "            br $rw_done\n"
            "          end\n"
            "        end\n"
            "        i32.const 0\n"
            "        local.set $scan_ptr\n"
            "        ;; Advance: ptr += align_up(size + 4, 8)\n"
            "        local.get $header\n"
            + header_size("        ")
            + "        i32.const 11\n"
            "        i32.add\n"
            "        i32.const -8\n"
            "        i32.and\n"
            "        local.get $ptr\n"
            "        i32.add\n"
            "        local.set $ptr\n"
            "        ;; Past the highest drop below the resume object nothing\n"
            "        ;; up to that object is dirty: jump to it.  The test for\n"
            "        ;; the resume object comes first, as above it, where a\n"
            "        ;; walk spends its time, nothing more is tested.\n"
            "        local.get $ptr\n"
            "        global.get $gc_rs_stop\n"
            "        i32.lt_u\n"
            "        if\n"
            "          local.get $ptr\n"
            "          global.get $gc_rs_below\n"
            "          i32.gt_u\n"
            "          if\n"
            "            global.get $gc_rs_stop\n"
            "            local.set $ptr\n"
            "          end\n"
            "        end\n"
            "        br $rw_loop\n"
            "      end\n"
            "      end\n"
            "      br $mk_loop\n"
            "    end\n"
            "    end\n"
            "\n"
            + (
                self._emit_phase_2c()
                if wrap_enabled
                else ""
            )
            + "    ;; === Phase 3: Sweep — build free list ===\n"
            "    ;; #2016: a run of adjacent unmarked blocks becomes one free\n"
            "    ;; block ($run is its payload, 0 after a marked block), so\n"
            "    ;; the pieces $alloc_take splits off join their freed\n"
            "    ;; neighbours and a larger request fits again.  The list is\n"
            "    ;; in address order ($tail is its last block), and $alloc's\n"
            "    ;; searches start at its head again ($gc_fl_prev).  Every free\n"
            "    ;; block's header states its whole payload (its span less\n"
            "    ;; the header), the invariant $alloc's fit test reads.\n"
            "    i32.const 0\n"
            "    local.set $free_head\n"
            "    i32.const 0\n"
            "    global.set $gc_fl_prev\n"
            "    i32.const 0\n"
            "    local.set $run\n"
            "    i32.const 0\n"
            "    local.set $tail\n"
            "    i32.const 0\n"
            "    local.set $live\n"
            "    global.get $gc_heap_start\n"
            "    local.set $ptr\n"
            "    block $sw_done\n"
            "    loop $sw_loop\n"
            "      local.get $ptr\n"
            "      global.get $heap_ptr\n"
            "      i32.ge_u\n"
            "      br_if $sw_done\n"
            "      local.get $ptr\n"
            "      i32.load\n"
            "      local.set $header\n"
            "      ;; end = ptr + align_up(size + 4, 8), size = header.size\n"
            "      local.get $header\n"
            + header_size("      ")
            + "      i32.const 11\n"
            "      i32.add\n"
            "      i32.const -8\n"
            "      i32.and\n"
            "      local.get $ptr\n"
            "      i32.add\n"
            "      local.set $end\n"
            "      ;; Is it marked?\n"
            "      local.get $header\n"
            "      i32.const 1\n"
            "      i32.and\n"
            "      if\n"
            "        i32.const 0\n"
            "        local.set $run\n"
            "        ;; It survived: its span counts toward $gc_live\n"
            "        local.get $live\n"
            "        local.get $end\n"
            "        local.get $ptr\n"
            "        i32.sub\n"
            "        i32.add\n"
            "        local.set $live\n"
            "      else\n"
            "        local.get $run\n"
            "        i32.eqz\n"
            "        if\n"
            "          ;; A run starts: it ends the list (payload[0] = 0),\n"
            "          ;; linked from the run before it, or the head\n"
            "          local.get $ptr\n"
            "          i32.const 4\n"
            "          i32.add\n"
            "          local.tee $run\n"
            "          i32.const 0\n"
            "          i32.store\n"
            "          local.get $tail\n"
            "          if\n"
            "            local.get $tail\n"
            "            local.get $run\n"
            "            i32.store\n"
            "          else\n"
            "            local.get $run\n"
            "            local.set $free_head\n"
            "          end\n"
            "          local.get $run\n"
            "          local.set $tail\n"
            "        end\n"
            "        ;; The run reaches end: its header states its whole\n"
            "        ;; payload, end - run, mark clear.  A lone block's too:\n"
            "        ;; its object's size may be up to 7 bytes short of its\n"
            "        ;; span, and $alloc fits by the header.\n"
            "        local.get $run\n"
            "        i32.const 4\n"
            "        i32.sub\n"
            "        local.get $end\n"
            "        local.get $run\n"
            "        i32.sub\n"
            "        i32.const 1\n"
            "        i32.shl\n"
            "        i32.store\n"
            "      end\n"
            "      local.get $end\n"
            "      local.set $ptr\n"
            "      br $sw_loop\n"
            "    end\n"
            "    end\n"
            "    ;; Update global free list head\n"
            "    local.get $free_head\n"
            "    global.set $gc_free_head\n"
            "    ;; What survived, for $alloc's growth rule (spec 12.5.4)\n"
            "    local.get $live\n"
            "    global.set $gc_live\n"
            + work_count("marked_bytes", ["local.get $live"], "    ")
            + "  )"
        )
