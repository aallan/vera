"""The heap's fixed sizes, written once (#1502).

``$alloc`` (``vera/codegen/assembly.py``) stores a block's size in its
header shifted left one bit, beside the mark bit, so a request of
:data:`ALLOC_REQUEST_LIMIT` bytes or more has no header and is refused as
``heap_exhausted`` (spec §12.5.2).  A built-in whose result's size its
arguments decide states that limit as its declared ``requires``
(``vera/builtins.py``), so the clause the verifier proves and the check the
call compiles are written from this one number.

:func:`element_bytes` is the size of one array element: an
``Array<Int>``'s element is the eight bytes of an ``i64``, so a range of
``n`` elements asks for ``8 n`` bytes, and :func:`length_limit` is the
length no array of such elements reaches.
"""

from __future__ import annotations

from collections.abc import Mapping

#: The smallest ``$alloc`` request no heap holds: 2^31 bytes.
ALLOC_REQUEST_LIMIT = 2 ** 31

# The block header (spec §12.5.2), the i32 at a block's payload address
# less 4.  Its bits 1-31 hold the payload's size rounded up to a whole
# word, shifted left one bit, so the size's two low bits, which are 0, sit
# at header bits 1 and 2:
#
#   bit 0      HEADER_MARK, the collector's mark
#   bit 1      HEADER_EXTENDABLE, set on a block `$extend` made
#   bit 2      0
#   bits 3-31  the payload's size in words
#
# The collector reads a size only to bound the words it scans (each word
# at an offset below the size) and to step to the next block (the span,
# ``align_up(size + 4, 8)``), and a size rounded up to a word gives both
# the same answers as the exact size: so the two bits are free, and every
# reader takes the size as ``(header & ~HEADER_LOW_BITS) >> 1``.

#: The collector's mark bit.
HEADER_MARK = 1

#: The bit `$extend` sets on a block it makes (an extendable block).
HEADER_EXTENDABLE = 2

#: The header's bits that are not the size: the mark, the flag and bit 2.
HEADER_LOW_BITS = 7

#: The unit a header records a payload size in: one word.
HEADER_SIZE_UNIT = 4


def header_of_size(size: int) -> int:
    """The header `$alloc` writes for a request of *size* bytes, unmarked."""
    return ((size + HEADER_SIZE_UNIT - 1) << 1) & ~HEADER_LOW_BITS


def header_size(header: int) -> int:
    """The payload size, in bytes, a *header* records."""
    return (header & ~HEADER_LOW_BITS) >> 1

# An extendable block (spec §12.5.2) holds a string's bytes or an
# array's elements and, in its last word, the number of those bytes some
# value holds, its used length:
#
#   payload + 0          the value's bytes, `used` of them
#   payload + used       spare capacity, never read
#   payload + capacity   the used length, an i32
#
# with ``capacity`` the payload's size less EXTEND_TRAILER, a multiple of
# a word.  `$extend` (``vera/codegen/assembly.py``) is the only code that
# writes a used length or sets HEADER_EXTENDABLE; every other block is
# one whose values fill it, and `$extend` copies the first time it extends
# one of those.

#: The bytes an extendable block's used length takes.
EXTEND_TRAILER = 4

#: What `$extend` multiplies the bytes by when it extends, past its
#: capacity, the value an extendable block was last extended to.
EXTEND_GROWTH = 2

#: The bit a wrapper ADT sets on the host handle it stores (#578), so the
#: collector's conservative scan, which follows only heap addresses, never
#: reads the handle as one.
HANDLE_TAG = 1 << 31

#: What an unwrap ANDs a stored handle with to clear :data:`HANDLE_TAG` and
#: recover the raw handle the host store issued.
HANDLE_MASK = HANDLE_TAG - 1

#: The address the heap stays below (``$alloc``'s ceiling guard): no heap
#: address carries :data:`HANDLE_TAG`.  It equals
#: :data:`ALLOC_REQUEST_LIMIT` by coincidence of two layouts, the header's
#: shifted size and the handle's tag bit, and follows from the second.
HEAP_CEILING = HANDLE_TAG

#: The bytes one element of each inline-held element type takes in an
#: array's backing store.  Every other element is a pair or a pointer
#: (:func:`element_bytes`).
ELEMENT_BYTES: Mapping[str, int] = {
    "Int": 8,
    "Nat": 8,
    "Float64": 8,
    "Bool": 1,
    "Byte": 1,
}

#: The bytes a (pointer, length) pair element takes: a `String` or an
#: `Array<T>` held in an array.
PAIR_BYTES = 8

#: The bytes any other element takes: a four-byte heap pointer.
POINTER_BYTES = 4


def is_pair_name(name: str) -> bool:
    """Whether the built-in element type *name* (resolved: an alias
    followed, a ``Future`` stripped) is held as a (pointer, length) pair.
    Code generation asks it only of a name no data type of the program
    declares (``InferenceMixin._is_pair_element_type``)."""
    return name in ("String", "Array") or name.startswith("Array<")


def element_bytes(name: str, *, pair: bool) -> int:
    """The bytes one element of the resolved type *name* takes in an
    array's backing store, *pair* saying whether it is held as a pair.

    The one table of element sizes: code generation lays an array out
    with it (``InferenceMixin._element_mem_size``) and the verifier bounds
    an array's length with it (``SmtContext._get_length_fn``)."""
    size = ELEMENT_BYTES.get(name)
    if size is not None:
        return size
    return PAIR_BYTES if pair else POINTER_BYTES


#: The fewest bytes any element takes, so the weakest length bound: the
#: one stated of an array whose element's size the verifier cannot tell.
MIN_ELEMENT_BYTES = min(*ELEMENT_BYTES.values(), PAIR_BYTES, POINTER_BYTES)


def length_limit(size: int) -> int:
    """The fewest elements of *size* bytes each that no array holds: the
    smallest ``n`` with ``n * size >= ALLOC_REQUEST_LIMIT``.

    An array that is not empty lies in one block `$alloc` handed out, every
    producer asks for at least ``length * size`` bytes for it through
    ``$alloc_n``, ``$extend`` or a host's ``alloc`` (spec §12.5.2), and
    `$alloc` refuses a request of ``ALLOC_REQUEST_LIMIT`` bytes or more, so
    its length is below this.  An empty array's length, 0, is below it
    too, whether or not it has a block.  The verifier states it of every
    array (``SmtContext._get_length_fn``), with the size the array's sort
    fixes or :data:`MIN_ELEMENT_BYTES`, and `array_range`'s domain bounds
    its count by it (``vera.builtins``)."""
    return -(-ALLOC_REQUEST_LIMIT // size)
