"""The heap's fixed sizes, written once (#1502).

``$alloc`` (``vera/codegen/assembly.py``) stores a block's size in its
header shifted left one bit, beside the mark bit, so a request of
:data:`ALLOC_REQUEST_LIMIT` bytes or more has no header and is refused as
``heap_exhausted`` (spec §12.5.2).  A built-in whose result's size its
arguments decide states that limit as its declared ``requires``
(``vera/builtins.py``), so the clause the verifier proves and the check the
call compiles are written from this one number.

:data:`ELEMENT_BYTES` is the size of one array element held inline: an
``Array<Int>``'s element is the eight bytes of an ``i64``, so a range of
``n`` elements asks for ``8 n`` bytes.
"""

from __future__ import annotations

from collections.abc import Mapping

#: The smallest ``$alloc`` request no heap holds: 2^31 bytes.
ALLOC_REQUEST_LIMIT = 2 ** 31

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
#: array's backing store.  A pair (`String`, `Array<T>`) is eight bytes, and
#: any other type a four-byte pointer; those are code generation's
#: (``_element_mem_size``).
ELEMENT_BYTES: Mapping[str, int] = {
    "Int": 8,
    "Nat": 8,
    "Float64": 8,
    "Bool": 1,
    "Byte": 1,
}
