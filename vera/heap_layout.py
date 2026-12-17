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
