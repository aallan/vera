"""Single home for the UTF-8 "safe decode" invariant (#589).

Vera strings live in WASM linear memory as ``(ptr, len)`` pairs.  A corrupt pair
— produced by an upstream codegen bug, e.g. the captured-Array-indexing-in-closure
bug (#588) that shipped garbage String pointers — must **never** surface as a raw
Python ``UnicodeDecodeError`` escaping wasmtime's trampoline as a "python
exception" cause.  That would give a user program a 30-line Python traceback,
violating the WasmTrapError contract (#516 / #522 / #547): a user-level program
never produces a Python traceback regardless of what it does.

Every site that decodes a program's bytes to ``str`` routes through this
module, so the ``errors="replace"`` invariant has one home rather than a copy
per site.  The two WASM-memory string readers in ``vera/runtime/heap.py``,
``_read_wasm_string`` and ``_read_string_export``, reach
:func:`safe_utf8_decode` through ``_slice_and_decode``, which resolves the
``data_ptr`` and slices the region.  What a program writes with ``IO.print``
and ``IO.stderr`` is captured as bytes and never decoded on its way to a
stream (``vera/runtime/output.py``); :func:`safe_utf8_decode` is what makes
the captured bytes the text a caller reads, and :func:`chunk_decoder` makes
the same text of them a piece at a time, for a live stream that takes only
text (#1731).
"""

from __future__ import annotations

import codecs
from collections.abc import Callable


def safe_utf8_decode(data: bytes | bytearray) -> str:
    """Decode ``data`` as UTF-8, mapping invalid bytes to U+FFFD.

    Uses ``errors="replace"`` so corrupt bytes surface as the U+FFFD replacement
    character rather than raising ``UnicodeDecodeError`` — the single #589
    invariant every WASM-memory decode site depends on.
    """
    return data.decode("utf-8", errors="replace")


def chunk_decoder() -> Callable[[bytes], str]:
    """:func:`safe_utf8_decode` for bytes that arrive in pieces: each call
    returns the text its piece completes, and keeps the bytes of a character
    the piece ends inside for the next call."""
    return codecs.getincrementaldecoder("utf-8")(errors="replace").decode
