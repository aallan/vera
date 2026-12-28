"""The host's random bits: ``vera.random_bits``, the one import behind the
``Random`` effect (#465, #1502) and the key of a module's `String` hash
(#1736).

Extracted from `execute()` in `vera/codegen/api.py` (#421); stateless --
`register_random` defines and registers the host callback on the linker.
What an integer, a float or a boolean some bits make is the module's
(``vera/library/random.vera``).
"""

from __future__ import annotations

import os
import struct

import wasmtime


def random_word() -> int:
    """64 bits from the operating system's random source, as the signed
    integer an ``i64`` holds."""
    word: int = struct.unpack("<q", os.urandom(8))[0]
    return word


def register_random(linker: wasmtime.Linker) -> None:
    """Register ``vera.random_bits``: a fresh word at each call."""
    def host_random_bits(_caller: wasmtime.Caller) -> int:
        return random_word()

    linker.define_func(
        "vera", "random_bits",
        wasmtime.FuncType([], [wasmtime.ValType.i64()]),
        host_random_bits, access_caller=True,
    )
