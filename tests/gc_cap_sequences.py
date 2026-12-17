"""Seeded allocation sequences, and the harness that runs them on the
module's own allocator, for `tests/test_gc_cap_contract_1731.py`.

A sequence is drawn from its seed alone: a heap start (the harness
program's data segment moves the shadow stack, and the heap after it, by
16 KiB steps, one of them to a page boundary), the pages grown before it
starts, and a list of operations.  An operation allocates a block of a
size drawn from five bands (small, medium, a page give or take a few
bytes, sizes whose spans meet a freed block's at the free list's split
threshold, and blocks past 64 KiB), keeping it as a root or dropping it at
once; drops one root; or drops every root.

The harness module is the program's own, compiled with the work counters
(`VERA_WORK_COUNTERS`), with a few lines spliced in to observe it: a flag
set around every `call $gc_collect`, so a trap inside a collection leaves
it set; and exports of `$gc_live`, `$gc_heap_start` and the shadow stack's
base.  The harness writes a stamp into every block it keeps, a value no
heap address has, and reads them all back at the end: that is a run's
output.
"""

from __future__ import annotations

import random
import re
import struct
from collections.abc import Callable
from dataclasses import dataclass, field

import wasmtime

from vera.runtime import runtime_export
from vera.trap_registry import TRAP_KINDS
from vera.wasm.helpers import WORK_COUNTERS

PAGE = 65536
HEAP_EXHAUSTED = TRAP_KINDS["heap_exhausted"].code

#: The bytes of string data the harness program holds, by heap start: the
#: heap then starts at 98304, 114688, 131072 (a page boundary, so memory
#: holds no byte past it at instantiation) and 147456.
PADS = (0, 20000, 36000, 52000)

#: The shadow stack's first chunk: an 8-byte header, then its slots
#: (spec §12.5.1).  A sequence keeps far fewer roots than it has slots.
CHUNK_HEADER = 8
MAX_ROOTS = 400


def span(size: int) -> int:
    """The bytes a block of payload *size* spans: header and alignment."""
    return (size + 11) & -8


def harness_source(pad: int) -> str:
    """The harness program: it allocates (so the module holds the
    allocator and exports `vera.alloc`), and holds *pad* bytes of data."""
    text = "x" * pad
    return ("public fn main(-> @Int)\n  requires(true)\n  ensures(true)\n"
            "  effects(pure)\n"
            f'{{ array_reverse([1, 2, 3])[0] + string_length("{text}") }}\n')


_COLLECT_CALL = re.compile(r"^([ \t]*)call \$gc_collect\n", re.M)


def instrumented(wat: str) -> str:
    """*wat* with the observations spliced in (module docstring)."""
    wat, calls = _COLLECT_CALL.subn(
        lambda m: (f"{m[1]}i32.const 1\n{m[1]}global.set $seq_in_gc\n"
                   f"{m[1]}call $gc_collect\n"
                   f"{m[1]}i32.const 0\n{m[1]}global.set $seq_in_gc\n"), wat)
    assert calls >= 1, "the module never collects"
    wat = wat.rstrip()
    assert wat.endswith(")")
    return wat[:-1] + (
        '  (global $seq_in_gc (export "seq.in_gc") (mut i32) (i32.const 0))\n'
        '  (export "seq.stack_base" (global $gc_stack_base))\n'
        '  (export "seq.heap_start" (global $gc_heap_start))\n'
        '  (export "seq.live" (global $gc_live))\n)')


@dataclass(frozen=True)
class Sequence:
    seed: int
    pad: int
    spare: int
    ops: tuple[tuple[str, int, int], ...]
    """("alloc", size, kept 0/1), ("drop", index, 0), ("clear", 0, 0)."""


def _size(rng: random.Random, dropped: list[int]) -> int:
    band = rng.random()
    if band < 0.40:
        return rng.randrange(0, 801)
    if band < 0.60:
        return rng.randrange(801, 20001)
    if band < 0.75:
        # A page give or take a few bytes, and a page less the header.
        return rng.choice((PAGE, PAGE - 4, PAGE - 12)) + rng.randrange(-16, 17)
    if band < 0.90 and dropped:
        # A span equal to a freed block's, or a minimal block (8 bytes)
        # short of it, or one past it: the split's threshold (#2016).
        return max(0, rng.choice(dropped) + rng.choice((-12, -8, -4, 0, 4, 8)))
    return rng.randrange(PAGE + 1, 5 * PAGE)


def sequence(seed: int) -> Sequence:
    """Seed *seed*'s sequence."""
    rng = random.Random(seed)
    pad = PADS[seed % len(PADS)]
    spare = rng.randrange(0, 4)
    ops: list[tuple[str, int, int]] = []
    kept: list[int] = []
    dropped: list[int] = []
    for _ in range(rng.randrange(30, 121)):
        op = rng.random()
        if op < 0.70 or not kept:
            size = _size(rng, dropped)
            keep = int(rng.random() < 0.45 and len(kept) < MAX_ROOTS)
            ops.append(("alloc", size, keep))
            (kept if keep else dropped).append(size)
        elif op < 0.97:
            i = rng.randrange(len(kept))
            ops.append(("drop", i, 0))
            dropped.append(kept.pop(i))
        else:
            ops.append(("clear", 0, 0))
            dropped.extend(kept)
            kept.clear()
    return Sequence(seed, pad, spare, tuple(ops))


@dataclass(frozen=True)
class Trap:
    """What the harness saw when an allocation trapped."""

    size: int
    code: int | None
    """The kind code the `vera.trap` signal carried; None: no signal."""
    in_collection: bool
    collections: int
    """Collections the trapping allocation started."""
    need: int
    """Where memory must end for its bump: `$heap_ptr` plus its span,
    plus the bitmap's room (the test's own oracle computes this)."""
    memory: int
    """The memory's end at the trap."""


@dataclass
class Outcome:
    completed: bool
    pages: int
    """The pages memory ended with (at the trap, for one that trapped)."""
    start_pages: int = 0
    """The pages memory held when the sequence started."""
    returned: list[int] = field(default_factory=list)
    output: tuple[int, ...] = ()
    """The stamps read back from the kept blocks at the end."""
    expected: tuple[int, ...] = ()
    work: dict[str, int] = field(default_factory=dict)
    live_max: int = 0
    heap_start: int = 0
    heap_ptr: int = 0
    trap: Trap | None = None


def stamp(seed: int, i: int) -> int:
    """The stamp the *i*-th allocation's block gets: at or above 2^31,
    which no heap address is, so the conservative scan follows none."""
    return 0x80000000 | ((seed * 7919 + i * 104729) & 0x7FFFFFFF)


class Harness:
    """The harness module for each heap start, compiled once by
    *compile_wat* (a program's source to its WAT, with the counters)."""

    def __init__(self, compile_wat: Callable[[str], str],
                 need: Callable[[int, int], int]) -> None:
        config = wasmtime.Config()
        config.wasm_exceptions = True
        self.engine = wasmtime.Engine(config)
        self._compile = compile_wat
        self._need = need
        self._modules: dict[int, wasmtime.Module] = {}
        self.wats: dict[int, str] = {}

    def module(self, pad: int) -> wasmtime.Module:
        if pad not in self._modules:
            self.wats[pad] = self._compile(harness_source(pad))
            self._modules[pad] = wasmtime.Module(
                self.engine, instrumented(self.wats[pad]))
        return self._modules[pad]

    def run(self, seq: Sequence, cap_pages: int | None) -> Outcome:
        """*seq* on a fresh instance, its memory capped at *cap_pages*
        (none: uncapped)."""
        store = wasmtime.Store(self.engine)
        if cap_pages is not None:
            store.set_limits(memory_size=cap_pages * PAGE)
        linker = wasmtime.Linker(self.engine)
        signals: list[int] = []
        linker.define_func(
            "vera", "trap", wasmtime.FuncType([wasmtime.ValType.i32()] * 3, []),
            lambda code, _ptr, _len: signals.append(code))
        try:
            exports = linker.instantiate(store, self.module(seq.pad)).exports(store)
        except wasmtime.WasmtimeError:  # a cap below the module's own memory
            return Outcome(False, 0)
        memory = exports["vera.memory"]
        alloc, sp = exports["vera.alloc"], exports["vera.gc_sp"]
        first = exports["seq.stack_base"].value(store) + CHUNK_HEADER
        out = Outcome(False, 0, heap_start=exports["seq.heap_start"].value(store))
        counters = {name: exports[runtime_export("work." + name)]
                    for name in WORK_COUNTERS}

        def pages() -> int:
            return memory.data_len(store) // PAGE

        if seq.spare:
            try:
                memory.grow(store, seq.spare)
            except wasmtime.WasmtimeError:  # a cap below the spare pages
                return out
        out.start_pages = pages()
        roots: list[tuple[int, int]] = []  # (pointer, stamp)

        def keep() -> None:
            for i, (root, _) in enumerate(roots):
                memory.write(store, struct.pack("<I", root), first + 4 * i)
            sp.set_value(store, first + 4 * len(roots))

        keep()
        for i, (kind, a, b) in enumerate(seq.ops):
            if kind == "alloc":
                before = counters["collections"].value(store)
                top = exports["vera.heap_ptr"].value(store)
                try:
                    ptr = alloc(store, a)
                except wasmtime.Trap:
                    out.trap = Trap(
                        a, signals[-1] if signals else None,
                        bool(exports["seq.in_gc"].value(store)),
                        counters["collections"].value(store) - before,
                        self._need(out.heap_start, top + span(a)),
                        memory.data_len(store))
                    break
                out.returned.append(ptr)
                out.live_max = max(out.live_max, exports["seq.live"].value(store))
                if b:
                    tag = stamp(seq.seed, i)
                    if a >= 4:
                        memory.write(store, struct.pack("<I", tag), ptr)
                    roots.append((ptr, tag if a >= 4 else 0))
                    keep()
            elif kind == "drop":
                # Modulo the roots there are, so a shrunk sequence (one
                # with operations taken out) still reads as one.
                if roots:
                    roots.pop(a % len(roots))
                    keep()
            else:
                roots.clear()
                keep()
        else:
            out.completed = True
            out.expected = tuple(tag for _, tag in roots)
            out.output = tuple(
                struct.unpack("<I", memory.read(store, p, p + 4))[0] if tag else 0
                for p, tag in roots)
        out.pages = pages()
        out.heap_ptr = exports["vera.heap_ptr"].value(store)
        out.work = {name: c.value(store) for name, c in counters.items()}
        return out
