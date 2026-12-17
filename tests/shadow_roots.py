"""The roots a program's GC shadow stack holds at its deepest (#1719).

The shadow stack is a chain of chunks the module links as it grows, and it
keeps every chunk it links, so the chain's length after a run bounds the
deepest the stack went.  At `PROBE_CHUNK` bytes a chunk holds `SLOTS` roots:
a run that linked `k` chunks beyond the static one held more than
`SLOTS * k` roots at its deepest and at most `SLOTS * (k + 1)`.

Divided by a recursion's depth, that is the roots one frame holds, the
quantity #1322's and #1371's instruments compare: they measured it as the
depth at which a fixed 4,096-root stack ran out, which no longer exists.
At `DEPTH` frames the chunk's granularity and the outermost frames' own
roots move the ratio by well under half a root, so it rounds to the count.
"""
from __future__ import annotations

from collections.abc import Callable

import wasmtime

from tests import pipeline
from vera.wasm import helpers

#: Bytes a chunk takes in a probe: small, so the chain resolves the peak.
PROBE_CHUNK = 64
#: The roots a probe chunk holds.
SLOTS = (PROBE_CHUNK - helpers.GC_STACK_CHUNK_HEADER) // 4
#: The recursion depth a frame's roots are measured at.
DEPTH = 2000


def peak_roots(source: str, fn: str = "main", args: list[int] | None = None) -> int:
    """The most roots *source*'s shadow stack can have held running *fn*:
    `SLOTS` times the chunks its chain holds when the run ends, or 0 for a
    module with no collector.  The run must complete; a trap is a failure
    of the program, not a measurement."""
    seen: list[tuple[wasmtime.Store, wasmtime.Instance]] = []
    real = wasmtime.Linker.instantiate

    def instantiate(self: wasmtime.Linker, store: wasmtime.Store,
                    module: wasmtime.Module) -> wasmtime.Instance:
        inst = real(self, store, module)
        seen.append((store, inst))
        return inst

    shipped = helpers.GC_STACK_CHUNK
    helpers.GC_STACK_CHUNK = PROBE_CHUNK
    wasmtime.Linker.instantiate = instantiate  # type: ignore[method-assign]
    try:
        compiled = pipeline.compile(source, file="probe.vera")
        assert compiled.ok, [d.description[:200] for d in compiled.errors]
        ran = pipeline.run(compiled, fn, args or [], capture_stderr=False)
    finally:
        wasmtime.Linker.instantiate = real  # type: ignore[method-assign]
        helpers.GC_STACK_CHUNK = shipped
    assert ran.trap is None, f"the probe did not run to its end: {ran.trap!r}"
    wat = compiled.result.wat
    if "(global $gc_stack_base " not in wat:
        # A module that never allocates has no collector and no stack.
        return 0
    store, inst = seen[-1]
    memory = inst.exports(store)["vera.memory"]
    assert isinstance(memory, wasmtime.Memory)
    base = int(wat.split("(global $gc_stack_base i32 (i32.const ", 1)[1].split(")", 1)[0])
    chunks, at = 1, base
    while (nxt := int.from_bytes(memory.read(store, at, at + 4), "little")) != 0:
        chunks, at = chunks + 1, nxt
    return SLOTS * chunks


def roots_per_frame(make_source: Callable[[int], str]) -> int:
    """The roots one frame of *make_source*'s recursion holds: the peak at
    `DEPTH` frames over `DEPTH`, rounded."""
    return round(peak_roots(make_source(DEPTH)) / DEPTH)
