"""The layout of a compiled module's function table (#1739).

A WebAssembly function called through an index is an entry of the module's
function table.  Two kinds of function are: a lifted closure, whose index
its closure struct stores (spec 11.10), and, in a `--target wasi-p2`
component, each host operation, which the adapter module writes into the
table the core module exports (spec 13.2).  They share one table, because a
host may admit only one for each module: `wasmtime serve`'s pooling
allocator does.

The closures come first, so an index a closure struct stores is the same on
every target.  Which closure has which position is settled before this, by
`CodeGenerator._merge_surviving_records` (#1795).

`FunctionTable` is the one place that turns a closure's position or a host
operation's slot into an index, sizes the table and writes its text.
`assembly.py` writes the core module's table through it, and `wasi.py`
extends that table through it.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass

#: A table a module's text defines, and the one form a core module's takes.
_TABLE_LINE = "  (table "
_CORE_TABLE_RE = re.compile(r"^  \(table (\d+) funcref\)$")


@dataclass(frozen=True)
class FunctionTable:
    """*closures* lifted closures, then *op_slots* host-operation slots."""

    closures: int
    op_slots: int = 0

    @property
    def size(self) -> int:
        return self.closures + self.op_slots

    def op_index(self, slot: int) -> int:
        """The index of the host operation in *slot*."""
        if not 0 <= slot < self.op_slots:
            raise RuntimeError(
                f"host-operation slot {slot} is outside the function "
                f"table's {self.op_slots}")
        return self.closures + slot

    def core_fields(self, closures: Sequence[str]) -> list[str]:
        """A core module's table and the segment that fills it with the
        lifted functions *closures* names, in position order."""
        return [
            f"  (table {self.size} funcref)",
            f"  (elem (i32.const 0) func {' '.join(closures)})",
        ]

    def exported(self) -> str:
        """The table of a component's core module, which its adapter fills
        from the first host operation's index."""
        return (
            f'  (table $wasi_tbl (export "vera.wasi_tbl") '
            f"{self.size} {self.size} funcref)")

    def imported(self) -> str:
        """The adapter's import of that table."""
        return f'  (import "env" "tbl" (table {self.size} funcref))'

    def op_segment(self, slot: int, function: str) -> str:
        """The adapter's segment writing *function* at *slot*'s index."""
        return f"  (elem (i32.const {self.op_index(slot)}) func {function})"


def extend_core_table(
    fields: Sequence[str], op_slots: int,
) -> tuple[list[str], FunctionTable]:
    """A core module's *fields* without the table they define, if they hold
    one, and the table that takes its place: the same closures, at the
    same indices, then *op_slots* host operations."""
    kept: list[str] = []
    closures: int | None = None
    for line in fields:
        if not line.startswith(_TABLE_LINE):
            kept.append(line)
            continue
        m = _CORE_TABLE_RE.match(line)
        if m is None or closures is not None:
            raise RuntimeError(
                f"unexpected function table in the core module: "
                f"{line.strip()}; a core module defines at most one, as "
                "vera/codegen/function_table.py writes it")
        closures = int(m.group(1))
    return kept, FunctionTable(closures or 0, op_slots)
