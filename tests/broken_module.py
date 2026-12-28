"""How a test makes a host binding fail: a compiled module, broken.

No Vera expression makes a host binding refuse its argument, because every
argument domain of a host operation is a precondition the module checks
itself (#1502).  A binding fails only where a runtime invariant of the module
is broken, so a test compiles a program, edits the module's text and
assembles it again (:func:`broken`).  The edits are here too, and so is
:data:`WITHOUT_ALLOCATOR`, the one that makes every binding that allocates
fail as `host_error` on both hosts.
"""

from __future__ import annotations

import dataclasses
import re
from collections.abc import Callable

import wasmtime

from vera.codegen.api import CompileResult

#: An edit of a module's text.
Edit = Callable[[str], str]


def replaced(pattern: str, replacement: str) -> Edit:
    """The module text with the first match of *pattern* replaced; a module
    without one is the test's own error."""
    def edit(wat: str) -> str:
        edited, n = re.subn(pattern, replacement, wat, count=1)
        assert n == 1, f"the module has no {pattern!r}"
        return edited
    return edit


def dropped(line: str) -> Edit:
    """The module text without *line*."""
    return replaced(re.escape(line), "")


def forged_args(call: str, *args: int) -> Edit:
    """The module text with the i32 arguments of the first ``call`` replaced
    by *args*."""
    pushes = "".join(f"    i32.const {a}\n" for a in args)
    return replaced(re.escape(f"    call {call}\n"),
                    "    drop\n" * len(args) + pushes + f"    call {call}\n")


#: The module keeps its allocator and no longer exports it: the module's own
#: allocations work, and a host binding's first one fails inside the binding.
WITHOUT_ALLOCATOR = dropped('  (export "vera.alloc" (func $alloc))\n')


def broken(result: CompileResult, edit: Edit) -> CompileResult:
    """*result* with its module's text edited and assembled again."""
    wat = edit(result.wat)
    return dataclasses.replace(
        result, wat=wat, wasm_bytes=bytes(wasmtime.wat2wasm(wat)))
