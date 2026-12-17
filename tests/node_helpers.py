"""Whether this machine can run a compiled module in the browser harness.

The browser harness (``vera/browser/harness.mjs``) runs under Node.js with
``--experimental-wasm-exnref``, which Vera's ``Exn<T>`` lowering needs.  A
Node.js on ``PATH`` that does not take the flag (Node 18, say) exits before
it loads the module, so a test that asks only whether ``node`` exists fails
there instead of skipping.  This module asks once, by starting Node with the
flag, and every test file that runs Node reads the answer from here: where
Node is (:data:`NODE`), whether it can run the harness (:data:`HAS_EXNREF`,
:data:`needs_node`), and the command line that runs it
(:func:`harness_command`, :func:`node_command`).  ``tests/test_node_probe_home.py``
holds every other test file to that.
"""
from __future__ import annotations

import shutil
import subprocess
from collections.abc import Sequence
from os import PathLike
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

#: The flag every run of a compiled module under Node takes: Vera's
#: ``Exn<T>`` lowering needs WebAssembly exception references.
EXNREF_FLAG = "--experimental-wasm-exnref"

NEEDS_NODE_REASON = "Node.js not available or lacks --experimental-wasm-exnref support"


def _node_supports_exnref() -> bool:
    """Whether the ``node`` on ``PATH`` starts with ``--experimental-wasm-exnref``."""
    if NODE is None:
        return False
    try:
        proc = subprocess.run(
            [NODE, EXNREF_FLAG, "-e", "0"],
            capture_output=True, timeout=5,
            check=False,
        )
        return proc.returncode == 0
    except Exception:  # noqa: BLE001 — any failure means the node feature is unavailable
        return False


#: The probe's answer, taken once when the module is first imported.
HAS_EXNREF = _node_supports_exnref()

#: Skip a test that runs the browser harness where Node cannot run it.
needs_node = pytest.mark.skipif(not HAS_EXNREF, reason=NEEDS_NODE_REASON)


def node_command(script: str | PathLike[str], *args: str,
                 flags: Sequence[str] = ()) -> list[str]:
    """The command line that runs *script* under the ``node`` on ``PATH``,
    with Node's own *flags* before it and *args* after it."""
    return [NODE or "node", *flags, str(script), *args]


def harness_command(wasm: str | PathLike[str], *args: str,
                    flags: Sequence[str] = (),
                    harness: str | PathLike[str] = HARNESS) -> list[str]:
    """The command line that runs the compiled module *wasm* in the browser
    harness (or a copy of it at *harness*): :data:`EXNREF_FLAG` and any
    further Node *flags*, then the harness's own *args* (``--fn``, ``--``)."""
    return node_command(harness, str(wasm), *args, flags=(EXNREF_FLAG, *flags))
