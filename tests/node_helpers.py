"""Whether this machine can run a compiled module in the browser harness.

The browser harness (``vera/browser/harness.mjs``) runs under Node.js with
``--experimental-wasm-exnref``, which Vera's ``Exn<T>`` lowering needs.  A
Node.js on ``PATH`` that does not take the flag (Node 18, say) exits before
it loads the module, so a test that asks only whether ``node`` exists fails
there instead of skipping.  This module asks once, by starting Node with the
flag, and every test file that runs the harness reads the answer from here.
"""
from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

NEEDS_NODE_REASON = "Node.js not available or lacks --experimental-wasm-exnref support"


def _node_supports_exnref() -> bool:
    """Whether the ``node`` on ``PATH`` starts with ``--experimental-wasm-exnref``."""
    if NODE is None:
        return False
    try:
        proc = subprocess.run(
            [NODE, "--experimental-wasm-exnref", "-e", "0"],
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
