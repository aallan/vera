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

import json
import shutil
import subprocess
from collections.abc import Sequence
from os import PathLike
from pathlib import Path

import pytest

from vera.codegen import CompileResult
from vera.codegen.api import host_arguments, parameters_taken
from vera.types import wasm_representation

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


#: The longest command line a test may start Node with, in characters as
#: Windows joins them (:func:`subprocess.list2cmdline`).  Windows refuses a
#: command line over 32,767 characters (``WinError 206``); this bound is
#: well under that, so a test that would fail there fails on every
#: platform.  Data larger than a few arguments goes in a file:
#: :func:`run_harness` takes *stdin* that way.
COMMAND_LINE_LIMIT = 8_000


def node_command(script: str | PathLike[str], *args: str,
                 flags: Sequence[str] = ()) -> list[str]:
    """The command line that runs *script* under the ``node`` on ``PATH``,
    with Node's own *flags* before it and *args* after it, refused when it
    is longer than :data:`COMMAND_LINE_LIMIT`."""
    command = [NODE or "node", *flags, str(script), *args]
    length = len(subprocess.list2cmdline(command))
    assert length <= COMMAND_LINE_LIMIT, (
        f"a Node command line of {length} characters: Windows refuses one over "
        f"32,767 (WinError 206), and tests hold theirs to {COMMAND_LINE_LIMIT}; "
        "hand the data to Node in a file (run_harness's stdin=)")
    return command


def harness_command(wasm: str | PathLike[str], *args: str,
                    flags: Sequence[str] = (),
                    harness: str | PathLike[str] = HARNESS) -> list[str]:
    """The command line that runs the compiled module *wasm* in the browser
    harness (or a copy of it at *harness*): :data:`EXNREF_FLAG` and any
    further Node *flags*, then the harness's own *args* (``--fn``, and
    :func:`fn_call`'s)."""
    return node_command(harness, str(wasm), *args, flags=(EXNREF_FLAG, *flags))


def fn_call(wasm: str | PathLike[str], result: CompileResult, fn: str,
            args: Sequence[int | float | str] | None = None,
            raw_args: Sequence[str] | None = None) -> list[str]:
    """The harness's own arguments that call *fn* of *result*, the module
    written to *wasm*, with *args*, or with what *raw_args* write, both as
    ``vera.codegen.execute`` takes them.

    :func:`vera.codegen.api.host_arguments` reads and checks them, as it does
    for ``vera run``, so a call that command refuses raises
    ``ArgumentRefusal`` here and starts no Node.  The harness is given the
    values, in a file beside the module.  It refuses the text of a
    ``String``, with status 2: the browser runtime cannot pass one (#2136)."""
    values = host_arguments(result, fn, args, raw_args)
    encoded: list[object] = []
    for (_, declared), value in zip(
            parameters_taken(result, fn), values, strict=True):
        if isinstance(value, bytes):
            encoded.append(value.decode("utf-8"))
        elif wasm_representation(declared) == "i64":
            assert isinstance(value, int)
            encoded.append({"i64": str(int(value))})
        else:
            assert isinstance(value, (int, float))
            # A `bool` is an int here and a `true` in JSON.
            encoded.append(int(value) if isinstance(value, bool) else value)
    path = Path(wasm).with_name(Path(wasm).name + ".args.json")
    # JSON has no infinity and no NaN: one is refused here, not misread there.
    path.write_text(json.dumps(encoded, allow_nan=False), encoding="utf-8")
    return ["--fn", fn, "--fn-args-file", str(path)]


def run_harness(wasm: str | PathLike[str], *args: str,
                stdin: str | bytes | None = None,
                prompts: Sequence[str | None] | None = None,
                flags: Sequence[str] = (),
                timeout: float = 300) -> subprocess.CompletedProcess[str]:
    """Run the compiled module *wasm* in the browser harness, with the
    harness's own *args* and Node's *flags*, and return the finished process
    (its stdout is the harness's JSON).  *stdin* is the program's standard
    input, its bytes as they are (a ``str`` as its UTF-8): it reaches the
    program through a file beside the module (``--stdin-file``), never on
    the command line, so its size is bounded by nothing here and it may hold
    any byte.  *prompts* are a browser's ``prompt()`` answers in order, a
    ``None`` being a cancelled prompt, which the harness stands in for
    (``--prompt-file``); a run that asks for one more fails."""
    given: list[str] = []
    if stdin is not None:
        path = Path(wasm).with_name(Path(wasm).name + ".stdin")
        path.write_bytes(stdin if isinstance(stdin, bytes)
                         else stdin.encode("utf-8"))  # no newline translation
        given = ["--stdin-file", str(path)]
    if prompts is not None:
        path = Path(wasm).with_name(Path(wasm).name + ".prompts.json")
        path.write_text(json.dumps(list(prompts)), encoding="utf-8")
        given += ["--prompt-file", str(path)]
    return subprocess.run(
        harness_command(wasm, *given, *args, flags=flags),
        capture_output=True, text=True, encoding="utf-8", timeout=timeout,
        check=False)
