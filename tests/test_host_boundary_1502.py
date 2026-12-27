"""#1502: what a host does with a defect that is not about its input.

No host computes a built-in function (#1731): every one is written in place or
in the library, and a host import serves an effect operation or the runtime
(`tests/test_builtin_registry.py`).  So the failure value a host once made of
its own library's exception, for the built-ins that return a `Result`, is gone
with them, and what the hosts still hold is spec §12.7.4's other rule: a defect
in the runtime's own state (an export the host reads that the module lacks, a
range of memory the host cannot read) stops the program, on both runtimes, with
the kind and the defect named, and is never an operation's failure value.

The class is a runtime invariant broken inside one host import, crossed with
the host.  Each cell breaks one by editing the compiled module's text, and runs
the edited module on the native runtime and on the browser's (Node).

Beside it: the one member of #1502 still open, `Random.random_int(low, high)`
with `low > high`, as strict xfails, and §9.7.1's message for a number out of
range, a reported instance.
"""

from __future__ import annotations

import functools
import json
import re
import subprocess
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import HAS_EXNREF, NEEDS_NODE_REASON, harness_command

pytestmark = [
    pytest.mark.matrix(decides=[
        "vera/runtime/__init__.py",
        "vera/runtime/heap.py",
        "vera/codegen/api.py",
        "vera/browser/runtime.mjs",
    ]),
]

ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# A reported instance: a number out of range has the pinned message
# ---------------------------------------------------------------------------

_LONG_INTEGER = """\
public fn main(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{
  match json_parse(string_repeat("1", 5000)) {
    Ok(@Json) -> string_concat("Ok: ", json_type(@Json.0)),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}
"""


def test_repro_json_long_integer_has_the_pinned_message() -> None:
    """§9.7.1 pins one message for a number that overflows `Float64`; a
    5,000-digit integer returned Python's integer-string limit, which told
    the reader to call `sys.set_int_max_str_digits()`."""
    ran = pipeline.run(_LONG_INTEGER, "main", file="long_integer.vera")
    assert ran.value == (
        "Err: json_parse: the number at byte 0 overflows to Infinity, which "
        "JSON cannot represent \u2014 RFC 8259 \u00a76 lets an implementation "
        "set limits on the range of numbers it accepts, and Vera's accepted "
        "range is the finite Float64 values.  Keep the magnitude at or below "
        "1.7976931348623157e308, or carry the value as a string.")


# ---------------------------------------------------------------------------
# A runtime invariant inside a host import stops the program
# ---------------------------------------------------------------------------

# Each function calls one host import that reads or writes the module's memory
# before it calls any other, so the invariant breaks inside that import.
_INVARIANT_SRC = r"""
public fn args(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  let @Array<String> = IO.args(());
  IO.print(nat_to_string(array_length(@Array<String>.0)))
}

public fn env(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(match IO.get_env("VERA_BOUNDARY_TEST") { Some(@String) -> @String.0, None -> "None" })
}
"""


def _edit(pattern: str, replacement: str) -> Callable[[str], str]:
    """The module text with the first match of *pattern* replaced; a module
    without one is the test's own error."""
    def edit(wat: str) -> str:
        edited, n = re.subn(pattern, replacement, wat, count=1)
        assert n == 1, f"the module has no {pattern!r}"
        return edited
    return edit


def _drop(line: str) -> Callable[[str], str]:
    """The module text without *line*."""
    return _edit(re.escape(line), "")


def _forged_args(call: str, *args: int) -> Callable[[str], str]:
    """The module text with the i32 arguments of the first ``call`` replaced
    by *args*."""
    pushes = "".join(f"    i32.const {a}\n" for a in args)
    return _edit(re.escape(f"    call {call}\n"),
                 "    drop\n" * len(args) + pushes + f"    call {call}\n")


@dataclass(frozen=True)
class Outcome:
    """What a run ended with."""

    stdout: str = ""
    trapped: bool = False
    kind: str = ""
    message: str = ""


@dataclass(frozen=True)
class Invariant:
    """One runtime invariant broken inside one host import."""

    #: The function of `_INVARIANT_SRC` that calls the import.
    fn: str
    #: The module text, broken.
    edit: Callable[[str], str]
    #: The trap kind the program stops with, on both hosts.
    kind: str
    #: Text the message holds on both hosts (empty: the kind's own).
    names: str


INVARIANTS: dict[str, Invariant] = {
    # `IO.args` roots the array it builds through the module's `$gc_push` on
    # both hosts.
    "missing $gc_push (IO.args)": Invariant(
        "args", _drop('  (export "vera.gc_push" (func $gc_push))\n'), "host_error", "gc_push"),
    "missing allocator (IO.args)": Invariant(
        "args", _drop('  (export "vera.alloc" (func $alloc))\n'), "host_error", "vera.alloc"),
    # The host pushes through the module's own `$gc_push` (#1719), which
    # stores at `$gc_sp`: a negative one is an address past the end of
    # memory, and the store traps there.
    "negative shadow-stack pointer (IO.args)": Invariant(
        "args", _edit(r'(\(export "vera\.gc_sp"\) \(mut i32\) \(i32\.const )\d+', r"\g<1>-8"),
        "out_of_bounds", ""),
    "name past the end of memory (IO.get_env)": Invariant(
        "env", _forged_args("$vera.get_env", 2147483000, 100), "out_of_bounds", ""),
}

#: The command line `IO.args` returns: two strings, so the array is rooted.
_ARGS = ["one", "two"]


@functools.lru_cache(maxsize=None)
def _invariant_module(name: str | None) -> tuple[object, bytes]:
    """The module with invariant *name* broken, or whole for None: its
    result for the native host and its bytes for the browser."""
    import dataclasses

    import wasmtime

    compiled = pipeline.compile(_INVARIANT_SRC, file="invariant.vera")
    assert compiled.ok, compiled.diagnostics
    wat = compiled.wat if name is None else INVARIANTS[name].edit(compiled.wat)
    wasm = wasmtime.wat2wasm(wat)
    return dataclasses.replace(compiled.result, wat=wat, wasm_bytes=wasm), wasm


def _outcome(name: str | None, fn: str, host: str, tmp_path: Path) -> Outcome:
    module, wasm = _invariant_module(name)
    if host == "native":
        ran = pipeline.run(module, fn, cli_args=_ARGS,  # type: ignore[arg-type]
                           env_vars={"VERA_BOUNDARY_TEST": "set"})
        return (Outcome(ran.trap.stdout, True, ran.trap.kind, str(ran.trap))
                if ran.trap is not None else Outcome(ran.stdout))
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
    path = tmp_path / "invariant.wasm"
    path.write_bytes(wasm)
    proc = subprocess.run(
        harness_command(path, "--fn", fn, "--args", ",".join(_ARGS),
                        "--env", "VERA_BOUNDARY_TEST=set"),
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    out = json.loads(proc.stdout)
    return (Outcome(out.get("stdout", ""), True, out.get("trapKind") or "", out["error"])
            if out.get("error") else Outcome(out.get("stdout", "")))


def _invariant_cells() -> list[object]:
    return [pytest.param(name, host, id=f"{name.split(' (')[0].replace(' ', '_')}-{host}")
            for name in INVARIANTS for host in ("native", "browser")]


@pytest.mark.parametrize("host", ["native", "browser"])
@pytest.mark.parametrize(("fn", "printed"), [("args", "2"), ("env", "set")])
def test_repro_the_whole_module_runs(fn: str, printed: str, host: str, tmp_path: Path) -> None:
    """The control: with no invariant broken each function reads what its
    import returns, so a cell's stop is the edit's."""
    assert _outcome(None, fn, host, tmp_path) == Outcome(printed)


@pytest.mark.parametrize(("name", "host"), _invariant_cells())
def test_a_runtime_invariant_inside_a_host_import_stops_the_program(
        name: str, host: str, tmp_path: Path) -> None:
    invariant = INVARIANTS[name]
    outcome = _outcome(name, invariant.fn, host, tmp_path)
    assert outcome.trapped, f"{name} on {host} took a value: {outcome.stdout!r}"
    assert outcome.kind == invariant.kind, outcome
    assert invariant.names in outcome.message, outcome.message


def test_every_runtime_state_raise_in_the_heap_is_the_invariant_type() -> None:
    """A `raise` in `vera/runtime/heap.py` is the runtime's own state, and
    would be a `RuntimeInvariantError` (`runtime_item` raises it for a
    missing export), bar the two there are: the out-of-bounds containment, a
    `wasmtime.WasmtimeError`; and the serve driver's one layout check, which
    runs outside any host import.  The shadow-stack window's overflow (#692) went
    with the window (#1719): the host pushes through the module's push."""
    import ast

    tree = ast.parse((ROOT / "vera" / "runtime" / "heap.py").read_text(encoding="utf-8"))
    raised: dict[str, int] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Raise) and isinstance(node.exc, ast.Call):
            func = node.exc.func
            name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", "?")
            raised[name] = raised.get(name, 0) + 1
    assert set(raised) == {"WasmtimeError", "ValueError"}, raised
    assert raised["ValueError"] == 1, "only call_vera_response's layout check"


# ---------------------------------------------------------------------------
# `Random.random_int(low, high)` with `low > high` (left for a verifier change)
# ---------------------------------------------------------------------------

_RANDOM = """\
public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<Random>)
{
  Random.random_int(5, 1)
}
"""

_RANDOM_REASON = (
    "#1502: an effect operation has no declared precondition to obligate "
    "(the verifier walks a qualified call's arguments only), so "
    "`Random.random_int`'s `requires(@Int.0 <= @Int.1)` (spec §12.4.5.1) "
    "needs a verifier change, left out of this fix")


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_is_obligated() -> None:
    verified = pipeline.verify(_RANDOM, file="random.vera")
    assert any(d.error_code == "E501" for d in verified.diagnostics)


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_native() -> None:
    ran = pipeline.run(_RANDOM, "main", file="random.vera")
    assert ran.trap is not None and ran.trap.kind == "contract_violation"


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_wasi(tmp_path: Path) -> None:
    src = tmp_path / "random.vera"
    src.write_text(_RANDOM.replace("@Unit -> @Int", "-> @Int"), encoding="utf-8")
    result = pipeline.cli("run", "--target", "wasi-p2", "--json", src)
    envelope = json.loads(result.stdout)
    assert not envelope["ok"]
    assert envelope["diagnostics"][0]["trap_kind"] == "contract_violation"


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_browser(tmp_path: Path) -> None:
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
    compiled = pipeline.compile(_RANDOM, file="random.vera")
    wasm = tmp_path / "random.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm, "--fn", "main"),
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    out = json.loads(proc.stdout)
    assert out.get("trapKind") == "contract_violation"
