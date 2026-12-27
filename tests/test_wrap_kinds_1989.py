"""#1989: what the `attach_bucket_to_wrapper` tripwire held, held in tests.

Code generation once emitted, after wrapping every `Decimal` handle, a call
of the host function `attach_bucket_to_wrapper`, whose body only checked
that the wrapper's kind was `Decimal` and raised otherwise.  It was left
from #706, when `Map`, `Set` and `Decimal` were all host-backed wrappers and
the call attached a bucket the collector could scan; a `Map` or `Set` is a
plain heap object now (#1676), and a `Future` skipped the call by design.

The check refused at run time, and only for a program that happened to
create a wrapper of a new kind.  The tests here refuse earlier, when the
compiler is tested: every route by which a wrapper is built is read from
the code, and there is one, code generation's `_emit_wrap_handle`, which is
passed `Future` alone since `Decimal` values are the module's own (#1731).
A new kind routed through it, or a second route, fails here, which is where the
question the bucket answered (does a wrapper of this kind hold a heap
pointer the collector must see?) has to be asked again.
"""

from __future__ import annotations

import ast as pyast
import re
from pathlib import Path

import pytest

from vera.builtins import HOST_IMPORTS
from vera.wasm.calls_containers import (
    _KIND_TO_TAG,
    _WRAP_KIND_FUTURE,
    CallsContainersMixin,
)
from tests.codegen_helpers import _compile_ok

ROOT = Path(__file__).resolve().parent.parent
VERA = ROOT / "vera"
RUNTIME_MJS = VERA / "browser" / "runtime.mjs"

#: The kinds a wrapper may be built with.  A `Future`'s holds a handle into
#: a host-side store and no heap pointer, so the collector needs nothing
#: from it but the wrap table's destructor call.
_CODEGEN_KINDS = {"_WRAP_KIND_FUTURE"}

_WHY = (
    "a wrapper of a new kind is built here.  Before admitting it, decide "
    "whether its host-side value can hold a pointer into the module's heap: "
    "a wrapper carries none the collector can scan (#706 removed the bucket, "
    "#1989 the run-time check), so such a kind needs its own rooting."
)

_FUTURE_PROGRAM = """
public fn main(@Unit -> @Bool)
  requires(true) ensures(true) effects(<Http, Async>)
{
  match await(async(Http.get("ftp://wide.invalid/x"))) {
    Ok(@String) -> true,
    Err(@String) -> false
  }
}
"""


def _python_sources() -> list[Path]:
    return sorted(VERA.rglob("*.py"))


def _kind_arguments(function: str, position: int) -> dict[str, set[str]]:
    """Every call of *function* under `vera/`, keyed by file: the kind
    argument each passes (at *position*, or as the keyword `kind`), as the
    name it is written with or the dump of any other expression."""
    found: dict[str, set[str]] = {}
    for path in _python_sources():
        tree = pyast.parse(path.read_text(encoding="utf-8"))
        for node in pyast.walk(tree):
            if not isinstance(node, pyast.Call):
                continue
            func = node.func
            name = (func.attr if isinstance(func, pyast.Attribute)
                    else func.id if isinstance(func, pyast.Name) else None)
            if name != function:
                continue
            keyword = next((k.value for k in node.keywords if k.arg == "kind"),
                           None)
            arg = (keyword if keyword is not None
                   else node.args[position] if len(node.args) > position
                   else None)
            text = ("<missing>" if arg is None
                    else arg.id if isinstance(arg, pyast.Name)
                    else pyast.dump(arg))
            rel = path.relative_to(ROOT).as_posix()
            found.setdefault(rel, set()).add(text)
    return found


def test_every_wrap_is_a_future() -> None:
    """Every call of `_emit_wrap_handle` passes `Future`, and one does, so
    the scan is not reading nothing."""
    found = _kind_arguments("_emit_wrap_handle", 0)
    kinds = set().union(*found.values()) if found else set()
    assert kinds == _CODEGEN_KINDS, (found, _WHY)


def test_no_host_builds_a_wrapper() -> None:
    """The module exports no registration, and neither host names one: a
    host hands a raw handle back, and the module wraps it."""
    assert '"vera.register_wrapper"' not in _compile_ok(_FUTURE_PROGRAM).wat, _WHY
    for path in (*sorted((VERA / "runtime").rglob("*.py")),
                 VERA / "codegen" / "api.py", RUNTIME_MJS):
        text = path.read_text(encoding="utf-8")
        assert not re.search(r"""['"]register_wrapper['"]""", text), (path, _WHY)


def test_the_tag_table_holds_the_admitted_kind_alone() -> None:
    """A kind with no tag cannot be wrapped."""
    assert set(_KIND_TO_TAG) == {_WRAP_KIND_FUTURE}, _WHY


@pytest.mark.parametrize("kind", [0, 1, 2, 3, 5, -1])
def test_emit_wrap_handle_refuses_a_kind_with_no_tag(kind: int) -> None:
    """A kind outside the tag table is refused while the module is being
    generated, before any instruction is emitted.  Kinds 1, 2 and 3
    were `Map`'s, `Set`'s and `Decimal`'s, each retired when the module took
    the values over."""
    with pytest.raises(NotImplementedError, match=f"unknown wrap kind {kind}"):
        CallsContainersMixin._emit_wrap_handle(
            None,  # type: ignore[arg-type]  # refused before self is read
            kind, 0, 1,
        )


def test_a_future_module_neither_declares_nor_calls_the_tripwire() -> None:
    """A fused request wraps its handle, registers it with the wrap
    table, and imports and calls no `attach_bucket_to_wrapper`."""
    wat = _compile_ok(_FUTURE_PROGRAM).wat
    assert "call $register_wrapper" in wat
    assert '"host_decref_handle"' in wat
    assert "attach_bucket_to_wrapper" not in wat


def test_no_host_defines_the_tripwire() -> None:
    """The registry has no row for it, and neither host binds it."""
    assert "attach_bucket_to_wrapper" not in {imp.name for imp in HOST_IMPORTS}
    for path in (VERA / "codegen" / "api.py", RUNTIME_MJS):
        text = path.read_text(encoding="utf-8")
        assert "attach_bucket_to_wrapper" not in text, path
        assert "host_attach_bucket" not in text, path
