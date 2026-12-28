"""What a test process keeps (tests/kept.py): the store, and the gate that
holds every file under tests/ to it.

1. **The store**: one bound over every function that uses `kept`, the least
   recently used result dropped first, and no exception kept.
2. **The gate**: every Python file under tests/ is read with `ast`, and a
   `functools` cache on a function that takes a parameter is a finding unless
   the comment on its line names the small fixed set its keys are.
"""

from __future__ import annotations

import ast
import io
import re
import tokenize
from collections.abc import Iterator
from pathlib import Path

import pytest

from tests import kept as kept_module
from tests.kept import kept

TESTS = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# 1. The store
# ---------------------------------------------------------------------------


@pytest.fixture
def bound(monkeypatch: pytest.MonkeyPatch) -> int:
    """A store of this test's own that keeps three results."""
    monkeypatch.setattr(kept_module, "KEPT", 3)
    monkeypatch.setattr(kept_module, "_store", type(kept_module._store)())
    return 3


def _recorder(calls: list[object]):  # type: ignore[no-untyped-def]
    @kept
    def record(value: object, *, tag: str = "") -> tuple[object, str]:
        calls.append(value)
        return value, tag

    return record


def test_a_result_is_computed_once(bound: int) -> None:
    calls: list[object] = []
    record = _recorder(calls)
    assert record("a") is record("a")
    assert calls == ["a"]
    assert record("a", tag="x") == ("a", "x")
    assert calls == ["a", "a"]


def test_none_is_a_result(bound: int) -> None:
    calls: list[int] = []

    @kept
    def nothing(value: int) -> None:
        calls.append(value)

    nothing(1)
    nothing(1)
    assert calls == [1]


def test_the_store_never_holds_more_than_its_bound(bound: int) -> None:
    record = _recorder([])
    for value in range(50):
        record(value)
        assert len(kept_module._store) <= bound
    assert len(kept_module._store) == bound


def test_the_least_recently_used_result_goes_first(bound: int) -> None:
    calls: list[object] = []
    record = _recorder(calls)
    for value in ("a", "b", "c"):
        record(value)
    record("a")  # used again, so "b" is now the oldest
    record("d")
    calls.clear()
    for value in ("a", "c", "d"):
        record(value)
    assert calls == []
    record("b")
    assert calls == ["b"]


def test_two_functions_share_one_store(bound: int) -> None:
    """The bound is the process's: one function's results push out another's,
    and equal arguments to two functions are two results."""
    first_calls: list[object] = []
    second_calls: list[object] = []
    first, second = _recorder(first_calls), _recorder(second_calls)
    first("a")
    second("a")
    assert (first_calls, second_calls) == (["a"], ["a"])
    second("b")
    second("c")
    assert len(kept_module._store) == bound
    first("a")
    assert first_calls == ["a", "a"]


def test_an_exception_is_not_kept(bound: int) -> None:
    calls: list[int] = []

    @kept
    def fails_once(value: int) -> int:
        calls.append(value)
        if len(calls) == 1:
            raise ValueError(value)
        return value

    with pytest.raises(ValueError):
        fails_once(7)
    assert len(kept_module._store) == 0
    assert fails_once(7) == 7
    assert fails_once(7) == 7
    assert calls == [7, 7]


def test_a_kept_function_may_call_another(bound: int) -> None:
    @kept
    def depth(value: int) -> int:
        return 0 if value == 0 else depth(value - 1) + 1

    assert depth(20) == 20
    assert len(kept_module._store) == bound


def test_cache_clear_forgets_one_function(bound: int) -> None:
    first_calls: list[object] = []
    second_calls: list[object] = []
    first, second = _recorder(first_calls), _recorder(second_calls)
    first("a")
    second("a")
    first.cache_clear()
    first("a")
    second("a")
    assert (first_calls, second_calls) == (["a", "a"], ["a"])


# ---------------------------------------------------------------------------
# 2. The gate
# ---------------------------------------------------------------------------

_CACHES = frozenset({"cache", "lru_cache"})
_EXEMPT = re.compile(r"#\s*kept-exempt:[ \t]*(.*)")


def _imported(tree: ast.Module) -> tuple[set[str], set[str]]:
    """The names a file gives `functools`, and those it gives its caches."""
    modules: set[str] = set()
    caches: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            modules |= {a.asname or a.name for a in node.names if a.name == "functools"}
        elif isinstance(node, ast.ImportFrom) and node.module == "functools":
            caches |= {a.asname or a.name for a in node.names if a.name in _CACHES}
    return modules, caches


def _takes_a_parameter(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    a = fn.args
    return bool(a.posonlyargs or a.args or a.kwonlyargs or a.vararg or a.kwarg)


def _sites(tree: ast.Module) -> Iterator[tuple[int, str]]:
    """The line and the function of each `functools` cache by argument: one
    that decorates a function with a parameter, or that is called on anything
    but the name of a function of the same file with none.  Scopes are not
    resolved, so a name counts as having none only when every function of that
    name in the file has none."""
    modules, caches = _imported(tree)

    def is_cache(node: ast.expr) -> bool:
        if isinstance(node, ast.Call):  # `lru_cache(maxsize=...)`
            return is_cache(node.func)
        if isinstance(node, ast.Attribute):
            return (node.attr in _CACHES and isinstance(node.value, ast.Name)
                    and node.value.id in modules)
        return isinstance(node, ast.Name) and node.id in caches

    functions = [n for n in ast.walk(tree)
                 if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    bare = ({fn.name for fn in functions}
            - {fn.name for fn in functions if _takes_a_parameter(fn)})
    decorators: set[int] = set()
    for fn in functions:
        for decorator in fn.decorator_list:
            decorators.add(id(decorator))
            if is_cache(decorator) and _takes_a_parameter(fn):
                yield decorator.lineno, fn.name
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and id(node) not in decorators
                and is_cache(node.func) and len(node.args) == 1
                and not isinstance(node.args[0], ast.Constant)):
            wrapped = node.args[0]
            name = wrapped.id if isinstance(wrapped, ast.Name) else ast.unparse(wrapped)
            if not (isinstance(wrapped, ast.Name) and name in bare):
                yield node.lineno, name


def findings(source: str) -> list[str]:
    """What the gate says of one file: each cache by argument with no
    exemption, and each exemption that gives no reason or exempts nothing."""
    lines = source.splitlines()
    out = []
    sites = dict(_sites(ast.parse(source)))
    for number, name in sorted(sites.items()):
        exempt = _EXEMPT.search(lines[number - 1])
        if exempt is None:
            out.append(f"{number}: {name} is cached by argument outside the one "
                       "store: use tests/kept.py's `kept`")
        elif not exempt.group(1).strip():
            out.append(f"{number}: {name}'s `kept-exempt` names no fixed set of keys")
    out += [f"{token.start[0]}: `kept-exempt` on a line with no cache by argument"
            for token in tokenize.generate_tokens(io.StringIO(source).readline)
            if token.type == tokenize.COMMENT and _EXEMPT.match(token.string)
            and token.start[0] not in sites]
    return out


def test_every_cache_by_argument_is_the_one_store() -> None:
    paths = sorted(TESTS.rglob("*.py"))
    assert len(paths) > 400, len(paths)
    found = [f"{path.relative_to(TESTS.parent).as_posix()}:{finding}"
             for path in paths
             for finding in findings(path.read_text(encoding="utf-8"))]
    assert not found, f"{len(found)} findings:\n" + "\n".join(found)


_F = "def f(x): ...\n"
_CAUGHT = {
    "cache": "import functools\n@functools.cache\n" + _F,
    "no bound": "import functools\n@functools.lru_cache(maxsize=None)\n" + _F,
    "no bound, by position": "import functools\n@functools.lru_cache(None)\n" + _F,
    "bare lru_cache": "import functools\n@functools.lru_cache\n" + _F,
    "a bound of its own": "import functools\n@functools.lru_cache(maxsize=64)\n" + _F,
    "imported": "from functools import cache\n@cache\n" + _F,
    "imported and renamed": "from functools import lru_cache as keep\n@keep(maxsize=None)\n" + _F,
    "the module renamed": "import functools as ft\n@ft.cache\n" + _F,
    "a keyword parameter": "import functools\n@functools.cache\ndef f(*, x): ...\n",
    "any parameters": "import functools\n@functools.cache\ndef f(*xs): ...\n",
    "a method": "import functools\nclass C:\n    @functools.cache\n    def f(self): ...\n",
    "nested": "import functools\ndef g():\n    @functools.cache\n    def f(x): ...\n",
    "called": "import functools\n" + _F + "g = functools.cache(f)\n",
    "called with a bound": "import functools\n" + _F + "g = functools.lru_cache(maxsize=None)(f)\n",
    "called beside a nested one of no parameters": (
        "import functools\n" + _F + "def g():\n    def f(): ...\nh = functools.cache(f)\n"),
    "called beside a method of no parameters": (
        "import functools\nclass C:\n    @staticmethod\n    def f(): ...\n"
        + _F + "h = functools.cache(f)\n"),
    "called on another file's": "import functools\nimport m\ng = functools.cache(m.f)\n",
    "an exemption with no reason": "import functools\n@functools.cache  # kept-exempt:\n" + _F,
    "an exemption of nothing": (
        "import functools\n@functools.cache  # kept-exempt: one\ndef f(): ...\n"),
}
_ALLOWED = {
    "no parameters": "import functools\n@functools.cache\ndef f(): ...\n",
    "called on no parameters": "import functools\ndef f(): ...\ng = functools.cache(f)\n",
    "called on one of two with no parameters": (
        "import functools\ndef f(): ...\ndef g():\n    def f(): ...\nh = functools.cache(f)\n"),
    "exempt": "import functools\n@functools.cache  # kept-exempt: the three hosts\n" + _F,
    "kept": "from tests.kept import kept\n@kept\n" + _F,
    "another module's cache": "from other import cache\n@cache\n" + _F,
}


@pytest.mark.parametrize("form", list(_CAUGHT))
def test_the_gate_catches(form: str) -> None:
    assert len(findings(_CAUGHT[form])) == 1, findings(_CAUGHT[form])


@pytest.mark.parametrize("form", list(_ALLOWED))
def test_the_gate_allows(form: str) -> None:
    assert findings(_ALLOWED[form]) == []
