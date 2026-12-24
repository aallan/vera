"""The library's Vera source is parsed once per process, and the parse a
program is handed is the one its own source would give.

The prelude's declarations (``vera/library/*.vera``) are a choice among the
library's files, made per program (:func:`vera.prelude.prelude_declarations`):
a program that names a maths or a Markdown function is compiled with that
file, and one that does not, without it.  The files a program is compiled
with are joined into one buffer the declarations' spans index into, so the
parse is a function of the joined text, and :func:`vera.prelude._parsed_library`
holds it, keyed by that text.  Before, every call parsed it again: four
times for each type check (twice per ``check_program``, for the program and
for the prelude's own bodies), which made the library's parse most of what a
small program's check cost.

Two instruments:

* The count (:func:`test_library_parsed_once_per_selection_repro`, the
  reported instance): in one process, several programs with different
  selections each parse their buffer at most once, and a second round
  parses nothing.
* The identity (:func:`test_warm_parse_equals_cold`): for every program of
  the corpus (``examples/`` and ``tests/conformance/``), the diagnostics
  and the WAT with the parse cache filled by other programs first equal
  those of the program's own first compile on an empty cache, so the
  cached parse is never another program's selection nor a tree a previous
  compile changed.  :func:`test_fresh_process_agrees` holds the in-process
  first compile to a fresh process's.
"""

from __future__ import annotations

import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

import pytest

import vera.prelude
from tests import pipeline
from tests.corpus_helpers import parseable

pytestmark = pytest.mark.matrix(decides=[
    "vera/prelude.py", "vera/checker/core.py"])

ROOT = Path(__file__).resolve().parent.parent

_PLAIN = """\
public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  42
}
"""

_OPTION = """\
public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  option_unwrap_or(Some(3), 0)
}
"""

_MATHS = """\
public fn main(@Unit -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  log(2.0)
}
"""

_MARKDOWN = """\
public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  md_has_heading(MdHeading(1, [MdText("a")]), 1)
}
"""

_JSON = """\
public fn main(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  json_stringify(JNull)
}
"""

_PROGRAMS = (_PLAIN, _OPTION, _MATHS, _MARKDOWN, _JSON, _PLAIN, _MATHS)


def _check(source: str) -> list[str]:
    checked = pipeline.check(source)
    return [d.format() for d in checked.checker_diagnostics
            if d.severity == "error"]


def test_library_parsed_once_per_selection_repro(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Each library buffer is parsed at most once in a process, and a
    program whose buffer was parsed parses nothing.  On the uncached
    prelude every type check parsed its buffer four times."""
    parsed: Counter[str] = Counter()
    real = vera.prelude._parse_source

    def counting(source: str):  # type: ignore[no-untyped-def]
        parsed[source] += 1
        return real(source)

    monkeypatch.setattr(vera.prelude, "_parse_source", counting)
    # An earlier test may have filled the process's cache.
    vera.prelude.clear_parsed_library()
    for source in _PROGRAMS:
        assert _check(source) == [], source
    # Premise: the programs take different selections, so the count is
    # over several buffers, the maths and the Markdown files among them.
    library = "\n".join(
        vera.prelude.library_source(n) for n in vera.prelude.LIBRARY_FILES)
    for name in ("math", "markdown", "json"):
        assert vera.prelude.library_source(name) in library
    over = {len(s): n for s, n in parsed.items() if n > 1}
    assert over == {}, f"library buffers parsed more than once: {over}"
    # Premise: the first round parsed, so the count is of real parses.
    first_round = sum(parsed.values())
    assert first_round > 0
    for source in _PROGRAMS:
        assert _check(source) == [], source
    assert sum(parsed.values()) == first_round, (
        "a second round of the same programs parsed the library again")


def test_prelude_bodies_bind_their_own_calls_repro() -> None:
    """The prelude checked as a program of its own binds each call under it
    to its own declarations, never to a second copy of the prelude: with
    the parse shared, the copy is the same nodes, and a call bound twice by
    its identity took the copy's binding."""
    from vera.binding import ENTRY, PRELUDE, _calls_under
    from vera.checker.core import TypeChecker
    from vera.prelude import PRELUDE_FILE, prelude_declarations
    from vera import ast

    program = pipeline.parse(_MATHS).program
    decls, source = prelude_declarations(program)
    sub = TypeChecker(source=source, file=PRELUDE_FILE)
    sub._prelude_namespace = True
    sub.check_program(ast.Program(
        module=None, imports=(), declarations=decls, span=None))
    assert sub.errors == []
    binding = sub._binding
    assert binding is not None
    owners: Counter[tuple[str, ...]] = Counter()
    for tld in decls:
        stack: list[ast.Node] = [tld.decl]
        while stack:
            node = stack.pop()
            if isinstance(node, ast.FnDecl):
                stack.extend(node.where_fns or ())
            for call in _calls_under(node):
                ident = binding.of(call)
                if ident is not None:
                    owners[ident.owner] += 1
    # Premise: the prelude calls its own functions.
    assert owners[ENTRY] > 0
    assert owners[PRELUDE] == 0


def _corpus() -> list[Path]:
    return parseable(sorted([*ROOT.glob("examples/*.vera"),
                             *ROOT.glob("tests/conformance/*.vera")]))


def _fingerprint(path: Path) -> tuple[object, ...]:
    """What a compile of *path* reports: its diagnostics, and the WAT with
    code generation's own diagnostics where it compiles."""
    rel = path.relative_to(ROOT).as_posix()
    compiled = pipeline.compile(path, file=rel)
    checked = compiled.checked
    diagnostics = tuple(
        d.format() for d in (*checked.resolution_diagnostics,
                             *checked.checker_diagnostics))
    result = compiled._result
    if result is None:
        return diagnostics, None, ()
    return (diagnostics, result.wat,
            tuple(d.format() for d in result.diagnostics))


#: The programs compiled first, to fill the cache with selections other
#: than most programs': none of the demand-injected files, and all of them.
_WARMERS = (ROOT / "examples/hello_world.vera",
            ROOT / "tests/conformance/ch09_markdown.vera",
            ROOT / "tests/conformance/ch09_math_builtins.vera",
            ROOT / "examples/json.vera")


@pytest.mark.parametrize(
    "path", _corpus(), ids=lambda p: p.relative_to(ROOT).as_posix())
def test_warm_parse_equals_cold(path: Path) -> None:
    """The program's first compile on an empty cache, and its compile after
    the warmers in both orders (each warmer's selection is then the one
    cached first), report the same diagnostics and the same WAT."""
    vera.prelude.clear_parsed_library()
    cold = _fingerprint(path)
    for order in (_WARMERS, tuple(reversed(_WARMERS))):
        vera.prelude.clear_parsed_library()
        for warmer in order:
            # Premise: the warmers compile clean, so the equality below is
            # not two sides failing alike.
            diagnostics, wat, _ = _fingerprint(warmer)
            assert wat is not None and diagnostics == (), warmer
        assert _fingerprint(path) == cold
        # And once more, with its own selection cached by itself.
        assert _fingerprint(path) == cold


_FRESH = """\
import json, sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from tests.test_library_parsed_once import _fingerprint
print(json.dumps([_fingerprint(Path(p)) for p in sys.argv[2:]]))
"""


def test_fresh_process_agrees() -> None:
    """A fresh process's compiles of the warmers equal this process's, the
    cache warm."""
    for warmer in _WARMERS:
        _fingerprint(warmer)
    here = [_fingerprint(p) for p in _WARMERS]
    out = subprocess.run(
        [sys.executable, "-c", _FRESH, str(ROOT), *map(str, _WARMERS)],
        capture_output=True, text=True, encoding="utf-8", cwd=ROOT,
        check=True)
    assert json.loads(out.stdout) == json.loads(json.dumps(here))
