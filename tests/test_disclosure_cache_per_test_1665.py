"""No disclosure manifest a test computes outlives the test (#1665).

``vera.disclosure`` keeps each module's manifest in a process-wide cache,
keyed by everything a manifest is a function of in a run of the compiler:
the module's path and source, its closure's sources, and the solver budget.
The compiler's own code and tables are constant in a run, so the key leaves
them out, and no key can cover them: a test that patches any part of the
verifier (a guard table, a ``vera.obligation_table`` function, the
computation itself) changes what a manifest says while every input the key
covers stays the same.  The entry it leaves outlives the patch, and a later
test in the same worker that resolves a module of the same name and source
reads it.

So ``tests/conftest.py`` empties the cache as each test's teardown ends,
after its fixtures and their patches are undone.  The cell below runs two
tests in a pytest process of their own, in order: the first computes a
manifest under a patch, and the second, unpatched, must get the shipped
answer for the same module.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

_TWO_TESTS = '''\
from vera import disclosure
from vera.resolver import ResolvedModule
from tests import pipeline

_LIB = (
    "public fn one(@Int -> @Int)\\n  requires(true)\\n  ensures(true)\\n"
    "  effects(pure)\\n{\\n  @Int.0\\n}\\n")


def _disclosed(tmp_path):
    path = tmp_path / "lib.vera"
    path.write_text(_LIB, encoding="utf-8")
    mod = ResolvedModule(
        path=("lib",), file_path=path,
        program=pipeline.parse(_LIB, file=str(path)).program,
        source=_LIB, direct=True)
    return disclosure.ModuleDisclosureIndex([mod], 10000).disclosed_in(("lib",))


def test_1_under_a_patch(monkeypatch, tmp_path):
    monkeypatch.setattr(
        disclosure, "_verify_for_disclosure",
        lambda mod, *args, **kwargs: disclosure._all_fn_names(mod))
    assert set(_disclosed(tmp_path)) == {"one"}


def test_2_as_shipped(tmp_path):
    assert _disclosed(tmp_path) == {}, "a manifest from the patched test"
'''


def test_repro_a_manifest_computed_under_a_patch_does_not_reach_the_next_test(
    tmp_path: Path,
) -> None:
    test_file = tmp_path / "test_two.py"
    test_file.write_text(_TWO_TESTS, encoding="utf-8")
    env = {name: value for name, value in os.environ.items()
           if not name.startswith(("GIT_", "PYTEST_", "COV_CORE_"))}
    proc = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
         "-p", "no:xdist", "-p", "tests.conftest", "--rootdir", str(tmp_path),
         str(test_file)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=ROOT, env=env, timeout=300, check=False,
    )
    output = proc.stdout + proc.stderr
    assert "2 passed" in output, output
    assert proc.returncode == 0, output
