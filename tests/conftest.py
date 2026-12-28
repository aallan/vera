"""Shared pytest fixtures.

Scrubs the inherited environment variables that would change what the suite
measures (``VERA_Z3_TIMEOUT_MS``) or which repository its git commands act on
(``GIT_*``), and provides opt-in JavaScript coverage collection for the
browser runtime.  Set ``VERA_JS_COVERAGE=1`` to enable V8 coverage during
``test_browser.py``.

Also installs the ``matrix`` marker's sample (``tests/matrix_sample.py``):
by default a file marked ``matrix`` runs a weekly-seeded stratified sample
of its parametrised cells, and every cell when ``VERA_MATRIX_CHANGED`` (CI's
list of the files a pull request changes) names the file or a module its
marker declares as deciding its class; ``--matrix=full`` runs every cell and
``--matrix=sample`` the sample, whatever the variable says.  The cells every
pull request must run are kept by three rules: a test that is not
parametrised, every cell of a function named for a ``repro``, and every
strict xfail.

Also loads the shard plugin (``tests/shard.py``): ``--shard=K/N`` runs the
K-th of N parts of the collection, taken after every other selection, as
the pull-request lane's shard jobs run the suite.

Also loads the memory plugin (``tests/memory.py``): a test file that raises a
process's peak memory past its budget fails by name, the summary names the
files that raised it most, and what collection left alive is kept out of the
garbage collector's sight, so the tests' own garbage is collected in time.

Also hands ``tests/pipeline.py``'s budget watchdog a descriptor on the
stderr the run started with, so the traceback of a stage call that runs
past its budget reaches the terminal or the CI log.

Also runs a Z3 object's finalizer on the test's own thread when the garbage
collector reclaims it on another (``tests/z3_finalizers.py``, #1673), and
empties ``vera.disclosure``'s manifest cache after each test, so no manifest
computed under a test's patch reaches a later test (#1665).

Also holds a test to the budget its ``budget(seconds)`` marker names, or to
600 s for a ``stress``-marked test that names none, so a stage call in it
that names no budget of its own runs under the test's rather than under the
120 s default (#1670).

Also provides ``injected_false_proof``, the false proof the ``--distrust``
tests refute, injected at the check alone (``tests/injected_false_proof.py``).

Also prints the session totals of ``test_distrust_corpus.py`` (proofs
exercised, refuted, unattributed traps) when it ran.
"""

from __future__ import annotations

import os
import subprocess
import sys
from collections.abc import Iterator
from typing import Any

import pytest

# The hooks of the `matrix` marker's sample.  pytest reads hooks from this
# module's namespace, so importing them is what installs them.
from tests.matrix_sample import (  # noqa: F401
    pytest_addoption,
    pytest_collection_modifyitems,
    pytest_configure_node,
    pytest_terminal_summary as _matrix_terminal_summary,
    pytest_testnodedown,
)

# `--shard=K/N`.  A plugin of its own rather than hooks imported here: this
# module already holds the matrix sample's `pytest_collection_modifyitems`,
# and the shard's runs after it, as a wrapper.  The memory budget wraps the
# teardown below, so what a test's teardown frees is not counted against it.
pytest_plugins = ("tests.shard", "tests.memory")


def pytest_configure(config: pytest.Config) -> None:
    """Hand tests/pipeline.py's watchdog the stderr this run started with.

    A stage call past its budget ends the process and writes every thread's
    traceback first (``pipeline._budget``).  It has to write them to a
    descriptor of its own: during a test, descriptor 2 is pytest's capture
    file, which a process that ends there never reports, and collection
    imports tests/pipeline.py with the capture already in place.  The
    capture is suspended here, in every pytest-xdist worker too, so
    ``sys.stderr`` writes to the terminal or the CI log; its descriptor,
    which in a Windows worker is not descriptor 2, is the one the watchdog
    takes.
    """
    from tests import pipeline, z3_finalizers

    pipeline.watch_stderr()
    z3_finalizers.install()


@pytest.hookimpl(wrapper=True)
def pytest_runtest_teardown(item: pytest.Item) -> Iterator[None]:
    """After a test's fixtures are torn down, and their patches undone:

    - Empty ``vera.disclosure``'s process-wide manifest cache (#1665).  Its
      key covers every input a manifest has in a run of the compiler, but
      not the compiler itself, which a test may patch; an entry computed
      under a patch would answer a later test in this process for a module
      of the same name and source.
    - Run the Z3 finalizers held from other threads, here on the test's
      thread with none of its Z3 calls in flight (#1673,
      ``tests/z3_finalizers.py``).
    """
    try:
        return (yield)
    finally:
        disclosure = sys.modules.get("vera.disclosure")
        if disclosure is not None:
            disclosure.clear_cache()
        from tests import z3_finalizers

        z3_finalizers.drain()


#: The budget of a ``stress``-marked test that names none: its work at scale
#: takes longer than the 120 s a stage call has by default, and on a slow
#: runner one call alone can (#1670).
STRESS_BUDGET_S = 600.0


def _marked_budget_s(item: pytest.Item) -> float | None:
    """The seconds *item*'s closest ``budget`` marker names, else
    :data:`STRESS_BUDGET_S` for a ``stress``-marked test, else ``None``."""
    marker = item.get_closest_marker("budget")
    if marker is None:
        if item.get_closest_marker("stress") is not None:
            return STRESS_BUDGET_S
        return None
    if len(marker.args) != 1 or marker.kwargs:
        pytest.fail(
            f"{item.nodeid}: the budget marker takes one argument, the "
            f"seconds, not {marker.args!r} {marker.kwargs!r}", pytrace=False)
    return float(marker.args[0])


@pytest.fixture
def injected_false_proof() -> Iterator[None]:
    """The false proof the `--distrust` tests refute, injected at the check
    alone (``tests/injected_false_proof.py`` says what and why)."""
    from tests.injected_false_proof import injected_false_proof as inject

    with inject():
        yield


@pytest.fixture(autouse=True)
def _marked_budget(request: pytest.FixtureRequest) -> Iterator[None]:
    """Run the test under the budget its marker names (#1670).

    A stage call that names no budget runs under the one in force
    (``pipeline._budget``), so every such call in the test, and in the
    function-scoped fixtures set up after this one, runs under the test's
    budget, and a call that names its own keeps it.  A test whose markers
    name no budget runs as before, each stage call under its own.
    """
    seconds = _marked_budget_s(request.node)
    if seconds is None:
        yield
        return
    from tests import pipeline

    with pipeline._budget(seconds):
        yield


@pytest.fixture(scope="session", autouse=True)
def _default_z3_budget():  # type: ignore[no-untyped-def]
    """Scrub an inherited ``VERA_Z3_TIMEOUT_MS`` from every test (#1350).

    The budget is resolved from the environment only when no caller passes
    one (``vera/smt.py::resolve_timeout_ms``), so a developer who exports the
    variable silently re-measures every tier assertion that does NOT name its
    own budget: at ``VERA_Z3_TIMEOUT_MS=1`` the corpus pin in
    ``test_verifier_adt_decreases.py`` reports 408 statically instead of 411,
    and the eccentricity pin in ``test_examples_ephemeris.py`` fails too.  An
    explicit ``timeout_ms=`` outranks the environment, so the budget-
    parametrised cells in that same file are unaffected either way — which is
    why one test there fails under a hostile value rather than all of them.
    The
    documented premise those tests carry — and that TESTING.md states for the
    published totals — is "the default budget, with the variable unset", so
    the scrub reproduces it rather than approximating it with a hardcoded
    10_000 that would keep passing if the default itself moved.

    Autouse and suite-wide rather than per-test: the exposure is every test
    that asserts a tier, which is not a list worth maintaining.  Tests that
    deliberately exercise the variable set it through their own
    ``monkeypatch`` AFTER this fixture has run, so they are unaffected —
    ``test_verifier_budget.py`` covers both directions.

    SESSION-scoped, which is load-bearing rather than tidy.  A
    function-scoped autouse fixture runs AFTER any module-scoped fixture it
    shares a test with, and ``test_examples_ephemeris.py`` verifies the
    example inside a module-scoped ``obligations`` fixture — so a
    function-scoped scrub let the hostile value through to exactly the tests
    it was written to protect (measured: `tier3_unguarded` binds and a
    `timeout` on `wrap_deg` at ``VERA_Z3_TIMEOUT_MS=1``).  Session scope runs
    before every other fixture, so it needs its own ``MonkeyPatch`` — the
    injected ``monkeypatch`` is function-scoped and cannot be requested here.

    ``_scrub_inherited_git_env`` below clears inherited ``GIT_*`` the same
    way.
    """
    mp = pytest.MonkeyPatch()
    mp.delenv("VERA_Z3_TIMEOUT_MS", raising=False)
    yield
    mp.undo()


@pytest.fixture(scope="session", autouse=True)
def _scrub_inherited_git_env():  # type: ignore[no-untyped-def]
    """Clear every inherited ``GIT_*`` variable, once, for the whole suite.

    Under pre-commit, git exports ``GIT_DIR`` and ``GIT_INDEX_FILE`` for the
    repository being committed (githooks(5)), and git honours them ahead of
    a subprocess's ``cwd`` or ``-C``.  A test that runs git against a
    repository of its own therefore acts on the developer's instead.  A
    ``git init`` re-initialises it, and from a linked worktree, whose gitdir
    does not end in ``.git``, marks the shared repository
    ``core.bare = true``: every worktree of it then fails with "this
    operation must be run in a work tree" until the setting is reset (PR
    #1484).  Clearing the variables here covers every test, including one
    written without knowing this, and ``test_git_hermetic.py`` proves it
    against a decoy repository.

    Session-scoped for the reason ``_default_z3_budget`` gives: it runs
    before every other fixture.  A test that exercises the variables sets
    them through its own ``monkeypatch`` after this has run.
    """
    mp = pytest.MonkeyPatch()
    for name in [k for k in os.environ if k.startswith("GIT_")]:
        mp.delenv(name, raising=False)
    yield
    mp.undo()


@pytest.fixture(scope="session", autouse=True)
def _js_coverage_dir(tmp_path_factory: pytest.TempPathFactory):  # type: ignore[no-untyped-def]
    """Collect V8 coverage when ``VERA_JS_COVERAGE=1`` is set.

    Every ``node`` subprocess inherits ``NODE_V8_COVERAGE`` and writes
    raw V8 coverage JSON.  At session teardown, ``npx c8 report``
    converts the accumulated data to a human-readable text report.
    """
    if not os.environ.get("VERA_JS_COVERAGE"):
        yield
        return

    cov_dir = tmp_path_factory.mktemp("v8-coverage")
    os.environ["NODE_V8_COVERAGE"] = str(cov_dir)

    yield

    # Generate text report at session end.
    if any(cov_dir.iterdir()):
        try:
            subprocess.run(
                [
                    "npx",
                    "c8",
                    "report",
                    f"--temp-directory={cov_dir}",
                    "--reporter=text",
                    "--src=vera/browser/",
                ],
                check=False,
                timeout=120,
            )
        except subprocess.TimeoutExpired:
            print("WARNING: JS coverage report timed out after 120s")


def pytest_terminal_summary(
    terminalreporter: Any, exitstatus: int, config: pytest.Config,
) -> None:
    """Report the matrix sample's lines (``tests/matrix_sample.py``), then
    the totals ``test_distrust_corpus.py`` recorded, in one line.

    One module can hold one hook of a name, so the sampler's is called
    from here rather than imported under its own name.

    Each corpus test records its program's counts with ``record_property``
    under ``distrust_<count>`` names, and this sums each name over the
    session.  The properties ride on the test reports, which is what reaches
    the controller under ``pytest -n``: a module-level counter would be one
    per worker.  Silent when the corpus test did not run.
    """
    _matrix_terminal_summary(terminalreporter, exitstatus, config)
    totals: dict[str, int] = {}
    programs = 0
    for reports in terminalreporter.stats.values():
        for report in reports:
            if getattr(report, "when", None) != "call":
                continue
            counts = [
                (name, value)
                for name, value in getattr(report, "user_properties", ())
                if name.startswith("distrust_")
            ]
            if not counts:
                continue
            programs += 1
            for name, value in counts:
                totals[name] = totals.get(name, 0) + int(value)
    if programs:
        terminalreporter.write_sep("-", "distrust corpus: " + ", ".join(
            [f"{programs} programs"]
            # In the order the test records them, which is the order it reads.
            + [f"{total} {name.removeprefix('distrust_').replace('_', ' ')}"
               for name, total in totals.items()]
        ))
