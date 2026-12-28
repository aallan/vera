"""A test process's memory: garbage collected in time, and a budget per file.

A CI runner that runs out of memory dies with no test named, hours after the
file that filled it.  This plugin, which ``tests/conftest.py`` loads, keeps a
process's memory to what its tests hold, and names the file that holds too
much.

**Garbage.**  CPython collects its oldest generation only when the objects
waiting for it are a quarter of those that survived the last full collection.
The collection of the whole suite leaves millions of objects alive in every
worker, so hundreds of megabytes of a compiler's cyclic garbage (syntax trees,
solver terms) wait for that quarter.  When collection ends, everything alive
is moved out of the collector's sight (``gc.freeze``).  The quarter is then of
what the tests themselves keep, and a full collection no longer walks the
suite's items.

A run's WebAssembly memory, up to a gibibyte or more, is freed with the last
of a few Python objects that refer to each other, so it is garbage the
collector counts as almost nothing.  The young generations are collected after
each test, so no test's memory waits beside the next one's.

**The budget.**  The peak of the process's resident memory is read after each
test, and its rise since the reading before is counted to the test's file.  A
file that raises one process's peak by more than :data:`BUDGET_MIB` fails the
test that crossed it, by name and with the number, and its remaining tests do
not run in that process, since each would take more.  A file that has to pass
the budget is in :data:`EXEMPT`, with a budget of its own and the reason.
``--memory-budget`` sets another budget for the rest, in MiB.

**The table.**  The run's summary names the files that raised a process's peak
the most, so every CI log says where the memory went.

The peak is the kernel's ``VmHWM`` on Linux and ``resource.getrusage``'s on
macOS (:func:`peak_mib` says why they differ).  Windows has neither: there the
garbage is collected in time, and no budget is held and no table printed.
"""

from __future__ import annotations

import gc
import sys
from collections.abc import Generator
from typing import Any

import pytest

try:
    import resource
except ImportError:  # Windows
    resource = None  # type: ignore[assignment]

#: How far one test file may raise a process's peak memory, in MiB.
BUDGET_MIB = 1536

#: The files that have to pass the budget, each with a budget of its own in MiB
#: and the reason.
EXEMPT: dict[str, tuple[int, str]] = {
    "tests/test_decimal_in_module_1731.py": (
        2560,
        "a sum with too many digits for the heap fills a program's memory "
        "before it stops: one test holds 1.6 GiB while it runs, and frees it"),
    "tests/test_checked_sizes_1502.py": (
        2560,
        "each of its stress tests fills a program's heap until the heap is "
        "exhausted: one test holds 2.1 GiB while it runs, and frees it"),
}

#: How many files the summary names.
ROWS = 15

_OUTPUT_KEY = "vera_memory_rises"

#: Where Linux says what a process's own image has held.
_STATUS_FILE = "/proc/self/status"


def image_peak_mib(status: str) -> float | None:
    """``VmHWM`` of a ``/proc/<pid>/status`` text, in MiB: the most resident
    memory the process's own image has held at once."""
    for line in status.splitlines():
        name, _, value = line.partition(":")
        if name == "VmHWM":
            return int(value.split()[0]) / 1024
    return None


def peak_mib() -> float | None:
    """The most memory this process has held at once, in MiB, or `None` where
    the platform does not say.

    On Linux it is the kernel's ``VmHWM``.  ``getrusage`` there gives a
    process the peak of the image that started it as well as its own: a run
    started by a larger process would read no rise at all, and every file
    would pass its budget."""
    if sys.platform == "linux":
        try:
            with open(_STATUS_FILE, encoding="utf-8") as status:
                return image_peak_mib(status.read())
        except OSError:
            return None
    if resource is None:
        return None
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # Bytes on macOS, kibibytes on the other platforms that have it.
    return peak / (1024 * 1024) if sys.platform == "darwin" else peak / 1024


class Rises:
    """How far each file has raised this process's peak."""

    def __init__(self, budget_mib: float) -> None:
        self.budget_mib = budget_mib
        self.by_file: dict[str, float] = {}
        self._last = peak_mib()

    def start(self) -> None:
        """Count from here: what came before is no test's."""
        self._last = peak_mib()

    def read(self, file: str) -> bool:
        """Count the rise since the last reading to *file*, and say whether
        this reading is the one that takes it over the budget."""
        now = peak_mib()
        if now is None or self._last is None:
            return False
        was_over = self.over(file)
        self.by_file[file] = self.by_file.get(file, 0.0) + now - self._last
        self._last = now
        return self.over(file) and not was_over

    def budget(self, file: str) -> float:
        return EXEMPT[file][0] if file in EXEMPT else self.budget_mib

    def over(self, file: str) -> bool:
        return self.by_file.get(file, 0.0) > self.budget(file)


def _file(item: pytest.Item) -> str:
    return item.nodeid.partition("::")[0]


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.getgroup("memory", "memory").addoption(
        "--memory-budget",
        type=float,
        default=BUDGET_MIB,
        metavar="MIB",
        help=(
            "how far one test file may raise a process's peak memory, in MiB "
            f"(default {BUDGET_MIB}; see tests/memory.py)"
        ),
    )


def pytest_configure(config: pytest.Config) -> None:
    config._vera_memory = Rises(config.getoption("memory_budget"))  # type: ignore[attr-defined]
    config._vera_memory_rows = []  # type: ignore[attr-defined]


def _rises(config: pytest.Config) -> Rises:
    rises: Rises = config._vera_memory  # type: ignore[attr-defined]
    return rises


@pytest.hookimpl(trylast=True)
def pytest_collection_finish(session: pytest.Session) -> None:
    gc.collect()
    gc.freeze()
    # The quarter is of what the last full collection saw, so one that sees
    # none of the frozen objects has to run for the freeze to count.
    gc.collect()
    _rises(session.config).start()


@pytest.hookimpl(tryfirst=True)
def pytest_runtest_setup(item: pytest.Item) -> None:
    if _rises(item.config).over(_file(item)):
        pytest.skip(f"{_file(item)} is over its memory budget in this process")


# The outermost wrapper, so the reading follows the test's own teardown and,
# after a module's last test, that of the module's fixtures.
@pytest.hookimpl(wrapper=True, tryfirst=True)
def pytest_runtest_teardown(item: pytest.Item) -> Generator[None, Any, Any]:
    rises, file = _rises(item.config), _file(item)
    try:
        result = yield
    finally:
        # A teardown that raises has its rise read too, or the next file would
        # be charged with it.  Its own exception is the one reported.
        gc.collect(1)
        crossed = rises.read(file)
    if crossed:
        pytest.fail(
            f"{file} has raised this process's peak memory by "
            f"{rises.by_file[file]:,.0f} MiB, over the budget of "
            f"{rises.budget(file):,.0f} MiB it has (tests/memory.py).  "
            "It keeps what its tests compute, or one test takes that much at "
            "once.  Keep results with tests/kept.py's `kept`, and only what the "
            "assertions read.",
            pytrace=False)
    return result


def pytest_sessionfinish(session: pytest.Session) -> None:
    config = session.config
    rows = list(_rises(config).by_file.items())
    workeroutput = getattr(config, "workeroutput", None)
    if workeroutput is not None:
        workeroutput[_OUTPUT_KEY] = rows
    else:
        config._vera_memory_rows += rows  # type: ignore[attr-defined]


@pytest.hookimpl(optionalhook=True)
def pytest_testnodedown(node: Any, error: object) -> None:
    """pytest-xdist, on the controller: a worker's table comes back with it.
    A worker that died hands none back."""
    node.config._vera_memory_rows += (
        getattr(node, "workeroutput", {}).get(_OUTPUT_KEY, []))


def table(rows: list[tuple[str, float]]) -> list[str]:
    """The files that raised a process's peak the most, a line each: a file
    that ran in several processes by the one it raised most."""
    most: dict[str, float] = {}
    for file, rise in rows:
        most[file] = max(rise, most.get(file, 0.0))
    ranked = sorted(most.items(), key=lambda row: (-row[1], row[0]))
    return [f"{rise:7,.0f} MiB  {file}" for file, rise in ranked[:ROWS] if rise >= 1]


def pytest_terminal_summary(
    terminalreporter: Any, exitstatus: int, config: pytest.Config
) -> None:
    lines = table(config._vera_memory_rows)  # type: ignore[attr-defined]
    if lines:
        terminalreporter.write_sep(
            "-", "the files that raised a process's peak memory the most")
        for line in lines:
            terminalreporter.write_line(line)
