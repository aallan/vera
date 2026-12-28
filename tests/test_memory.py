"""A test process's memory (tests/memory.py): the budget each test file has,
the table of the files that used the most, and garbage collected in time.

1. **The count**: a rise of the process's peak is counted to the file whose
   test was running, and a file is over its budget once.
2. **The plugin**: pytest run in a subprocess over synthetic files.  A file
   that keeps what its tests make fails by name and its remaining tests do not
   run, one that drops it passes, the table reaches the summary from an xdist
   worker, and a compiler's cyclic garbage does not wait for a quarter of what
   the collection left alive, nor one run's memory beside the next's.
3. **The wiring**: the repository's conftest loads the plugin, and every
   exemption names a file and a reason.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from tests import memory

ROOT = Path(__file__).resolve().parent.parent

_needs_a_peak = pytest.mark.skipif(
    memory.peak_mib() is None, reason="this platform does not say a process's peak memory")


# ---------------------------------------------------------------------------
# 1. The count
# ---------------------------------------------------------------------------


@pytest.fixture
def peak(monkeypatch: pytest.MonkeyPatch) -> list[float]:
    """The process's peak, as this test sets it."""
    now = [1000.0]
    monkeypatch.setattr(memory, "peak_mib", lambda: now[0])
    return now


def test_a_rise_is_the_file_s_that_was_running(peak: list[float]) -> None:
    rises = memory.Rises(100)
    peak[0] = 1400
    rises.start()  # what collection took is no file's
    peak[0] = 1430
    assert not rises.read("a")
    peak[0] = 1450
    assert not rises.read("b")
    peak[0] = 1455
    assert not rises.read("a")
    assert rises.by_file == {"a": 35, "b": 20}


def test_a_file_crosses_its_budget_once(peak: list[float]) -> None:
    rises = memory.Rises(100)
    peak[0] += 100
    assert not rises.read("a")
    assert not rises.over("a")
    peak[0] += 1
    assert rises.read("a")
    assert rises.over("a")
    peak[0] += 50
    assert not rises.read("a")
    assert not rises.over("b")


def test_an_exempt_file_has_a_budget_of_its_own(
        peak: list[float], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setitem(memory.EXEMPT, "a", (500, "a reason"))
    rises = memory.Rises(100)
    peak[0] += 500
    assert not rises.read("a")
    peak[0] += 1
    assert rises.read("a")


# A process whose own image has held 200 MiB.  The other two figures are what
# a reader of the wrong line would give.
_STATUS = "Name:\tpython\nVmPeak:\t 1024000 kB\nVmHWM:\t  204800 kB\nVmRSS:\t  102400 kB\n"


def test_linux_s_peak_is_the_one_of_the_process_s_own_image() -> None:
    assert memory.image_peak_mib(_STATUS) == 200.0
    assert memory.image_peak_mib("Name:\tkthreadd\nState:\tS (sleeping)\n") is None


def test_on_linux_the_peak_is_read_from_the_image_not_from_getrusage(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """`getrusage` on Linux gives a process the peak of the image that started
    it too.  This process's own `getrusage` figure is not 200 MiB."""
    status = tmp_path / "status"
    status.write_text(_STATUS, encoding="utf-8")
    monkeypatch.setattr(memory.sys, "platform", "linux")
    monkeypatch.setattr(memory, "_STATUS_FILE", str(status), raising=False)
    assert memory.peak_mib() == 200.0
    monkeypatch.setattr(memory, "_STATUS_FILE", str(tmp_path / "none"))
    assert memory.peak_mib() is None


def test_linux_and_macos_say_a_process_s_peak() -> None:
    """A budget that reads no peak holds nothing, and says nothing of it."""
    if sys.platform in ("linux", "darwin"):
        peak = memory.peak_mib()
        assert peak is not None and peak > 1


def test_a_platform_that_gives_no_peak_holds_no_budget(
        monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(memory.sys, "platform", "win32")
    monkeypatch.setattr(memory, "resource", None)
    assert memory.peak_mib() is None
    rises = memory.Rises(0)
    rises.start()
    assert not rises.read("a")
    assert rises.by_file == {}


def test_the_table_is_the_most_each_file_raised_one_process() -> None:
    rows = [("a", 10.0), ("b", 30.0), ("a", 20.0), ("none", 0.4)]
    assert memory.table(rows) == ["     30 MiB  b", "     20 MiB  a"]
    many = [(f"f{n:02}", float(n + 1)) for n in range(40)]
    assert len(memory.table(many)) == memory.ROWS
    assert memory.table(many)[0].endswith("f39")


# ---------------------------------------------------------------------------
# 2. The plugin
# ---------------------------------------------------------------------------

_KEEPS = '''
import pytest

_kept = []


@pytest.mark.parametrize("n", range(12))
def test_keeps(n):
    _kept.append(b"x" * (20 << 20))
'''

_DROPS = '''
import pytest


@pytest.mark.parametrize("n", range(12))
def test_drops(n):
    assert len(b"x" * (20 << 20)) == 20 << 20
'''

# Four million objects are alive when collection ends, as after the suite's.
# Each test then leaves 20,000 objects in cycles, holding 8 MiB between them.
_GARBAGE = '''
import pytest

_alive = [[n] for n in range(4_000_000)]


@pytest.mark.parametrize("n", range(40))
def test_leaves_cycles(n):
    first = [b"x" * (8 << 20)]
    last = first
    for _ in range(20_000):
        last = [last]
    first.append(last)
'''


# A run's memory as `wasmtime` holds it: 40 MiB behind Python objects that
# refer to each other, too few for the collector to run for.
_NATIVE = '''
import pytest


@pytest.mark.parametrize("n", range(12))
def test_runs(n):
    store = [b"x" * (40 << 20)]
    store.append([store])
'''


# A fixture whose finaliser keeps 200 MiB and then raises.
_FINALISER_RAISES = '''
import pytest

_kept = []


@pytest.fixture
def takes():
    yield
    _kept.append(b"x" * (200 << 20))
    raise RuntimeError("the finaliser's own error")


def test_takes(takes):
    pass
'''

_LATER = '''

def test_later():
    pass
'''


# A process that holds 512 MiB while it runs the command it is given.
_LARGER = '''
import json
import subprocess
import sys

held = b"x" * (512 << 20)
result = subprocess.run(
    json.loads(sys.argv[1]), capture_output=True, text=True, encoding="utf-8", check=False)
sys.stdout.write(result.stdout)
sys.stderr.write(result.stderr)
sys.exit(result.returncode if held else 2)
'''


def _command(tmp_path: Path, source: str, *args: str) -> list[str]:
    (tmp_path / "pytest.ini").write_text("[pytest]\n", encoding="utf-8")
    (tmp_path / "test_it.py").write_text(source, encoding="utf-8")
    return [sys.executable, "-m", "pytest", "-q", "-p", "tests.memory", "-p", "no:cacheprovider",
            "-c", str(tmp_path / "pytest.ini"), "--rootdir", str(tmp_path), *args]


def _run(tmp_path: Path, command: list[str]) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, "PYTHONPATH": str(ROOT)}
    env.pop("PYTEST_ADDOPTS", None)
    return subprocess.run(
        command, cwd=tmp_path, env=env, capture_output=True, text=True,
        encoding="utf-8", check=False,
    )


def _pytest(tmp_path: Path, source: str, *args: str) -> subprocess.CompletedProcess[str]:
    return _run(tmp_path, _command(tmp_path, source, *args))


@_needs_a_peak
@pytest.mark.parametrize("workers", ["0", "1"])
def test_a_file_that_keeps_its_results_fails_by_name(tmp_path: Path, workers: str) -> None:
    """Twelve tests keep 20 MiB each under a budget of 100: the test that
    crosses it is an error that names the file, and the rest do not run."""
    result = _pytest(tmp_path, _KEEPS, "--memory-budget=100", "-n", workers)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "test_it.py has raised this process's peak memory by 1" in result.stdout, result.stdout
    assert "over the budget of 100 MiB" in result.stdout, result.stdout
    last = result.stdout.splitlines()[-1]
    assert "1 error" in last and "skipped" in last, last
    table = result.stdout.partition("raised a process's peak memory the most")[2]
    assert "MiB  test_it.py" in table, result.stdout


@_needs_a_peak
def test_a_run_started_by_a_larger_process_is_read_by_its_own_peak(tmp_path: Path) -> None:
    """The process that starts this run holds 512 MiB, more than the run ever
    does.  Linux's `getrusage` gives the run that peak as its own, and by it
    the twelve tests raise nothing: the file passes, whatever it keeps."""
    (tmp_path / "larger.py").write_text(_LARGER, encoding="utf-8")
    command = _command(tmp_path, _KEEPS, "--memory-budget=100", "-n", "0")
    result = _run(tmp_path, [sys.executable, str(tmp_path / "larger.py"), json.dumps(command)])
    assert result.returncode == 1, result.stdout + result.stderr
    assert "test_it.py has raised this process's peak memory by 1" in result.stdout, result.stdout
    assert "over the budget of 100 MiB" in result.stdout, result.stdout


@_needs_a_peak
def test_the_same_file_passes_under_a_budget_it_keeps_to(tmp_path: Path) -> None:
    result = _pytest(tmp_path, _KEEPS, "--memory-budget=500", "-n", "0")
    assert result.returncode == 0, result.stdout + result.stderr


@_needs_a_peak
def test_a_file_that_drops_its_results_passes(tmp_path: Path) -> None:
    result = _pytest(tmp_path, _DROPS, "--memory-budget=100", "-n", "0")
    assert result.returncode == 0, result.stdout + result.stderr


@_needs_a_peak
def test_a_teardown_that_raises_is_charged_to_its_own_file(tmp_path: Path) -> None:
    """The first file's only test takes 200 MiB in a finaliser that raises.
    The next file takes nothing, so it passes, and the finaliser's exception
    is the one reported."""
    (tmp_path / "test_next.py").write_text(_LATER, encoding="utf-8")
    result = _pytest(tmp_path, _FINALISER_RAISES, "--memory-budget=100", "-n", "0")
    assert result.returncode == 1, result.stdout + result.stderr
    assert "RuntimeError: the finaliser's own error" in result.stdout, result.stdout
    assert "has raised this process's peak memory" not in result.stdout, result.stdout
    last = result.stdout.splitlines()[-1]
    assert "2 passed" in last and "1 error" in last, last
    table = result.stdout.partition("raised a process's peak memory the most")[2]
    assert "MiB  test_it.py" in table, result.stdout
    assert "test_next.py" not in table, result.stdout


@_needs_a_peak
def test_a_teardown_that_raises_still_marks_its_file_over_budget(tmp_path: Path) -> None:
    result = _pytest(
        tmp_path, _FINALISER_RAISES + _LATER, "--memory-budget=100", "-n", "0")
    assert result.returncode == 1, result.stdout + result.stderr
    assert "RuntimeError: the finaliser's own error" in result.stdout, result.stdout
    assert "has raised this process's peak memory" not in result.stdout, result.stdout
    last = result.stdout.splitlines()[-1]
    assert "1 passed" in last and "1 skipped" in last and "1 error" in last, last


@_needs_a_peak
def test_garbage_does_not_wait_for_a_share_of_the_collection(tmp_path: Path) -> None:
    """The cycles hold 320 MiB between them.  With the collection's objects
    counted, no full collection runs before the last test."""
    result = _pytest(tmp_path, _GARBAGE, "--memory-budget=160", "-n", "0")
    assert result.returncode == 0, result.stdout + result.stderr


@_needs_a_peak
def test_a_run_s_memory_does_not_wait_beside_the_next(tmp_path: Path) -> None:
    """The twelve tests hold 480 MiB between them, and each holds 40."""
    result = _pytest(tmp_path, _NATIVE, "--memory-budget=160", "-n", "0")
    assert result.returncode == 0, result.stdout + result.stderr


# ---------------------------------------------------------------------------
# 3. The wiring
# ---------------------------------------------------------------------------


def test_the_suite_runs_under_the_budget(pytestconfig: pytest.Config) -> None:
    """The plugin is loaded, and a run that names no budget has the module's.
    This run may have been given another, so its own value is not read."""
    assert pytestconfig.pluginmanager.has_plugin("tests.memory")
    parser = pytest.Parser(_ispytest=True)
    memory.pytest_addoption(parser)
    assert parser.parse_known_args([]).memory_budget == memory.BUDGET_MIB


def test_every_exemption_names_a_file_and_a_reason() -> None:
    for file, (budget, reason) in memory.EXEMPT.items():
        assert (ROOT / file).is_file(), file
        assert budget > memory.BUDGET_MIB, file
        assert reason.strip(), file
