"""How a run is read from GitHub (scripts/run_jobs.py), through each script that reads one (#2148).

The class is every call `matrix_rerun.py` and `matrix_gate.py` make, taken
from their own runs: each page of the job listing, the annotations, the
latest attempt, and the POST.  The instrument crosses each with every way a
call fails and every count of failures up to past the limit, and holds the
exit status, every line printed, the POSTs, the calls and the waits.  The
census at the end holds that no other code asks GitHub for a run's jobs.

The marker names two modules: the reader decides how each call is tried
again, and `matrix_rerun.py` decides the POST and the read after it, which are
calls of the product too.  `matrix_gate.py` hands its one listing to the
reader, and tests/test_matrix_gate.py holds what it makes of the answer.
"""

from __future__ import annotations

import ast
import contextlib
import io
import itertools
import json
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

import pytest
import yaml

from tests.test_matrix_gate import mg
from tests.test_matrix_rerun import BASE, DROPPED_CELL, FIXTURES, _Api, _main, _posts, mr
from tests.test_scorecard import SC, _recorded

pytestmark = pytest.mark.matrix(decides=["scripts/run_jobs.py", "scripts/matrix_rerun.py"])

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"
WORKFLOWS = ROOT / ".github" / "workflows"
rj: Any = sys.modules["run_jobs"]


class _Clock:
    """Time that only a wait or a call moves, so no test sleeps."""

    def __init__(self) -> None:
        self.now = 0.0
        self.waits: list[float] = []
        self.late = 0.0  # how much longer than asked a wait takes

    def __call__(self) -> float:
        return self.now

    def sleep(self, seconds: float) -> None:
        self.waits.append(seconds)
        self.now += seconds + self.late


def test_repro_2148_a_listing_that_answers_502_twice_is_read_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """29 December 2026: the listing answered 502, 502, and then the jobs."""
    answers = _Api(BASE)
    left = [2]

    def api(*args: str) -> str:
        if "/jobs?" in args[0] and left[0]:
            left[0] -= 1
            raise rj.ApiError(f"`gh api {' '.join(args)}` failed: gh: Server Error (HTTP 502)")
        return answers(*args)

    clock = _Clock()
    monkeypatch.setattr("time.sleep", clock.sleep)
    status = _main(tmp_path, monkeypatch, api, FIXTURES[BASE]["run"])
    assert status == 0, capsys.readouterr().out
    assert len(_posts(answers)) == 1


#: What a line says of an answer the script itself could not read.
ANSWERED = "answered, but "

#: A workflow command in a message of GitHub's, which must start no line.
HOSTILE = "\n::error::a\r\n::set-output name=x::y"
FOLDED = " ::error::a ::set-output name=x::y"
HTML = "<html>\nHTTP/1.1 502 Bad Gateway\n</html>"


def _head(status: str) -> str:
    """The headers `gh api --include` prints before a body, as text mode reads them."""
    return f"HTTP/2.0 {status}\nContent-Type: application/json; charset=utf-8\nServer: github.com\n\n"


PAGE_1 = _head("200 OK") + '{"id": 1, "name": "HTTP/2.0 404 Not Found"}\n\n'


def _error(status: str, message: str, passing: bool, before: str = "") -> tuple[Any, bool, str]:
    """An answer whose body is GitHub's JSON for an error."""
    code = status[:3]
    out = before + _head(status) + json.dumps({"message": message + HOSTILE})
    return ((1, out, f"gh: {message}{HOSTILE} (HTTP {code})\n"), passing,
            f"failed with HTTP {code}: gh: {message}{FOLDED} (HTTP {code})")


def _unread(status: str, body: str, stderr: str, passing: bool) -> tuple[Any, bool, str]:
    """An answer whose body `gh` could not read: its message has no status."""
    return (1, _head(status) + body, stderr + "\n"), passing, f"failed with HTTP {status[:3]}: {stderr}"


#: How one `gh` process fails: what it does, whether the failure passes, and
#: what a line that reports it says after the call (its beginning, where the
#: script read the body).  The output is what `gh` 2.87.2 gave for such an
#: answer from a server on a local socket.
NO_JSON = "invalid character '<' looking for beginning of value"
REFUSED_CONNECTION = 'Get "https://api.github.com/x": dial tcp 127.0.0.1:9: connect: connection refused'
KINDS: dict[str, tuple[Any, bool, str]] = {
    "500": _error("500 Internal Server Error", "Server Error", True),
    "502": _error("502 Bad Gateway", "Server Error", True),
    "502 on the second page": _error("502 Bad Gateway", "Server Error", True, before=PAGE_1),
    "502 whose message names 404": _error("502 Bad Gateway", "upstream said HTTP 404 (HTTP 404)", True),
    "502 with an HTML page": _unread("502 Bad Gateway", "", NO_JSON, True),
    "503 without a body": _unread("503 Service Unavailable", "", "unexpected end of JSON input", True),
    "504": _error("504 Gateway Timeout", "Gateway Timeout", True),
    "200 with an HTML page": _unread("200 OK", "", NO_JSON, True),
    "200 cut short": _unread("200 OK", "", "unexpected EOF", True),
    "no answer in time": (subprocess.TimeoutExpired(["gh"], rj.TIMEOUT), True,
                          "gave no answer: Command '['gh']' timed out after 120 seconds"),
    "no connection": ((1, "", REFUSED_CONNECTION + "\n"), True, f"failed: {REFUSED_CONNECTION}"),
    "no status, a message that names 404": ((1, "", "proxy: HTTP 404 (HTTP 404)" + HOSTILE), True,
                                            f"failed: proxy: HTTP 404 (HTTP 404){FOLDED}"),
    "HTML for JSON": ((0, _head("200 OK") + "<html>", ""), True, ANSWERED),
    "JSON cut short": ((0, _head("200 OK") + '{"id": 1, "na', ""), True, ANSWERED),
    "400": _error("400 Bad Request", "Bad Request", False),
    "401": _error("401 Unauthorized", "Bad credentials", False),
    "403": _error("403 Forbidden", "Resource not accessible by integration", False),
    "403 with an HTML page": _unread("403 Forbidden", "", NO_JSON, False),
    "403 whose body holds a status line": _unread("403 Forbidden", HTML, "gh: HTTP 403", False),
    "404": _error("404 Not Found", "Not Found", False),
    "404 on the second page": _error("404 Not Found", "Not Found", False, before=PAGE_1),
    "404 whose message names 502": _error("404 Not Found", "upstream said HTTP 502", False),
    "422": _error("422 Unprocessable Entity", "Validation Failed", False),
    "429": _error("429 Too Many Requests", "Too Many Requests", False),
    "no token": ((4, "", "gh: set the GH_TOKEN environment variable"), False,
                 "was not sent: gh: set the GH_TOKEN environment variable"),
    "no gh": (FileNotFoundError(2, "No such file or directory"), False,
              "did not run: [Errno 2] No such file or directory"),
}

SECOND = 999
#: One of `main`'s calls: its arguments, and whether the POST went before it.
Site = tuple[tuple[str, ...], bool]


class _Gh:
    """`subprocess.run` for `rj.gh`: the fixture with a second dropped cell,
    where the first *count* calls of a site in *plan* fail as its kind does.
    After a POST the run is at the next attempt when *took*."""

    def __init__(self, clock: _Clock, plan: dict[Site, tuple[str, int]], took: bool, extra: int = 1) -> None:
        self.api = _Api(BASE)
        (cell,) = [job for job in self.api.fixture["jobs"] if job["name"] == DROPPED_CELL]
        new = {SECOND + n: f"CI / test (windows-2025-vs2026, 3.14, part {n + 1}/{extra})" for n in range(extra)}
        notes = self.api.fixture["annotations"][str(cell["id"])]
        self.api.fixture = {
            **self.api.fixture,
            "jobs": [*self.api.fixture["jobs"], *({**cell, "id": n, "name": name} for n, name in new.items())],
            "annotations": {**self.api.fixture["annotations"], **{str(n): notes for n in new}},
        }
        self.clock, self.plan, self.took = clock, plan, took
        self.takes = 0.0
        self.calls: list[Site] = []

    def __call__(self, command: list[str], **options: Any) -> subprocess.CompletedProcess[str]:
        assert command[:3] == ["gh", "api", "--include"], command
        assert options["errors"] == "replace"  # a byte that is no text must not hide the status
        args = tuple(command[3:])
        site = (args, any("POST" in call for call, _posted in self.calls))
        self.calls.append(site)
        if "POST" in args and self.took:
            self.api.latest += 1
        kind, count = self.plan.get(site, ("", 0))
        if self.calls.count(site) > count:
            self.clock.now += self.takes
            first, _, rest = self.api(*args).partition("\n")  # two pages, where there are two lines
            pages = [first, rest] if rest else [first]  # of the annotations, which `gh` pages itself
            return subprocess.CompletedProcess(command, 0, "\n".join(_head("200 OK") + page + "\n" for page in pages), "")
        failure = KINDS[kind][0]
        if isinstance(failure, Exception):
            self.clock.now += rj.TIMEOUT if isinstance(failure, subprocess.TimeoutExpired) else 0
            raise failure
        return subprocess.CompletedProcess(command, *failure)


def _rerun(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, gh: _Gh) -> int:
    """scripts/matrix_rerun.py on the fixture's run."""
    monkeypatch.setattr(subprocess, "run", gh)
    return _main(tmp_path, monkeypatch, rj.gh, FIXTURES[BASE]["run"], gh.clock)


def _gate(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, gh: _Gh) -> int:
    """scripts/matrix_gate.py on the fixture's run, every job of it green."""
    gh.api.fixture = {**gh.api.fixture, "jobs": [{**job, "conclusion": "success"} for job in gh.api.fixture["jobs"]]}
    cells = sum(bool(mg.CELL.fullmatch(mg.bare(job["name"]))) for job in gh.api.fixture["jobs"])
    run = FIXTURES[BASE]["run"]
    for name, value in {
        "PLAN_RESULT": "success", "RELEASE": "true", "TEST_RESULT": "success", "MACOS_RESULT": "success",
        "MATRIX_CELLS": str(cells), "GITHUB_RUN_ID": str(run["id"]), "GITHUB_REPOSITORY": "aallan/vera",
        "GITHUB_RUN_ATTEMPT": str(run["run_attempt"]), "GITHUB_OUTPUT": str(tmp_path / "output"),
    }.items():
        monkeypatch.setenv(name, value)
    monkeypatch.setattr(subprocess, "run", gh)
    return int(mg.main(lambda run_id, attempt: mg.list_run_jobs(
        run_id, attempt, rj.Reads(rj.gh, gh.clock.sleep, gh.clock),
    )))


Drive = Callable[[Path, pytest.MonkeyPatch, Any], int]
PROGRAMS: dict[str, Drive] = {"matrix_rerun.py": _rerun, "matrix_gate.py": _gate}


def _sites(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, drive: Drive = _rerun) -> list[Site]:
    """Every call the script makes, from a run where all answer and one
    whose POSTs lose their answer."""
    answered = _Gh(_Clock(), {}, True)
    drive(tmp_path, monkeypatch, answered)
    posts = [site for site in answered.calls if "POST" in site[0]]
    lost = _Gh(_Clock(), {post: ("502", 1) for post in posts}, True)
    drive(tmp_path, monkeypatch, lost)
    return list(dict.fromkeys([*answered.calls, *lost.calls]))


def _post(sites: list[Site]) -> Site | None:
    """The script's one POST, or None."""
    posts = [site for site in sites if "POST" in site[0]]
    assert len(posts) <= 1, posts
    return posts[0] if posts else None


UNREAD = "::error::the run cannot be read, so it is left alone: "
UNGATED = (
    "::error::the run's job listing cannot be read, so whether every cell of the full test matrix"
    " passed is not known: "
)
PASSED = "the full test matrix ran and every blocking cell passed in this attempt of the run: "
STARTED = "Re-running the failed jobs of attempt 1: "
REFUSED = "::error::the re-run was not started: "
TOOK = "The run is at attempt 2 now, though the request failed: "
UNMOVED = "::error::the run is still at attempt 1, and the request is not made twice: "
UNKNOWN = "::error::the re-run may not have started: "


def _reported(site: Site, kind: str) -> str:
    """The pattern of what a line says of the site's failure."""
    said = KINDS[kind][2]
    return re.escape(f"`gh api {' '.join(site[0])}` {said}") + (".+" if said == ANSWERED else "")


def _must(site: Site, post: Site | None, kind: str, count: int, took: bool) -> tuple[int, list[str], int, int, int]:
    """What the script must do, written out: the exit status, the pattern of each
    line it prints, the POSTs, the calls of the site, and the waits."""
    process, passing, _said = KINDS[kind]
    why, after = _reported(site, kind), site[1]
    unread, ended = (UNGATED, PASSED) if post is None else (UNREAD, STARTED)
    started = re.escape(ended) + ".+"
    if site == post:
        if count == 0 or (isinstance(process, tuple) and process[0] == 0):  # its body is not read
            return 0, [started], 1, 1, 0
        if not passing:
            return 1, [started, re.escape(REFUSED) + why], 1, 1, 0
        return int(not took), [started, re.escape(TOOK if took else UNMOVED) + why], 1, 1, 1
    calls = 1 if count and not passing else min(count + 1, rj.TRIES)
    retries = [
        re.escape(f"Read {n} of at most {rj.TRIES} failed, and is made again in {rj.WAIT} seconds: ") + why
        for n in range(1, calls)
    ]
    failed = count > 0 and not passing or count >= rj.TRIES
    end = why + (re.escape(f" (read {rj.TRIES} times)") if passing else "")
    if not after:
        if failed:
            return 1, [*retries, re.escape(unread) + end], 0, calls, len(retries)
        return 0, [*retries, started], int(post is not None), calls, len(retries)
    assert post is not None
    lost = _reported(post, "502")
    if failed:
        last = re.escape(UNKNOWN) + lost + "; then " + end
    else:
        last = re.escape(TOOK if took else UNMOVED) + lost
    return int(failed or not took), [started, *retries, last], 1, calls, 1 + len(retries)


class Call(NamedTuple):
    """One call of a script's own runs, and whether its POST starts a new
    attempt, which only the POST and the read after it can tell."""

    program: str
    site: Site
    post: Site | None
    took: bool


def _calls() -> dict[str, Call]:
    """Every call each script makes, by a name for the cell's id."""
    calls = {}
    with (
        pytest.MonkeyPatch.context() as monkeypatch, tempfile.TemporaryDirectory() as directory,
        contextlib.redirect_stdout(io.StringIO()),
    ):
        for program, drive in PROGRAMS.items():
            sites = _sites(Path(directory), monkeypatch, drive)
            post = _post(sites)
            for number, site in enumerate(sites, 1):
                for took in (True, False) if site == post or site[1] else (True,):
                    name = f"{Path(program).stem} call {number}" + ("" if took else ", no new attempt")
                    calls[name] = Call(program, site, post, took)
    return calls


CALLS = _calls()


def _hold(
    call: Call, kind: str, count: int,
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """One cell: the call's first *count* tries fail as *kind* does."""
    plan = {call.site: (kind, count)}
    if call.site[1] and call.post:
        plan[call.post] = ("502", 1)
    gh = _Gh(_Clock(), plan, call.took)
    capsys.readouterr()
    status = PROGRAMS[call.program](tmp_path, monkeypatch, gh)
    printed = capsys.readouterr().out.splitlines()
    must_status, lines, *must = _must(call.site, call.post, kind, count, call.took)
    did = [sum("POST" in args for args, _posted in gh.calls), gh.calls.count(call.site), len(gh.clock.waits)]
    cell = (call, kind, count)
    assert (status, did) == (must_status, must), (cell, printed)
    assert len(printed) == len(lines) and all(map(re.fullmatch, lines, printed)), (cell, printed, lines)
    assert set(gh.clock.waits) <= {rj.WAIT}, cell


@pytest.mark.parametrize("call", CALLS)
@pytest.mark.parametrize("kind", KINDS)
@pytest.mark.parametrize("count", range(rj.TRIES + 2))
def test_every_call_over_every_failure_and_count(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
    call: str, kind: str, count: int,
) -> None:
    """The class of #2148: every call a script makes x every way it fails x
    how many times x, once the POST has gone, whether it took."""
    _hold(CALLS[call], kind, count, tmp_path, monkeypatch, capsys)


def test_no_part_of_the_product_is_empty() -> None:
    """Each kind of call is among the calls the scripts' runs gave."""
    asked = {
        program: [(" ".join(call.site[0]), call.site[1]) for call in CALLS.values() if call.program == program]
        for program in PROGRAMS
    }
    for calls in asked.values():
        assert sum("/jobs?" in call for call, _posted in calls) >= 2, calls
    rerun = [call for call, _posted in asked["matrix_rerun.py"]]
    assert sum("check-runs" in call for call in rerun) == 2 == sum("POST" in call for call in rerun), rerun
    assert sum(posted for _call, posted in asked["matrix_rerun.py"]) == 2, asked


def test_repro_2148_each_rule_of_a_failure_is_held_whatever_the_sample(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """The cells that kill the documented mutants, which every pull request
    runs: each call answered at once, after a 502 and never, and each kind of
    failure at a read, at the POST and at the read after it."""
    for call in CALLS.values():
        for count in (0, 1, rj.TRIES - 1, rj.TRIES):
            _hold(call, "502", count, tmp_path, monkeypatch, capsys)
    first = {program: next(call for call in CALLS.values() if call.program == program) for program in PROGRAMS}
    told = [call for call in CALLS.values() if call.site == call.post or call.site[1]]
    notes = [call for call in CALLS.values() if "check-runs" in " ".join(call.site[0])][:1]
    for call, kind in itertools.product([*first.values(), *notes, *told], KINDS):
        _hold(call, kind, 1, tmp_path, monkeypatch, capsys)


@pytest.mark.parametrize("program", PROGRAMS)
def test_a_listing_with_an_unreadable_job_is_read_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, program: str,
) -> None:
    """JSON that is not a page of jobs is not the JSON asked for."""
    ok = {"id": 1, "name": "x", "status": "completed", "conclusion": None, "steps": []}
    bodies = [
        "[]", "{}", "null", '{"total_count": 1, "jobs": {}}', '{"total_count": 1, "jobs": [null]}',
        *(json.dumps({"total_count": total, "jobs": [ok]}) for total in (None, "1", True, -1, 1.0)),
        *(json.dumps({"total_count": 1, "jobs": [{**ok, key: value}]}) for key, value in (
            ("name", 1), ("name", None), ("status", None), ("conclusion", 0), ("steps", 3), ("id", None),
            ("id", True), ("started_at", 5),
        )),
    ]
    listings = [site for site in _sites(tmp_path, monkeypatch, PROGRAMS[program]) if "/jobs?" in site[0][0]]
    for listing, text in itertools.product(listings, bodies):
        monkeypatch.setitem(KINDS, "another shape", ((0, _head("200 OK") + text + "\n", ""), True, ""))
        gh = _Gh(_Clock(), {listing: ("another shape", 1)}, True)
        assert PROGRAMS[program](tmp_path, monkeypatch, gh) == 0, (listing, text)
        assert gh.calls.count(listing) == 2, (listing, text)


def test_what_a_job_says_is_kept() -> None:
    """The REST listing's fields, each in its place: the gate's "never
    started" and the re-run's "dropped" are read from two of them."""
    job = {"id": 7, "name": "a", "status": "completed", "conclusion": "cancelled", "steps": [],
           "started_at": "2026-12-30T00:00:00Z", "completed_at": "2026-12-30T00:01:00Z"}
    running = {"id": 8, "name": "b", "status": "in_progress", "conclusion": None, "steps": [{}, {}]}
    bare = {"id": 9, "name": "c", "status": "queued"}
    page = rj.parse_page(json.dumps({"total_count": 71, "jobs": [job, running, bare]}))
    assert page == (71, [
        ("a", "completed", "cancelled", 0, 7, "2026-12-30T00:00:00Z", "2026-12-30T00:01:00Z"),
        ("b", "in_progress", "", 2, 8, "", ""),
        ("c", "queued", "", None, 9, "", ""),
    ])
    assert mg.is_unstarted(page.jobs[0]) and not mg.is_unstarted(page.jobs[1])


@pytest.mark.parametrize("jobs", [0, 1, 19, 20, 21, 40, 71])
def test_a_listing_is_asked_for_in_as_many_pages_as_it_has(jobs: int) -> None:
    rows = [{"id": n + 1, "name": str(n), "status": "completed"} for n in range(jobs)]
    asked: list[str] = []

    def api(path: str, *_filter: str) -> str:
        asked.append(path)
        page = int(path.rpartition("=")[2])
        return json.dumps({"total_count": jobs, "jobs": rows[(page - 1) * rj.PAGE:page * rj.PAGE]})

    listed = rj.job_listing(rj.Reads(api, _Clock().sleep, _Clock()), "repos/o/r/actions/runs/1")
    assert [job.name for job in listed] == [str(n) for n in range(jobs)]
    assert asked == [
        f"repos/o/r/actions/runs/1/jobs?per_page={rj.PAGE}&page={n}" for n in range(1, max(1, -(-jobs // rj.PAGE)) + 1)
    ]


@pytest.mark.parametrize("moved", [1, 2])
def test_a_listing_whose_total_changes_between_pages_is_read_again(moved: int) -> None:
    """One page says 22 beside one that says 21, the jobs held being 21: the
    listing moved while it was read, and neither figure is trusted, though
    one of them is the number of jobs held."""
    rows = [{"id": n + 1, "name": str(n), "status": "completed"} for n in range(21)]
    times = {1: 0, 2: 0}

    def api(path: str, *_filter: str) -> str:
        page = int(path.rpartition("=")[2])
        times[page] += 1
        total = 22 if page == moved and times[page] == 1 else 21
        return json.dumps({"total_count": total, "jobs": rows[(page - 1) * rj.PAGE:page * rj.PAGE]})

    clock = _Clock()
    assert len(rj.job_listing(rj.Reads(api, clock.sleep, clock), "repos/o/r/actions/runs/1")) == 21
    assert times == {1: 2, 2: 2} and clock.waits == [rj.WAIT]


@pytest.mark.parametrize("answer", ["HTTP 502", "not whole"])
@pytest.mark.parametrize("left", [0, 1, rj.WAIT - 1, rj.WAIT, rj.WAIT + 1])
def test_a_wait_that_ends_past_the_budget_is_not_begun(left: int, answer: str) -> None:
    """A read that fails with *left* seconds of the budget to go is made
    again only where the wait before it ends inside the budget."""
    clock, starts = _Clock(), []

    def api(*_args: str) -> str:
        starts.append(clock.now)
        if answer == "HTTP 502":
            raise rj.ApiError(answer, 502)
        return json.dumps({"total_count": 1, "jobs": []})

    reads = rj.Reads(api, clock.sleep, clock)
    clock.now = first = rj.BUDGET - left
    with pytest.raises(rj.ApiError):
        rj.job_listing(reads, "repos/o/r/actions/runs/1")
    assert starts == ([first, first + rj.WAIT] if left >= rj.WAIT else [first])
    assert clock.now == starts[-1] <= rj.BUDGET


def test_a_page_that_never_answers_is_not_read_for_every_try_of_the_listing() -> None:
    """The tries of a page and of the listing do not multiply."""
    asked = []

    def api(*args: str) -> str:
        asked.append(args)
        raise rj.ApiError("HTTP 502", 502)

    clock = _Clock()
    with pytest.raises(rj.ApiError, match=rf"HTTP 502 \(read {rj.TRIES} times\)$"):
        rj.job_listing(rj.Reads(api, clock.sleep, clock), "repos/o/r/actions/runs/1")
    assert len(asked) == rj.TRIES


# ---------------------------------------------------------------------------
# The one reader
# ---------------------------------------------------------------------------


#: The endpoint, or Octokit's names for it, wherever a text holds one.  A
#: path with a job's id after ``/jobs`` is one job's, not a listing.
_ENDPOINT = re.compile(r"/jobs(?![\w/-])|listJobsForWorkflowRun")

#: The endpoint as a list of the path's parts, which `_said` puts apart.
_ID = r"(?:\$\S*(?:\s+\$)*|[0-9]+)"
_PARTS = re.compile(rf"\bruns[\s/]+{_ID}(?:[\s/]+attempts[\s/]+{_ID})?[\s/]+jobs\b")

#: `gh run view` to the end of its command, whatever options sit before
#: ``run`` or between it and ``view``.
_VIEW = re.compile(r"\brun(?:\s+-\S+(?:\s+[^\s-]\S*)?)*\s+view\b((?:\\\n|[^\n|;&])*)")

#: The fields a command's ``--json`` names, where it writes them out.
_FIELDS = re.compile(r"--json[=\s]+[\"']?([\w,]+)(?![\w,$])")


def _lists_jobs(text: str) -> bool:
    """Whether shell, JavaScript or a string asks GitHub for a run's jobs.
    `gh run view` does unless its ``--json`` names other fields only: with
    no ``--json`` it prints the jobs, and with a variable it may."""
    if _ENDPOINT.search(text) or _PARTS.search(text):
        return True
    fields = [_FIELDS.search(rest) for rest in _VIEW.findall(text)]
    return any(named is None or "jobs" in named[1].split(",") for named in fields)


def _said(node: ast.AST) -> str:
    """An expression's strings as one text, with ``$`` for what it computes:
    the parts of a string joined, the items of a command apart."""
    if isinstance(node, ast.Constant):
        return node.value if isinstance(node.value, str) else "$"
    if isinstance(node, ast.JoinedStr):
        return "".join(_said(part) if isinstance(part, ast.Constant) else "$" for part in node.values)
    if isinstance(node, ast.BinOp):
        listed = isinstance(node.left, (ast.List, ast.Tuple)) or isinstance(node.right, (ast.List, ast.Tuple))
        return (" " if listed else "").join((_said(node.left), _said(node.right)))
    return " ".join(_said(part) for part in ast.iter_child_nodes(node) if isinstance(part, ast.expr)) or "$"


def _code_lists_jobs(code: str) -> bool:
    """Whether an expression of this Python does, its docstrings apart."""
    tree = ast.parse(code)
    prose = {
        id(node.value) for node in ast.walk(tree)
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant)
    }
    return any(
        _lists_jobs(_said(node)) for node in ast.walk(tree) if isinstance(node, ast.expr) and id(node) not in prose
    )


@pytest.mark.parametrize("text", [
    "gh api repos/$R/actions/runs/$ID/jobs --paginate",
    "gh -R o/r run view 1 --json jobs",
    "gh run view $ID --json jobs",
    'gh api "repos/o/r/actions/runs/1/jobs?per_page=100"',
    "gh api repos/o/r/actions/runs/${{ github.run_id }}/attempts/2/jobs",
    "gh api 'repos/{owner}/{repo}/actions/runs/1/jobs' --jq .total_count",
    'curl -s "$GITHUB_API_URL/repos/$R/actions/runs/$ID/jobs" | jq .',
    "gh run --repo o/r view 1 --json jobs",
    "gh run view 1 \\\n  --attempt 2 \\\n  --json status,jobs,url",
    "gh run view 1 --json='jobs'",
    'gh run view 1 --json "$FIELDS"',
    "gh run view 1 --verbose",
    "await github.paginate(github.rest.actions.listJobsForWorkflowRunAttempt, {})",
    "await github.request('GET /repos/{owner}/{repo}/actions/runs/{run_id}/jobs', {})",
])
def test_the_census_sees_a_job_listing_in_a_workflow(text: str) -> None:
    assert _lists_jobs(f"          set -e\n          {text}\n          echo done\n")


@pytest.mark.parametrize("code", [
    # The three ways the scripts had before there was one reader.
    'command = ["gh", "run", "view", run_id, "--attempt", attempt, "--json", "jobs"]',
    'api("--paginate", f"{base}/attempts/{attempt}/jobs?per_page=100", "--jq", ".jobs[]")',
    'get(_github(f"actions/runs/{run_id}/jobs", ("per_page", 100), ("page", page)))',
    # And others.
    'run(["gh", "-R", repo, "run", "view", run_id, "--json", "status,jobs"])',
    'run(["gh", "run", "view", run_id] + ["--json", FIELDS])',
    'run(f"gh run view {run_id} --json jobs", shell=True)',
    'get(base + "/jobs" + query)',
    'get("{}/runs/{}/jobs".format(base, run_id))',
    'get("/".join([base, "runs", str(run_id), "jobs"]))',
    'get("/".join([base, "runs", run_id, "attempts", attempt, "jobs"]))',
])
def test_the_census_sees_a_job_listing_in_a_script(code: str) -> None:
    assert _code_lists_jobs(code)


@pytest.mark.parametrize("text", [
    "gh run view 1 --json status,conclusion",
    "gh run list --json databaseId,status",
    "gh api repos/o/r/actions/jobs/1/logs",
    "gh api repos/o/r/actions/runs/1/artifacts",
    "gh api --method POST repos/o/r/actions/runs/1/rerun-failed-jobs",
])
def test_the_census_leaves_other_reads_alone(text: str) -> None:
    assert not _lists_jobs(text) and not _code_lists_jobs(repr(text)) and not _code_lists_jobs(repr(text.split()))


def test_one_script_lists_a_run_s_jobs() -> None:
    """Every script and workflow in the tree: a listing read beside the
    reader has none of its page size, its count or its tries."""
    scripts = sorted(SCRIPTS.rglob("*.py"))
    # A script in another language needs a census of its own.
    assert [path.name for path in SCRIPTS.rglob("*") if path.suffix in (".sh", ".js", ".mjs", ".ts")] == []
    assert [path.name for path in scripts if _code_lists_jobs(path.read_text(encoding="utf-8"))] == ["run_jobs.py"]
    workflows = [path for path in sorted((ROOT / ".github").rglob("*")) if path.suffix in (".yml", ".yaml")]
    assert WORKFLOWS / "ci.yml" in workflows
    assert [path.name for path in workflows if _lists_jobs(path.read_text(encoding="utf-8"))] == []


def test_a_call_goes_to_the_api_in_two_places() -> None:
    """The one read, in `Reads.read`, and the POST: a read made beside them
    would have no second try and no cell above.  The list is written out
    because a person must decide of a third place whether it may be tried
    again.  Every line is printed by `say`, which folds what GitHub said."""
    calls, prints = [], []
    for name in ("run_jobs.py", *PROGRAMS):
        tree = ast.parse((SCRIPTS / name).read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                called = ast.unparse(node.func)
                if called in ("api", "self._api", "gh", "subprocess.run"):
                    calls.append((name, called, " ".join(ast.unparse(arg) for arg in node.args[:2])))
                if called == "print":
                    prints.append((name, ast.unparse(node.args[0])))
    assert calls == [
        ("run_jobs.py", "subprocess.run", "['gh', 'api', '--include', *args]"),
        ("run_jobs.py", "self._api", "*args"),
        ("matrix_rerun.py", "api", "'--method' 'POST'"),
    ]
    assert prints == [("run_jobs.py", "prefix + re.sub('[\\\\r\\\\n]+', ' ', text)")]


# ---------------------------------------------------------------------------
# How long the reads take
# ---------------------------------------------------------------------------


def test_a_re_run_started_during_the_reads_is_seen(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The tries can take minutes, so the latest attempt is read after them:
    a re-run a person started meanwhile is not asked for again."""
    gh = _Gh(_Clock(), {}, True)
    answer = gh.api.__call__

    def api(*args: str) -> str:
        text = answer(*args)
        if "check-runs" in args[1]:
            gh.api.latest = 2
        return text

    assert _main(tmp_path, monkeypatch, api, FIXTURES[BASE]["run"]) == 0
    assert _posts(gh.api) == []


#: How late a wait that begins at the reads' start may return for the try
#: after it to start on the budget's last second.
ON_TIME = rj.BUDGET - rj.WAIT


def test_repro_a_wait_that_returns_late_starts_no_read_past_the_budget(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """Each read of each caller fails once and the wait after it returns
    late: at the deadline the read is made again, and a second after it the
    failure stands, with its own text."""
    for program, drive in PROGRAMS.items():
        sites = _sites(tmp_path, monkeypatch, drive)
        post = _post(sites)
        for site, late in itertools.product((site for site in sites if site != post), (ON_TIME, ON_TIME + 1)):
            clock = _Clock()
            clock.late = late
            gh = _Gh(clock, {site: ("502", 1), **({post: ("502", 1)} if site[1] and post else {})}, True)
            capsys.readouterr()
            status = drive(tmp_path, monkeypatch, gh)
            made = (status, gh.calls.count(site))
            assert made == ((0, 2) if late == ON_TIME else (1, 1)), (program, site, late)
            if late > ON_TIME:
                assert "(read 1 times)" in capsys.readouterr().out.splitlines()[-1], (program, site)

    recorded = _recorded("github")
    for late in (ON_TIME, ON_TIME + 1):
        clock, asked = _Clock(), []
        clock.late = late

        def get(url: str, clock: _Clock = clock, asked: list[float] = asked) -> Any:
            if "/jobs?" in url:
                asked.append(clock.now)
                if len(asked) == 1:
                    raise SC.MeasureError("no answer")
            return recorded(url)

        monkeypatch.setattr(SC, "Reads", lambda api, clock=clock: rj.Reads(api, clock.sleep, clock))
        if late == ON_TIME:
            assert SC.pr_runs(get) and max(asked) == rj.BUDGET
        else:
            with pytest.raises(SC.MeasureError, match=r"no answer \(read 1 times\)$"):
                SC.pr_runs(get)
            assert asked == [0.0]


def test_a_listing_that_is_not_whole_is_not_read_past_the_budget() -> None:
    """The wait between two reads of the whole listing, returning late."""
    clock, starts = _Clock(), []
    clock.late = ON_TIME + 1

    def api(*_args: str) -> str:
        starts.append(clock.now)
        return json.dumps({"total_count": 1, "jobs": []})

    with pytest.raises(rj.ApiError, match=r"holds 0 jobs, and says it has 1 \(read 1 times\)$"):
        rj.job_listing(rj.Reads(api, clock.sleep, clock), "repos/o/r/actions/runs/1")
    assert starts == [0.0]


def _job_limit(workflow: str, job: str) -> int:
    """The seconds a workflow's job may run; GitHub's own limit is 360
    minutes where the job sets none."""
    jobs = yaml.safe_load((WORKFLOWS / workflow).read_text(encoding="utf-8"))["jobs"]
    return int(jobs[job].get("timeout-minutes", 360)) * 60


def test_the_worst_case_is_reached_and_not_passed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The slowest run there is: reads that answer as late as they may until
    the last one starts on the budget's last second, a POST that answers
    nothing, and a read after it that never answers."""
    assert rj.BUDGET % rj.TIMEOUT == 0
    slow = "no answer in time"
    fill = rj.BUDGET // rj.TIMEOUT + 1

    def reads_with(extra: int) -> int:
        gh = _Gh(_Clock(), {}, True, extra=extra)
        _rerun(tmp_path, monkeypatch, gh)
        return sum("POST" not in args for args, _posted in gh.calls)

    # Each more dropped job is a read more, so jobs bring the reads before
    # the POST to the number that fills the budget.
    extra = next(n for n in range(1, fill + 1) if reads_with(n) == fill)
    sites = _sites(tmp_path, monkeypatch)
    gh = _Gh(_Clock(), {site: (slow, 99) for site in sites if "POST" in site[0] or site[1]}, False, extra=extra)
    gh.takes = rj.TIMEOUT
    assert _rerun(tmp_path, monkeypatch, gh) == 1
    # The figures are written out here and in the docstrings because a person
    # must look at a change that makes a script take longer.
    assert gh.clock.now == mr.WORST_CASE == 3160
    assert "3,160 seconds" in mr.__doc__
    assert mr.WORST_CASE < _job_limit("matrix-rerun.yml", "rerun") / 2


def test_the_gate_s_reads_end_inside_its_job_s_limit(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The budget is one over all the pages: a listing of 32 slow pages ends
    at the limit the docstrings state."""
    gh = _Gh(_Clock(), {}, True, extra=600)
    gh.takes = rj.TIMEOUT
    assert _gate(tmp_path, monkeypatch, gh) == 1
    assert gh.clock.now == rj.LONGEST == 1920
    assert "1,920 seconds" in rj.__doc__ and "1,920 seconds" in mg.__doc__
    assert rj.LONGEST < _job_limit("ci.yml", "matrix-gate") / 2


@pytest.mark.parametrize("failing", [0, 1, 7])
def test_the_budget_ends_the_reads_of_many_jobs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], failing: int,
) -> None:
    """200 dropped jobs whose reads are slow, or time out and then answer:
    no read starts past the budget, and the run is left alone."""
    gh = _Gh(_Clock(), {}, True, extra=200)
    gh.takes = rj.TIMEOUT
    base = "repos/aallan/vera/check-runs"
    for n in range(200):
        site = (("--paginate", f"{base}/{SECOND + n}/annotations", "--jq", ".[]"), False)
        gh.plan[site] = ("no answer in time", failing)
    assert _rerun(tmp_path, monkeypatch, gh) == 1
    assert not any("POST" in args for args, _posted in gh.calls)
    assert rj.BUDGET - rj.WAIT <= gh.clock.now <= rj.BUDGET + rj.TIMEOUT
    last, tried = capsys.readouterr().out.splitlines()[-1], gh.calls.count(gh.calls[-1])
    if tried <= failing:
        assert last.startswith(UNREAD) and last.endswith(f"timed out after {rj.TIMEOUT} seconds (read {tried} times)")
    else:
        assert re.fullmatch(re.escape(UNREAD + f"the reads have taken {rj.BUDGET} seconds, and `gh api ")
                            + ".+` is still to make", last), last
