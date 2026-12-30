"""A failed full-matrix run on main that lost only cells GitHub never ran is re-run (scripts/matrix_rerun.py, #1958).

GitHub sometimes drops a job before any runner takes it: cancelled, no step
run, and the check-run annotation "The job was not acquired by Runner of
type hosted even after multiple attempts".  The nightly run of 7 December
2026 lost `test (macos-15, 3.12, part 1/1)` so on both its attempts, and the night of
8 December on its first; matrix-gate failed each time, with every test that
ran green.  `matrix-rerun.yml` runs `scripts/matrix_rerun.py` when a run of
CI or of Nightly matrix on main completes, and `decide` says whether the
run's failed jobs are re-run.

The three attempts' job listings, run records and annotations are kept as
fetched (tests/fixtures/matrix_rerun/attempts.json, the API's fields the
script reads), and each is re-run, as the repro.  The class instrument is a
matrix over the space the decision spans: one job's conclusion, whether it
ran steps, whether its check run carries the annotation (or another), the
job's role (the dropped cell itself, another cell of the full matrix,
matrix-gate, a watched cell, a job outside the matrix), and the attempt;
each cell's expected answer comes from a table written out here, not from
the function.  The run's own facts (workflow and event, branch, head
repository, conclusion, latest attempt, whether the matrix ran) are a
second matrix.  `main` is driven with a stand-in for `gh api`: the paths it
asks for, the one POST it makes, and what it prints when a job's name holds
a line break.

A read that fails for a reason that passes is made again (#2148).  Its
instrument crosses every call `main` makes, taken from its own runs, with
every kind of failure and every count of failures up to past the limit, and
holds the exit status, every line printed, the POSTs, the calls and the waits.
"""

from __future__ import annotations

import ast
import importlib.util
import itertools
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import yaml

from tests.test_matrix_gate import as_today

pytestmark = pytest.mark.matrix(decides=["scripts/matrix_rerun.py"])

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "matrix_rerun.py"
ATTEMPTS = ROOT / "tests" / "fixtures" / "matrix_rerun" / "attempts.json"


def _load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


mr = _load("matrix_rerun", SCRIPT)

def _recorded() -> dict[str, Any]:
    """The attempts as fetched, their cells named as ci.yml names them now."""
    attempts: dict[str, Any] = json.loads(ATTEMPTS.read_text(encoding="utf-8"))
    for attempt in attempts.values():
        for job in attempt["jobs"]:
            job["name"] = as_today(job["name"])
    return attempts


FIXTURES = _recorded()
DROPPED_CELL = "CI / test (macos-15, 3.12, part 1/1)"


def _run(record: dict[str, Any], **change: Any) -> Any:
    """The fixture's run record as the decision reads it, its latest attempt
    the one that completed."""
    run = mr.run_of({"workflow_run": record}, "aallan/vera", record["run_attempt"])
    return run._replace(**change)


def _jobs(key: str) -> list[Any]:
    """The fixture attempt's jobs, each cancelled no-step job with its
    check run's annotations, as `main` reads them."""
    fixture = FIXTURES[key]
    notes = {int(job_id): tuple(item["message"] for item in items)
             for job_id, items in fixture["annotations"].items()}
    return mr.read_jobs(fixture["jobs"], lambda job_id: notes[job_id])


# ---------------------------------------------------------------------------
# The three attempts of #1958, as fetched
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("key", sorted(FIXTURES))
def test_repro_each_dropped_attempt_is_re_run(key: str) -> None:
    """Each of the three attempts failed on one dropped cell and the gate
    alone; the first two attempts are below the last, so each is re-run."""
    record = FIXTURES[key]["run"]
    decision = mr.decide(_run(record), _jobs(key))
    assert decision.rerun, decision.why
    assert decision.dropped == (DROPPED_CELL,)


@pytest.mark.parametrize("key", sorted(FIXTURES))
def test_repro_the_same_attempt_at_the_last_attempt_is_left(key: str) -> None:
    record = FIXTURES[key]["run"]
    decision = mr.decide(_run(record, attempt=3, latest=3), _jobs(key))
    assert not decision.rerun
    assert "at most 2 times" in decision.why


def test_repro_the_fixtures_are_what_the_issue_reports() -> None:
    """The listings hold what #1958 names: Nightly matrix's scheduled run on
    main, failed, one cell cancelled with no step and the annotation, the
    gate failed, and every other job succeeded or was skipped."""
    assert sorted(FIXTURES) == ["47820449304/1", "47820449304/2", "48074674748/1"]
    for key, fixture in FIXTURES.items():
        run = fixture["run"]
        assert (run["name"], run["event"], run["head_branch"], run["conclusion"]) == (
            "Nightly matrix", "schedule", "main", "failure",
        )
        assert f"{run['id']}/{run['run_attempt']}" == key
        jobs = _jobs(key)
        unfine = sorted((job.name, job.conclusion) for job in jobs if job.conclusion not in ("success", "skipped"))
        assert unfine == [("CI / matrix-gate", "failure"), (DROPPED_CELL, "cancelled")], unfine
        (cell,) = [job for job in jobs if job.name == DROPPED_CELL]
        assert cell.steps == 0 and mr.DROPPED in cell.annotations


def test_only_a_possibly_dropped_job_s_annotations_are_fetched() -> None:
    """A cancelled job with no steps is the only one whose annotations are
    asked for: one call an attempt, not one a job."""
    for key in FIXTURES:
        asked: list[int] = []
        mr.read_jobs(FIXTURES[key]["jobs"], lambda job_id: asked.append(job_id) or ())
        assert len(asked) == 1


# ---------------------------------------------------------------------------
# The class instrument: one job's facts x its role x the attempt
# ---------------------------------------------------------------------------

BASE = "48074674748/1"

#: Every conclusion the API gives a completed job, and none (still running).
CONCLUSIONS = ("success", "skipped", "failure", "cancelled", "timed_out", "neutral", "action_required", "")
STEPS = (0, 7)
ANNOTATIONS = {
    "the annotation": (mr.DROPPED,),
    "another annotation": ("Process completed with exit code 1.",),
    "none": (),
}
#: The job the cell varies, by its name in the listing.  `dropped cell` is the
#: one dropped cell of the fixture, so its facts decide whether any job was
#: dropped; each other role varies a job beside it, which stays dropped.
ROLES = {
    "dropped cell": DROPPED_CELL,
    "another cell": "CI / test (ubuntu-24.04, 3.11, part 1/1)",
    "matrix-gate": "CI / matrix-gate",
    "watched cell": "CI / watch (macos-latest, 3.12, part 1/1)",
    "lint": "CI / lint",
}
ATTEMPT_NUMBERS = (1, 2, 3, 4)


def _expected(conclusion: str, steps: int, annotation: str, role: str, attempt: int) -> bool:
    """The answer, written out: a re-run when the attempt is below the third,
    the varied job is fine (succeeded or skipped), dropped (cancelled, no
    steps, the annotation) or the gate failing, and some job is dropped,
    which, besides the varied job, the fixture's cell is in every role but
    its own."""
    if attempt >= 3:
        return False
    fine = conclusion in ("success", "skipped")
    dropped = conclusion == "cancelled" and steps == 0 and annotation == "the annotation"
    gate_failing = role == "matrix-gate" and conclusion == "failure"
    if role == "dropped cell":
        return dropped
    return fine or dropped or gate_failing


CELLS = list(itertools.product(CONCLUSIONS, STEPS, ANNOTATIONS, ROLES, ATTEMPT_NUMBERS))


@pytest.mark.parametrize(("conclusion", "steps", "annotation", "role", "attempt"), CELLS)
def test_the_decision_over_one_job_s_facts_and_the_attempt(
    conclusion: str, steps: int, annotation: str, role: str, attempt: int,
) -> None:
    name = ROLES[role]
    jobs = [
        job._replace(conclusion=conclusion, steps=steps, annotations=ANNOTATIONS[annotation])
        if job.name == name else job
        for job in _jobs(BASE)
    ]
    assert sum(job.name == name for job in jobs) == 1
    decision = mr.decide(_run(FIXTURES[BASE]["run"], attempt=attempt, latest=attempt), jobs)
    assert decision.rerun is _expected(conclusion, steps, annotation, role, attempt), decision.why


def test_the_instrument_s_space_holds_both_answers_in_every_role() -> None:
    """No role's cells are all one answer, so none is vacuous."""
    for role in ROLES:
        answers = {_expected(c, s, a, role, n) for c, s, a, r, n in CELLS if r == role}
        assert answers == {True, False}, role


# ---------------------------------------------------------------------------
# The run's own facts
# ---------------------------------------------------------------------------

WORKFLOW_EVENTS = list(itertools.product(
    ("CI", "Nightly matrix", "Nightly stress"),
    ("push", "schedule", "pull_request", "workflow_dispatch", "workflow_run"),
))


@pytest.mark.parametrize(("workflow", "event"), WORKFLOW_EVENTS)
@pytest.mark.parametrize("branch", ["main", "release/v9"])
@pytest.mark.parametrize("own", [True, False])
@pytest.mark.parametrize("conclusion", ["failure", "success", "cancelled", ""])
def test_only_a_failed_nightly_or_push_run_on_main_qualifies(
    workflow: str, event: str, branch: str, own: bool, conclusion: str,
) -> None:
    run = _run(FIXTURES[BASE]["run"], workflow=workflow, event=event, branch=branch, own=own, conclusion=conclusion)
    expected = (
        (workflow, event) in {("Nightly matrix", "schedule"), ("CI", "push")}
        and branch == "main" and own and conclusion == "failure"
    )
    assert mr.decide(run, _jobs(BASE)).rerun is expected


@pytest.mark.parametrize(("attempt", "latest"), [(1, 2), (2, 3), (1, 3)])
def test_an_attempt_a_later_one_has_followed_is_left(attempt: int, latest: int) -> None:
    """Someone re-ran the run before this workflow came to it."""
    decision = mr.decide(_run(FIXTURES[BASE]["run"], attempt=attempt, latest=latest), _jobs(BASE))
    assert not decision.rerun
    assert f"at attempt {latest} now" in decision.why


def test_a_run_whose_full_matrix_did_not_run_is_left() -> None:
    """A push run that keeps the version skips the matrix; a job dropped
    there is no full-matrix run's."""
    dropped = {"conclusion": "cancelled", "steps": 0, "annotations": (mr.DROPPED,)}
    jobs = [
        job._replace(conclusion="skipped", steps=0) if mr.CELL.fullmatch(mr.bare(job.name))
        else job._replace(**dropped) if job.name == "CI / sbom"
        else job
        for job in _jobs(BASE)
    ]
    decision = mr.decide(_run(FIXTURES[BASE]["run"]), jobs)
    assert not decision.rerun
    assert "did not run" in decision.why


def test_a_push_run_lists_its_jobs_without_the_caller_s_name() -> None:
    """CI's own push run names its jobs bare (`matrix-gate`, `test (...)`)."""
    jobs = [job._replace(name=mr.bare(job.name)) for job in _jobs(BASE)]
    decision = mr.decide(_run(FIXTURES[BASE]["run"], workflow="CI", event="push"), jobs)
    assert decision.rerun, decision.why
    assert decision.dropped == ("test (macos-15, 3.12, part 1/1)",)


def test_a_part_that_ran_out_of_time_is_no_dropped_cell() -> None:
    """One part GitHub dropped is re-run; beside it, a part cancelled after
    its steps ran (GitHub stops a job at six hours) leaves the run alone."""
    part = "CI / test (windows-2025-vs2026, 3.11, part {}/4)"
    jobs = [job for job in _jobs(BASE) if job.name != DROPPED_CELL]
    green = [mr.Job(n, part.format(n), "success", 10) for n in (1, 2, 4)]
    dropped = mr.Job(3, part.format(3), "cancelled", 0, (mr.DROPPED,))
    decision = mr.decide(_run(FIXTURES[BASE]["run"]), [*jobs, *green, dropped])
    assert decision.rerun and decision.dropped == (part.format(3),), decision.why
    stopped = green[0]._replace(conclusion="cancelled")
    decision = mr.decide(_run(FIXTURES[BASE]["run"]), [*jobs, stopped, *green[1:], dropped])
    assert not decision.rerun and part.format(1) in decision.why, decision.why


def test_the_full_matrix_ran_where_only_a_part_of_it_is_listed() -> None:
    """The pattern reads a part's name: a listing whose one cell is a part is
    a run of the full matrix, and a pull request's shard is not."""
    dropped = mr.Job(1, "lint", "cancelled", 0, (mr.DROPPED,))
    run = _run(FIXTURES[BASE]["run"], workflow="CI", event="push")
    for name, ran in (("test (ubuntu-24.04, 3.12, part 2/4)", True), ("test (ubuntu-24.04, 3.12, shard 2/6)", False)):
        assert mr.decide(run, [dropped, mr.Job(2, name, "success", 10)]).rerun is ran, name


def test_the_cell_names_are_the_gate_s() -> None:
    """The script stands alone, as every script here does, so it repeats two
    of scripts/matrix_gate.py's patterns; they stay equal."""
    mg = _load("matrix_gate_for_rerun", ROOT / "scripts" / "matrix_gate.py")
    assert mr.CELL.pattern == mg.CELL.pattern
    assert mr.CELL.flags == mg.CELL.flags
    assert mr._CALLER.pattern == mg._CALLER.pattern


# ---------------------------------------------------------------------------
# main, with a stand-in for `gh api`
# ---------------------------------------------------------------------------


class _Api:
    """Answers `gh api` from a fixture attempt, and records each call."""

    def __init__(self, key: str, latest: int | None = None, fail_post: bool = False) -> None:
        self.fixture = FIXTURES[key]
        self.latest = self.fixture["run"]["run_attempt"] if latest is None else latest
        self.fail_post = fail_post
        self.calls: list[tuple[str, ...]] = []

    def __call__(self, *args: str) -> str:
        self.calls.append(args)
        run = self.fixture["run"]
        base = f"repos/aallan/vera/actions/runs/{run['id']}"
        if args == (base, "--jq", ".run_attempt"):
            return f"{self.latest}\n"
        if args == ("--paginate", f"{base}/attempts/{run['run_attempt']}/jobs?per_page=100", "--jq", ".jobs[]"):
            return "".join(json.dumps(job) + "\n" for job in self.fixture["jobs"])
        if args[:1] == ("--paginate",) and args[1].startswith("repos/aallan/vera/check-runs/"):
            job_id = args[1].split("/")[4]
            return "".join(json.dumps(item) + "\n" for item in self.fixture["annotations"].get(job_id, []))
        if args == ("--method", "POST", f"{base}/rerun-failed-jobs"):
            if self.fail_post:
                raise mr.ApiError("HTTP 403", 403)
            return ""
        raise AssertionError(f"an unexpected call: {args}")


def _main(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, api: Any, record: dict[str, Any], clock: Any = None,
) -> int:
    event = tmp_path / "event.json"
    event.write_text(json.dumps({"workflow_run": record}), encoding="utf-8")
    monkeypatch.setenv("GITHUB_EVENT_PATH", str(event))
    monkeypatch.setenv("GITHUB_REPOSITORY", "aallan/vera")
    return int(mr.main(api) if clock is None else mr.main(api, clock.sleep, clock))


def _posts(api: _Api) -> list[tuple[str, ...]]:
    return [call for call in api.calls if "POST" in call]


@pytest.mark.parametrize("key", sorted(FIXTURES))
def test_main_re_runs_the_failed_jobs_once(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, key: str) -> None:
    api = _Api(key)
    assert _main(tmp_path, monkeypatch, api, FIXTURES[key]["run"]) == 0
    run = FIXTURES[key]["run"]
    assert _posts(api) == [("--method", "POST", f"repos/aallan/vera/actions/runs/{run['id']}/rerun-failed-jobs")]


def test_main_leaves_the_last_attempt(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                      capsys: pytest.CaptureFixture[str]) -> None:
    record = {**FIXTURES[BASE]["run"], "run_attempt": 3}
    api = _Api(BASE, latest=3)
    api.fixture = {**api.fixture, "run": record}
    assert _main(tmp_path, monkeypatch, api, record) == 0
    assert _posts(api) == []
    assert capsys.readouterr().out.startswith("Left alone: ")


def test_main_leaves_a_run_someone_re_ran_first(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    api = _Api(BASE, latest=2)
    assert _main(tmp_path, monkeypatch, api, FIXTURES[BASE]["run"]) == 0
    assert _posts(api) == []


@pytest.mark.parametrize("record", [
    pytest.param({"id": "1; rm -rf /", "run_attempt": 1}, id="an id that is no number"),
    pytest.param({"id": 1, "run_attempt": "1/../../x"}, id="an attempt that is no number"),
    pytest.param({"id": True, "run_attempt": 1}, id="a boolean id"),
    pytest.param({"id": "1_0", "run_attempt": 1}, id="an id int() reads and Actions never writes"),
    pytest.param({"id": 1, "run_attempt": " 1"}, id="an attempt with a space"),
])
def test_main_refuses_an_id_or_attempt_that_is_no_number(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, record: dict[str, Any],
) -> None:
    """The id and attempt go into API paths, so each must be a number
    before any call is made."""
    api = _Api(BASE)
    assert _main(tmp_path, monkeypatch, api, record) == 1
    assert api.calls == []


def test_main_fails_where_the_re_run_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    api = _Api(BASE, fail_post=True)
    assert _main(tmp_path, monkeypatch, api, FIXTURES[BASE]["run"]) == 1


def test_a_line_break_in_a_name_starts_no_workflow_command(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """Text from the run is data: a job's name with a line break and a
    workflow command after it is printed on the line the script begins."""
    api = _Api(BASE)
    jobs = [dict(job) for job in api.fixture["jobs"]]
    for job in jobs:
        if job["name"] == "CI / lint":
            job["conclusion"] = "failure"
            job["name"] = "lint\n::add-mask::x\r\n::stop-commands::y"
    api.fixture = {**api.fixture, "jobs": jobs}
    assert _main(tmp_path, monkeypatch, api, FIXTURES[BASE]["run"]) == 0
    assert _posts(api) == []
    lines = capsys.readouterr().out.splitlines()
    assert len(lines) == 1 and lines[0].startswith("Left alone: "), lines


# ---------------------------------------------------------------------------
# A call GitHub fails (#2148)
# ---------------------------------------------------------------------------


class _Clock:
    """Time that only a wait or a call moves, so no test sleeps."""

    def __init__(self) -> None:
        self.now = 0.0
        self.waits: list[float] = []

    def __call__(self) -> float:
        return self.now

    def sleep(self, seconds: float) -> None:
        self.waits.append(seconds)
        self.now += seconds


def test_repro_2148_a_listing_that_answers_502_twice_is_read_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """29 December 2026: the listing answered 502, 502, and then the jobs."""
    answers = _Api(BASE)
    left = [2]

    def api(*args: str) -> str:
        if "/jobs?" in args[1] and left[0]:
            left[0] -= 1
            raise mr.ApiError(f"`gh api {' '.join(args)}` failed: gh: Server Error (HTTP 502)")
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
    "no answer in time": (subprocess.TimeoutExpired(["gh"], mr.TIMEOUT), True,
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
    """`subprocess.run` for `mr.gh`: the fixture with a second dropped cell,
    where the first *count* calls of a site in *plan* fail as its kind does.
    After a POST the run is at the next attempt when *took*."""

    def __init__(self, clock: _Clock, plan: dict[Site, tuple[str, int]], took: bool, extra: int = 1) -> None:
        self.api = _Api(BASE)
        (cell,) = [job for job in self.api.fixture["jobs"] if job["name"] == DROPPED_CELL]
        new = {SECOND + n: f"CI / test (windows-2025-vs2026, 3.13, part {n + 1}/{extra})" for n in range(extra)}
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
            pages = [first, rest] if rest else [first]
            return subprocess.CompletedProcess(command, 0, "\n".join(_head("200 OK") + page + "\n" for page in pages), "")
        failure = KINDS[kind][0]
        if isinstance(failure, Exception):
            self.clock.now += mr.TIMEOUT if isinstance(failure, subprocess.TimeoutExpired) else 0
            raise failure
        return subprocess.CompletedProcess(command, *failure)


def _drive(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, gh: _Gh) -> int:
    monkeypatch.setattr(subprocess, "run", gh)
    return _main(tmp_path, monkeypatch, mr.gh, FIXTURES[BASE]["run"], gh.clock)


def _sites(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> list[Site]:
    """Every call `main` makes, from a run where all answer and one whose
    POST loses its answer."""
    answered = _Gh(_Clock(), {}, True)
    _drive(tmp_path, monkeypatch, answered)
    (post,) = [site for site in answered.calls if "POST" in site[0]]
    lost = _Gh(_Clock(), {post: ("502", 1)}, True)
    _drive(tmp_path, monkeypatch, lost)
    return list(dict.fromkeys([*answered.calls, *lost.calls]))


UNREAD = "::error::the run cannot be read, so it is left alone: "
STARTED = "Re-running the failed jobs of attempt 1: "
REFUSED = "::error::the re-run was not started: "
TOOK = "The run is at attempt 2 now, though the request failed: "
UNMOVED = "::error::the run is still at attempt 1, and the request is not made twice: "
UNKNOWN = "::error::the re-run may not have started: "


def _reported(site: Site, kind: str) -> str:
    """The pattern of what a line says of the site's failure."""
    said = KINDS[kind][2]
    return re.escape(f"`gh api {' '.join(site[0])}` {said}") + (".+" if said == ANSWERED else "")


def _must(site: Site, post: Site, kind: str, count: int, took: bool) -> tuple[int, list[str], int, int, int]:
    """What `main` must do, written out: the exit status, the pattern of each
    line it prints, the POSTs, the calls of the site, and the waits."""
    process, passing, _said = KINDS[kind]
    why, after = _reported(site, kind), site[1]
    started = re.escape(STARTED) + ".+"
    if site == post:
        if count == 0 or (isinstance(process, tuple) and process[0] == 0):  # its body is not read
            return 0, [started], 1, 1, 0
        if not passing:
            return 1, [started, re.escape(REFUSED) + why], 1, 1, 0
        return int(not took), [started, re.escape(TOOK if took else UNMOVED) + why], 1, 1, 1
    calls = 1 if count and not passing else min(count + 1, mr.TRIES)
    retries = [
        re.escape(f"Read {n} of at most {mr.TRIES} failed, and is made again in {mr.WAIT} seconds: ") + why
        for n in range(1, calls)
    ]
    failed = count > 0 and not passing or count >= mr.TRIES
    end = why + (re.escape(f" (read {mr.TRIES} times)") if passing else "")
    if not after:
        if failed:
            return 1, [*retries, re.escape(UNREAD) + end], 0, calls, len(retries)
        return 0, [*retries, started], 1, calls, len(retries)
    lost = _reported(post, "502")
    if failed:
        last = re.escape(UNKNOWN) + lost + "; then " + end
    else:
        last = re.escape(TOOK if took else UNMOVED) + lost
    return int(failed or not took), [started, *retries, last], 1, calls, 1 + len(retries)


def test_every_call_over_every_failure_and_count(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """The class of #2148: every call `main` makes x every way it fails x
    how many times x, once the POST has gone, whether it took."""
    sites = _sites(tmp_path, monkeypatch)
    (post,) = [site for site in sites if "POST" in site[0]]
    # Each kind of call is there, so no part of the matrix is empty.
    assert any(site[1] for site in sites) and sum("check-runs" in site[0][1] for site in sites) == 2, sites
    wrong = []
    for site, kind, count in itertools.product(sites, KINDS, range(mr.TRIES + 2)):
        for took in (True, False) if site == post or site[1] else (True,):
            plan = {site: (kind, count)}
            if site[1]:
                plan[post] = ("502", 1)
            gh = _Gh(_Clock(), plan, took)
            capsys.readouterr()
            status = _drive(tmp_path, monkeypatch, gh)
            printed = capsys.readouterr().out.splitlines()
            must_status, lines, *must = _must(site, post, kind, count, took)
            did = [sum("POST" in args for args, _posted in gh.calls), gh.calls.count(site), len(gh.clock.waits)]
            same = len(printed) == len(lines) and all(map(re.fullmatch, lines, printed))
            if status != must_status or did != must or not same or set(gh.clock.waits) - {mr.WAIT}:
                wrong.append((site, kind, count, took, status, did, printed, must_status, must, lines))
    assert not wrong, f"{len(wrong)} cells, the first: {wrong[:2]}"


def test_a_call_goes_to_the_api_in_two_places() -> None:
    """The one read, in `Reads.read`, and the POST: a read made beside them
    would have no second try and no cell above.  The list is written out
    because a person must decide of a third place whether it may be tried
    again.  Every line is printed by `say`, which folds what GitHub said."""
    tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
    calls = [
        ast.unparse(node) for node in ast.walk(tree)
        if isinstance(node, ast.Call) and ast.unparse(node.func) in ("api", "self._api", "gh")
    ]
    assert sorted(calls) == ["api('--method', 'POST', f'{base}/rerun-failed-jobs')", "self._api(*args)"]
    prints = [node for node in ast.walk(tree) if isinstance(node, ast.Call) and ast.unparse(node.func) == "print"]
    assert len(prints) == 1 and ast.unparse(prints[0]).startswith("print(prefix + re.sub(")


def test_a_listing_with_an_unreadable_job_is_read_again(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """JSON that is not a job is not the JSON asked for."""
    monkeypatch.setitem(KINDS, "no name", ((0, _head("200 OK") + '{"id": 1}\n', ""), True, ""))
    listings = [site for site in _sites(tmp_path, monkeypatch) if "/jobs?" in site[0][1]]
    assert listings
    for listing in listings:
        gh = _Gh(_Clock(), {listing: ("no name", 1)}, True)
        assert _drive(tmp_path, monkeypatch, gh) == 0
        assert gh.calls.count(listing) == 2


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


def _job_limit() -> int:
    """The seconds the workflow's job may run; GitHub's own limit is 360
    minutes where the job sets none."""
    workflow = yaml.safe_load((ROOT / ".github" / "workflows" / "matrix-rerun.yml").read_text(encoding="utf-8"))
    (job,) = workflow["jobs"].values()
    return int(job.get("timeout-minutes", 360)) * 60


def test_the_worst_case_is_reached_and_not_passed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The slowest run there is: reads that answer as late as they may until
    the last one starts on the budget's last second, a POST that answers
    nothing, and a read after it that never answers."""
    assert mr.BUDGET % mr.TIMEOUT == 0
    sites = _sites(tmp_path, monkeypatch)
    # One more dropped job is one more read, so jobs bring the reads before
    # the POST to the number that fills the budget.
    others = sum("POST" not in site[0] and not site[1] for site in sites) - 1
    extra = mr.BUDGET // mr.TIMEOUT + 1 - others
    slow = "no answer in time"
    gh = _Gh(_Clock(), {site: (slow, 99) for site in sites if "POST" in site[0] or site[1]}, False, extra=extra)
    gh.takes = mr.TIMEOUT
    assert _drive(tmp_path, monkeypatch, gh) == 1
    # The figure is written out here and in the docstring because a person
    # must look at a change that makes the script take longer.
    assert gh.clock.now == mr.WORST_CASE == 3160
    assert f"{mr.WORST_CASE:,}\nseconds" in mr.__doc__
    assert mr.WORST_CASE < _job_limit() / 2


@pytest.mark.parametrize("failing", [0, 1, 7])
def test_the_budget_ends_the_reads_of_many_jobs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], failing: int,
) -> None:
    """200 dropped jobs whose reads are slow, or time out and then answer:
    no read starts past the budget, and the run is left alone."""
    gh = _Gh(_Clock(), {}, True, extra=200)
    gh.takes = mr.TIMEOUT
    base = "repos/aallan/vera/check-runs"
    for n in range(200):
        site = (("--paginate", f"{base}/{SECOND + n}/annotations", "--jq", ".[]"), False)
        gh.plan[site] = ("no answer in time", failing)
    assert _drive(tmp_path, monkeypatch, gh) == 1
    assert not any("POST" in args for args, _posted in gh.calls)
    assert mr.BUDGET - mr.WAIT <= gh.clock.now <= mr.BUDGET + mr.TIMEOUT
    last, tried = capsys.readouterr().out.splitlines()[-1], gh.calls.count(gh.calls[-1])
    if tried <= failing:
        assert last.startswith(UNREAD) and last.endswith(f"timed out after {mr.TIMEOUT} seconds (read {tried} times)")
    else:
        assert re.fullmatch(re.escape(UNREAD + f"the reads have taken {mr.BUDGET} seconds, and `gh api ")
                            + ".+` is still to make", last), last
