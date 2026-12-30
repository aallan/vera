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

How the run is read, and what each failure of each call does, is
tests/test_run_jobs.py's (#2148).
"""

from __future__ import annotations

import importlib.util
import itertools
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from tests.test_matrix_gate import SlowGitHub, as_today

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
run_jobs = sys.modules.get("run_jobs")  # the reader the script imports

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


def _listed(key: str) -> list[Any]:
    """The fixture attempt's jobs, as the reader gives them."""
    jobs = FIXTURES[key]["jobs"]
    return list(run_jobs.parse_page(json.dumps({"total_count": len(jobs), "jobs": jobs})).jobs)


def _jobs(key: str) -> list[Any]:
    """The fixture attempt's jobs, each cancelled no-step job with its
    check run's annotations, as `main` reads them."""
    fixture = FIXTURES[key]
    notes = {int(job_id): tuple(item["message"] for item in items)
             for job_id, items in fixture["annotations"].items()}
    return mr.read_jobs(_listed(key), lambda job_id: notes[job_id])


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
        mr.read_jobs(_listed(key), lambda job_id: asked.append(job_id) or ())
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
        listing = re.fullmatch(re.escape(f"{base}/attempts/{run['run_attempt']}/jobs?per_page=")
                               + "([0-9]+)&page=([0-9]+)", args[0])
        if listing and args[1:] == ("--jq", "{total_count, jobs}"):
            size, page = int(listing[1]), int(listing[2])
            jobs = self.fixture["jobs"]
            return json.dumps({"total_count": len(jobs), "jobs": jobs[(page - 1) * size:page * size]}) + "\n"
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
    if clock is None:
        monkeypatch.setattr("time.sleep", lambda _seconds: None)
        return int(mr.main(api))
    return int(mr.main(api, clock.sleep, clock))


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


def test_repro_2148_a_listing_too_slow_at_100_a_page_is_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """A run whose listing GitHub ends at 100 jobs a page, every time."""
    github = SlowGitHub(FIXTURES[BASE]["jobs"], largest=60)
    monkeypatch.setattr("time.sleep", lambda _seconds: None)
    monkeypatch.setattr(subprocess, "run", github)
    assert _main(tmp_path, monkeypatch, mr.gh, FIXTURES[BASE]["run"]) == 0, capsys.readouterr().out
    assert github.posts == 1


@pytest.mark.parametrize("fault", ["short", "twice"])
def test_repro_2148_a_listing_that_hides_a_failed_job_is_read_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], fault: str,
) -> None:
    """A first answer that leaves the one failed job out, or gives another
    job in its place, would re-run a run that failed for a reason of its own."""
    failed = {**FIXTURES[BASE]["jobs"][0], "conclusion": "failure"}
    jobs = [failed, *FIXTURES[BASE]["jobs"][1:]]

    def tamper(rows: list[dict[str, Any]], page: int, time: int) -> list[dict[str, Any]]:
        if page != 1 or time > 1:
            return rows
        return rows[1:] if fault == "short" else [rows[1], *rows[1:]]

    github = SlowGitHub(jobs, largest=100, tamper=tamper)
    monkeypatch.setattr("time.sleep", lambda _seconds: None)
    monkeypatch.setattr(subprocess, "run", github)
    assert _main(tmp_path, monkeypatch, mr.gh, FIXTURES[BASE]["run"]) == 0
    assert github.posts == 0, capsys.readouterr().out


@pytest.mark.parametrize("times", [1, 99])
def test_a_listing_with_a_total_and_no_jobs_is_not_a_run_without_dropped_jobs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], times: int,
) -> None:
    """Every page is empty beside a total of all the jobs, once or every
    time: read again, or an error, and never "Left alone"."""
    jobs = FIXTURES[BASE]["jobs"]
    github = SlowGitHub(jobs, tamper=lambda rows, _page, time: [] if time <= times else rows)
    monkeypatch.setattr("time.sleep", lambda _seconds: None)
    monkeypatch.setattr(subprocess, "run", github)
    assert _main(tmp_path, monkeypatch, mr.gh, FIXTURES[BASE]["run"]) == (0 if times == 1 else 1)
    out = capsys.readouterr().out
    assert f"holds 0 jobs, and says it has {len(jobs)}" in out and "Left alone" not in out
    assert github.posts == (1 if times == 1 else 0)
