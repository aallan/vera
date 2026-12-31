"""A release runs the full test matrix once, on its pull request.

CI's push run on a release merge does not run the matrix again when the
release pull request's own run tested the same files.  One function says
whether there is such a run, `prove` in scripts/matrix_gate.py: the plan job
asks it to decide whether the matrix runs, and matrix-gate asks it again
before it passes.  On v0.2.12 the pull request's run sampled each
class-instrument matrix and the push run ran every cell, so the two were not
the same tests; the pull request's cells now run every cell.

The class instrument holds `prove` to every combination of what it reads, and
exactly one family of them proves.  The wiring table is derived from ci.yml's
own `if:` expressions and the gate's code: for each event, which jobs run,
what pytest is given and what the gate demands.  No test here asks GitHub
anything: `GitHub` below stands in for it.
"""

from __future__ import annotations

import importlib.util
import itertools
import json
import os
import re
import shlex
import subprocess
import sys
from collections.abc import Callable, Iterator
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any

import pytest
import yaml

from tests.test_gate_placement import EVENTS, PROVED_EVENT, _matrix_cells, evaluate, render

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "matrix_gate.py"
CI = ROOT / ".github" / "workflows" / "ci.yml"


def _load() -> Any:
    spec = importlib.util.spec_from_file_location("matrix_gate_once", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


mg = _load()
WORKFLOW: dict[str, Any] = yaml.safe_load(CI.read_text(encoding="utf-8"))
JOBS: dict[str, Any] = WORKFLOW["jobs"]
FULL = ("test", "test-macos")
REPO = "aallan/vera"

# v0.2.12: the merge 59be5c2b of the release pull request's head 99a78fb1 into
# main at 4abdd1d0, and the pull request's run.
MERGE = "59be5c2becf3a7db24016fdf24a2689cb9b6569d"
HEAD = "99a78fb1ed27ed12214e62252a2b6531e29c5557"
MAIN = "4abdd1d08cc954b3d42fc29677547b708270f810"
TREE = "0a7a81536c4e445cb4b377a49193a7c23bb74558"
RUN = 52440572249
OTHER = "d" * 40

#: The push run's id and when it started, and when the cells finished.
PUSH_RUN = "52488201741"
STARTED = "2026-12-29T09:09:30Z"
FINISHED = "2026-12-29T07:19:54Z"

#: When the pull request's run was created, when its latest attempt started,
#: and when the merge was committed.
CREATED = "2026-12-29T03:23:39Z"
RERUN = "2026-12-29T08:10:05Z"
MERGED = "2026-12-29T09:09:27Z"

NAMES = [render(str(JOBS[job_id]["name"]), cell) for job_id in FULL for cell in _matrix_cells(JOBS[job_id])]


def _job(name: str, conclusion: str = "success", steps: int = 9, completed: str | None = FINISHED) -> dict[str, Any]:
    return {"name": name, "status": "completed", "conclusion": conclusion, "steps": [{}] * steps,
            "completed_at": completed}


def _listing(**changed: dict[str, Any] | None) -> list[dict[str, Any]]:
    """A release pull request's jobs, every cell green, bar the ones
    replaced, or taken out by None."""
    jobs = {name: _job(name) for name in ["plan", "lint", *NAMES, "matrix-gate"]}
    assert set(changed) <= set(jobs), changed
    return [job for job in {**jobs, **changed}.values() if job is not None]


CELL = "test (macos-26, 3.13, part 4/4)"
ADVISORY = "test (ubuntu-24.04-arm, 3.12, part 1/4)"
GREEN = _listing()
RED = _listing(**{CELL: _job(CELL, "failure")})

#: What a run's attempts list, by the attempt, and whether they prove: the
#: run is at its second attempt.
LISTINGS: dict[str, tuple[dict[int, list[dict[str, Any]]], bool]] = {
    "every cell passed": ({2: GREEN}, True),
    "passed only in the later attempt": ({1: RED, 2: GREEN}, True),
    "passed only in the earlier attempt": ({1: GREEN, 2: RED}, False),
    "the advisory cell failed": ({2: _listing(**{ADVISORY: _job(ADVISORY, "failure")})}, True),
    "one failed": ({2: RED}, False),
    "one cancelled": ({2: _listing(**{CELL: _job(CELL, "cancelled")})}, False),
    "one skipped": ({2: _listing(**{CELL: _job(CELL, "skipped")})}, False),
    "one never started": ({2: _listing(**{CELL: _job(CELL, "cancelled", 0)})}, False),
    "one missing": ({2: _listing(**{CELL: None})}, False),
    "a whole image missing": ({2: [job for job in GREEN if "macos-26, 3.13" not in job["name"]]}, False),
    "one extra": ({2: [*GREEN, _job("test (macos-27, 3.13, part 1/1)")]}, False),
    "no cell at all": ({2: [job for job in GREEN if job["name"] not in NAMES]}, False),
}


class GitHub:
    """`gh api` as `prove` calls it, over one run, and any `first` that a
    listing gives before it.  It applies none of the filters a request names,
    so a check that leans on one is seen, and it gives a time only where the
    request's own `--jq` asks for it, from the field that names."""

    def __init__(
        self, *, parents: tuple[str, ...] = (MAIN, HEAD), run: dict[str, Any] | None = None,
        fork_point: str = MAIN, listing: str | list[dict[str, Any]] = "every cell passed", before: int = 0,
        pulls: list[dict[str, Any]] | None = None, started: str | None = STARTED, first: tuple[GitHub, ...] = (),
        merged: str | None = MERGED,
        fail: Callable[[int], Exception | None] = lambda _call: None,
    ) -> None:
        self.parents, self.fork_point, self.fail = parents, fork_point, fail
        self.attempts = LISTINGS[listing][0] if isinstance(listing, str) else {2: listing}
        self.started, self.first, self.merged = started, first, merged
        self.run = {"id": RUN, "run_attempt": 2, "path": ".github/workflows/ci.yml", "event": "pull_request",
                    "conclusion": "success", "repository": REPO, "head": HEAD, "tree": TREE,
                    "created_at": CREATED, "run_started_at": RERUN, **(run or {})}
        self.pulls = [{"head": self.run["head"], "base": "main"}] if pulls is None else pulls
        #: Newer runs of other pull requests, which a listing gives first.
        self.newer = [{**self.run, "id": n + 1, "head": OTHER, "tree": OTHER} for n in range(before)]
        self.asked: list[str] = []

    def __call__(self, *args: str) -> str:
        path = args[0]
        self.asked.append(path)
        if error := self.fail(len(self.asked)):
            raise error
        prefix = f"repos/{REPO}/"
        assert path.startswith(prefix), path
        path = path[len(prefix):]
        if path == f"git/commits/{MERGE}":
            commit = {"committer.date": self.merged, "author.date": _at(1000)}
            return json.dumps({"tree": TREE, "parents": list(self.parents), **_time_asked("committed", args, commit)})
        if path.startswith("actions/workflows/ci.yml/runs?"):
            page = int(path.rsplit("&page=", 1)[1])
            runs = [*self.newer, *(one.run for one in self.first), self.run]
            return json.dumps([
                {**{key: value for key, value in run.items() if key not in ("created_at", "run_started_at")},
                 **_time_asked("created", args, run)}
                for run in runs[(page - 1) * mg.PAGE:page * mg.PAGE]
            ])
        if path == f"actions/runs/{PUSH_RUN}/attempts/1":
            return f"{self.started}\n"
        for one in (*self.first, self):
            if path == f"compare/{MAIN}...{one.run['head']}?per_page=1":
                return one.fork_point + "\n"
            if path == f"commits/{one.run['head']}/pulls?per_page={mg.PAGE}":
                return json.dumps(one.pulls)
            jobs = rf"actions/runs/{one.run['id']}/attempts/(\d+)/jobs\?per_page={mg.PAGE}&page=(\d+)"
            if found := re.fullmatch(jobs, path):
                return _page(one.attempts[int(found[1])], int(found[2]))
        raise AssertionError(path)

    def prove(self) -> Any:
        return mg.prove(REPO, MERGE, PUSH_RUN, "1", _reads(self))


def _time_asked(key: str, args: tuple[str, ...], fields: dict[str, Any]) -> dict[str, Any]:
    """The time a request's `--jq` puts under `key`, from the field it names:
    nothing where it asks for none, or GitHub gives no such field."""
    asked = re.search(rf"\b{key}: \.([a-z_.]+)", args[-1])
    return {key: fields[asked[1]]} if asked and asked[1] in fields else {}


def _page(jobs: list[dict[str, Any]], page: int) -> str:
    listed = [{"id": n, **job} for n, job in enumerate(jobs, 1)]
    return json.dumps({"total_count": len(jobs), "jobs": listed[(page - 1) * mg.PAGE:page * mg.PAGE]})


def _reads(api: Callable[..., str]) -> Any:
    """The script's reader over a stand-in, its waits taking no time."""
    now = [0.0]

    def sleep(seconds: float) -> None:
        now[0] += seconds

    return mg.Reads(api, sleep, lambda: now[0])


def _gh(github: GitHub) -> Callable[..., subprocess.CompletedProcess[str]]:
    """`subprocess.run` for the script's own `gh` calls."""

    def run(command: list[str], **_: Any) -> subprocess.CompletedProcess[str]:
        assert command[:3] == ["gh", "api", "--include"], command
        return subprocess.CompletedProcess(command, 0, "HTTP/2.0 200 OK\n\n" + github(*command[3:]), "")

    return run


def _environment(monkeypatch: pytest.MonkeyPatch, tmp_path: Path, **changed: str) -> Path:
    """The step's environment on the push run of 59be5c2b, its matrix told to
    stand down."""
    output = tmp_path / "github_output"
    output.write_text("", encoding="utf-8")
    for name, value in {
        "PLAN_RESULT": "success", "RELEASE": "true", "TEST_RESULT": "skipped", "MACOS_RESULT": "skipped",
        "MATRIX_CELLS": "+", "PROVED": str(RUN), "GITHUB_SHA": MERGE, "GITHUB_REPOSITORY": REPO,
        "GITHUB_RUN_ID": PUSH_RUN, "GITHUB_RUN_ATTEMPT": "1", "GITHUB_OUTPUT": str(output), **changed,
    }.items():
        monkeypatch.setenv(name, value)
    return output


def _pytest_args(job_id: str, context: dict[str, object]) -> list[str]:
    """What the job's cells give pytest on this event."""
    (step,) = [step for step in JOBS[job_id]["steps"] if str(step.get("run", "")).startswith("pytest")]
    return shlex.split(render(str(step["run"]), {**context, "matrix.shard": 1, "matrix.shards": 4}, step["env"]))


# ---------------------------------------------------------------------------
# The reproductions, red before the change
# ---------------------------------------------------------------------------


def test_repro_the_gate_passes_v0_2_12_s_merge_on_its_pull_request_s_run(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path,
) -> None:
    _environment(monkeypatch, tmp_path)
    monkeypatch.setattr(subprocess, "run", _gh(GitHub()))
    status, out = mg.main(), capsys.readouterr().out
    assert status == 0, out
    assert f"run {RUN}, attempt 2" in out


@pytest.mark.parametrize("job_id", FULL)
def test_repro_a_release_pull_request_s_cells_run_every_cell(job_id: str) -> None:
    """The pull request's run stands for the release's, so it is no sample."""
    assert "--matrix=full" in _pytest_args(job_id, EVENTS["pull request that raises the version"])


def test_repro_the_predicate_names_v0_2_12_s_run() -> None:
    found = GitHub().prove()
    assert found.run == RUN, found.why
    assert HEAD in found.why and TREE in found.why and MERGE in found.why
    assert "48 cells" in found.why, found.why


def test_repro_a_run_created_after_the_merge_does_not_prove_it() -> None:
    """A later pull request from the same head: its run has the commit's tree,
    its head and every cell green, and its cells tested a merge into a `main`
    that already held the commit and what came after it."""
    found = GitHub(run={"created_at": "2026-12-29T11:30:00Z"}).prove()
    assert found.run is None, found.why
    assert (
        f"run {RUN} was created at 2026-12-29 11:30:00 UTC, not before {MERGE} was committed"
        " at 2026-12-29 09:09:27 UTC, so it may have tested a later main"
    ) in found.why


# ---------------------------------------------------------------------------
# The class instrument: every input of the predicate, every value
# ---------------------------------------------------------------------------

EVENT = ("pull_request", "push", "schedule", "workflow_dispatch", "workflow_call", "pull_request_target", None)
CONCLUSION = ("success", "failure", "cancelled", "skipped", "timed_out", "neutral", "action_required",
              "stale", "startup_failure", None)
REPOSITORY = (REPO, "someone/vera", None)
PATHS = (".github/workflows/ci.yml", ".github/workflows/nightly-matrix.yml", None)
TREES = (TREE, OTHER, None)
FORK_POINT = (MAIN, OTHER)
KINDS = {"merge commit": (MAIN, HEAD), "squash": (MAIN,)}


def test_exactly_one_family_of_runs_proves() -> None:
    """A run proves the commit when it is a successful `pull_request` run of
    ci.yml from this repository, on the commit's tree, whose head holds the
    commit's first parent, and whose latest attempt lists every cell passed,
    the advisory ones apart: for a merge commit and for a squash."""
    seen = proved = 0
    for event, conclusion, repository, path, tree, fork_point, listing, kind in itertools.product(
        EVENT, CONCLUSION, REPOSITORY, PATHS, TREES, FORK_POINT, LISTINGS, KINDS,
    ):
        case = (event, conclusion, repository, path, tree, fork_point)
        found = GitHub(
            parents=KINDS[kind], fork_point=fork_point, listing=listing,
            run={"event": event, "conclusion": conclusion, "repository": repository, "path": path, "tree": tree},
        ).prove()
        proves = LISTINGS[listing][1] and case == (
            "pull_request", "success", REPO, ".github/workflows/ci.yml", TREE, MAIN,
        )
        assert found.run == (RUN if proves else None), (case, listing, kind, found.why)
        assert found.why.strip()
        seen, proved = seen + 1, proved + proves
    assert (seen, proved) == (90_720, 3 * 2)


@pytest.mark.parametrize("kind", KINDS)
def test_a_failed_read_at_any_call_proves_nothing(kind: str) -> None:
    """Whichever call fails, for a reason that stays or for one that passes
    and never does."""
    whole = GitHub(parents=KINDS[kind])
    assert whole.prove().run == RUN
    calls = len(whole.asked)
    # The commit, the push run, the runs, the merge base, the pull requests, the jobs.
    assert calls == 5 + 3, whole.asked
    for call, status in itertools.product(range(1, calls + 1), (403, 404, 422, 502, None)):

        def fail(n: int, at: int = call, code: int | None = status) -> Exception | None:
            return mg.ApiError("refused", code) if n >= at else None  # type: ignore[no-any-return]

        found = GitHub(parents=KINDS[kind], fail=fail).prove()
        assert found.run is None and "is not known" in found.why, (call, status, found.why)


@pytest.mark.parametrize("answer", ["", "null", "{}", "[1]", "[{}]", '{"tree": null, "parents": []}', "\x00"])
@pytest.mark.parametrize("call", range(1, 9))
def test_an_answer_it_cannot_read_proves_nothing(call: int, answer: str) -> None:
    github = GitHub()

    def api(*args: str) -> str:
        body = github(*args)
        return answer if len(github.asked) >= call else body

    found = mg.prove(REPO, MERGE, PUSH_RUN, "1", _reads(api))
    assert found.run is None and "is not known" in found.why, found.why


def _at(hours: float) -> str:
    """The time this many hours before the push run started."""
    start = datetime.strptime(STARTED, "%Y-%m-%dT%H:%M:%SZ")
    return (start - timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")


MINUTE = 1 / 60

#: When the oldest blocking cell finished, and whether the run still proves.
AGES: dict[str, tuple[str | None, bool]] = {
    "an hour before": (_at(1), True), "a minute short of 24 hours": (_at(24 - MINUTE), True),
    "24 hours": (_at(24), True), "a minute past 24 hours": (_at(24 + MINUTE), False),
    "a year": (_at(24 * 365), False), "after the push began": (_at(-1), True),
    "no time": (None, False), "an unreadable time": ("yesterday", False), "no zone": ("2026-12-29T07:19:54", False),
}

#: The pull requests GitHub lists at the run's head, and whether they put its
#: base at `main`.  A pull request with another head only holds the commit.
PULLS: dict[str, tuple[list[dict[str, Any]], bool]] = {
    "into main": ([{"head": HEAD, "base": "main"}], True),
    "into main, inside another": ([{"head": HEAD, "base": "main"}, {"head": OTHER, "base": "next"}], True),
    "into another branch": ([{"head": HEAD, "base": "next"}], False),
    "two, one into another branch": ([{"head": HEAD, "base": "main"}, {"head": HEAD, "base": "next"}], False),
    "another head's": ([{"head": OTHER, "base": "main"}], False),
    "none": ([], False),
    "no base": ([{"head": HEAD, "base": None}], False),
    "no head": ([{"head": None, "base": "main"}], False),
}


def test_a_proof_is_a_day_old_at_most_and_its_pull_request_goes_into_main() -> None:
    """One old cell is enough to refuse the run: a re-run attempt lists a cell
    that passed earlier with its first time.  The advisory cell's age is not
    read, as its result is not."""
    assert mg.PROOF_HOURS == 24
    seen = proved = 0
    for (age, fresh), (pulls, into_main), parents, name in itertools.product(
        AGES.values(), PULLS.values(), KINDS.values(), (CELL, NAMES[0], ADVISORY),
    ):
        listing = _listing(**{name: _job(name, completed=age)})
        found = GitHub(parents=parents, pulls=pulls, listing=listing).prove()
        proves = into_main and (fresh or name == ADVISORY)
        assert found.run == (RUN if proves else None), (age, pulls, name, found.why)
        seen, proved = seen + 1, proved + proves
    assert (seen, proved) == (9 * 8 * 2 * 3, (4 + 4 + 9) * 2 * 2)


@pytest.mark.parametrize("started", [None, "", "yesterday", _at(-24)])
def test_a_push_run_with_no_time_or_a_later_one_is_not_excused(started: str | None) -> None:
    """The run's own start is read, so a re-run a day later is not excused."""
    assert GitHub(started=started).prove().run is None


@pytest.mark.parametrize(("run", "attempt"), [("", "1"), (PUSH_RUN, ""), ("x", "1"), (PUSH_RUN, "0")])
def test_a_push_run_it_cannot_name_is_not_excused(run: str, attempt: str) -> None:
    assert mg.prove(REPO, MERGE, run, attempt, _reads(GitHub())).run is None


#: When a run was created, and whether it was before the merge at MERGED:
#: None where the time cannot be read, so the answer is not known.
CREATIONS: dict[str, tuple[Any, bool | None]] = {
    "hours before": (CREATED, True), "a second before": ("2026-12-29T09:09:26Z", True),
    "the same second": (MERGED, False), "a second after": ("2026-12-29T09:09:28Z", False),
    "a day after": ("2026-12-30T09:09:27Z", False), "null": (None, None), "empty": ("", None),
    "a word": ("yesterday", None), "no zone": ("2026-12-29T03:23:39", None), "a number": (1, None),
}


@pytest.mark.parametrize("kind", KINDS)
@pytest.mark.parametrize("creation", CREATIONS)
def test_a_run_proves_only_a_commit_made_after_it(creation: str, kind: str) -> None:
    created, before = CREATIONS[creation]
    found = GitHub(parents=KINDS[kind], run={"created_at": created}).prove()
    assert found.run == (RUN if before else None), found.why
    assert ("is not known" in found.why) is (before is None), found.why
    assert ("so it may have tested a later main" in found.why) is (before is False), found.why


@pytest.mark.parametrize("kind", KINDS)
def test_a_listing_with_no_creation_time_proves_nothing(kind: str) -> None:
    github = GitHub(parents=KINDS[kind])
    del github.run["created_at"]
    found = github.prove()
    assert found.run is None and "is not known" in found.why, found.why


@pytest.mark.parametrize("merged", [None, "", "yesterday", "2026-12-29T09:09:27"])
def test_a_commit_with_no_committer_date_is_not_proved(merged: str | None) -> None:
    found = GitHub(merged=merged).prove()
    assert found.run is None and "is not known" in found.why, found.why


def test_a_re_run_after_the_merge_keeps_the_run_s_creation() -> None:
    """A re-run attempt checks out the commit the first attempt did, so the
    run's creation is read and not its latest attempt's start."""
    found = GitHub(run={"run_started_at": "2026-12-29T09:30:00Z"}).prove()
    assert found.run == RUN, found.why


#: Runs on the commit's own tree that prove nothing, each for one reason.
TURNED_DOWN: dict[str, Callable[[], GitHub]] = {
    "its head lacks the base": lambda: GitHub(run={"id": 1, "head": "1" * 40}, fork_point=OTHER),
    "a cell failed": lambda: GitHub(run={"id": 2, "head": "2" * 40}, listing="one failed"),
    "it goes into another branch": lambda: GitHub(
        run={"id": 3, "head": "3" * 40}, pulls=[{"head": "3" * 40, "base": "next"}]),
    "it is too old": lambda: GitHub(
        run={"id": 4, "head": "4" * 40}, listing=_listing(**{CELL: _job(CELL, completed=_at(25))})),
    "it was created after the merge": lambda: GitHub(
        run={"id": 5, "head": "5" * 40, "created_at": "2026-12-29T09:09:28Z"}),
}


@pytest.mark.parametrize("pair", list(itertools.permutations(TURNED_DOWN, 2)), ids=" then ".join)
def test_a_run_that_proves_nothing_does_not_end_the_search(pair: tuple[str, str]) -> None:
    """Three candidates for a squash, of which the last alone proves."""
    first = tuple(TURNED_DOWN[why]() for why in pair)
    found = GitHub(parents=(MAIN,), first=first).prove()
    assert found.run == RUN, found.why
    alone = GitHub(parents=(MAIN,), first=first, listing="one failed").prove()
    assert alone.run is None
    assert all(f"run {n}" in alone.why for n in (first[0].run["id"], first[1].run["id"], RUN)), alone.why


def test_a_read_that_fails_once_is_made_again() -> None:
    found = GitHub(fail=lambda n: mg.ApiError("busy", 502) if n == 2 else None).prove()
    assert found.run == RUN, found.why


@pytest.mark.parametrize("parents", [(), (MAIN, HEAD, OTHER)])
def test_a_commit_no_pull_request_merge_makes_is_not_proved(parents: tuple[str, ...]) -> None:
    assert GitHub(parents=parents).prove().run is None


def test_a_merge_commit_is_proved_by_its_second_parent_s_run_alone() -> None:
    """Another head with the same tree does not stand in for a merge's."""
    assert GitHub(run={"head": OTHER}).prove().run is None
    assert GitHub(parents=(MAIN,), run={"head": OTHER}).prove().run == RUN


@pytest.mark.parametrize(("before", "proves"), [(0, True), (19, True), (20, True), (99, True), (100, False)])
def test_a_squash_s_run_is_looked_for_among_the_last_hundred(before: int, proves: bool) -> None:
    github = GitHub(parents=(MAIN,), before=before)
    assert (github.prove().run == RUN) is proves
    listed = [path for path in github.asked if "/runs?" in path]
    assert len(listed) == min(before // mg.PAGE + 1, mg.RUN_PAGES)
    assert all("head_sha" not in path for path in listed)


def test_a_merge_commit_asks_for_its_head_s_runs() -> None:
    github = GitHub()
    github.prove()
    (listed,) = [path for path in github.asked if "/runs?" in path]
    assert f"head_sha={HEAD}" in listed and "event=pull_request" in listed and "status=success" in listed


@pytest.mark.parametrize("sha", ["", "main", MERGE[:8], f"{MERGE}\n", f"../{MERGE}"])
def test_a_commit_it_cannot_name_is_not_asked_for(sha: str) -> None:
    def api(*args: str) -> str:
        raise AssertionError(args)

    assert mg.prove(REPO, sha, PUSH_RUN, "1", mg.Reads(api)).run is None


# ---------------------------------------------------------------------------
# The plan's question and the gate's
# ---------------------------------------------------------------------------


def test_the_plan_s_question_names_the_run(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    output = _environment(monkeypatch, tmp_path)
    monkeypatch.setattr(subprocess, "run", _gh(GitHub()))
    assert mg.find_proof() == 0
    assert output.read_text(encoding="utf-8") == f"proved={RUN}\n"


@pytest.mark.parametrize("broken", ["no proof", "gh is absent"])
def test_the_plan_s_question_leaves_the_matrix_to_run(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, broken: str,
) -> None:
    output = _environment(monkeypatch, tmp_path)

    def absent(*_: Any, **__: Any) -> None:
        raise FileNotFoundError("gh")

    monkeypatch.setattr(subprocess, "run", absent if broken == "gh is absent" else _gh(GitHub(fork_point=OTHER)))
    assert mg.find_proof() == 0
    assert output.read_text(encoding="utf-8") == ""


def test_the_command_line_asks_the_plan_s_question(tmp_path: Path) -> None:
    """`--find-proof`, as the plan job runs it, with a commit it cannot read,
    so it asks GitHub nothing: it writes nothing and succeeds."""
    output = tmp_path / "github_output"
    output.write_text("", encoding="utf-8")
    done = subprocess.run(
        [sys.executable, str(SCRIPT), "--find-proof"], capture_output=True, text=True, encoding="utf-8",
        check=False, timeout=60,
        env={**os.environ, "GITHUB_SHA": "", "GITHUB_REPOSITORY": REPO, "GITHUB_OUTPUT": str(output)},
    )
    assert done.returncode == 0, done.stderr
    assert "The full test matrix runs: " in done.stdout
    assert output.read_text(encoding="utf-8") == ""


def test_the_gate_does_not_take_the_plan_s_answer(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path,
) -> None:
    """The plan named a run, and the gate finds that it proves nothing: it
    fails, and hands matrix-issue no cell, since none of its own ran."""
    output = _environment(monkeypatch, tmp_path)
    monkeypatch.setattr(subprocess, "run", _gh(GitHub(listing="one failed")))
    assert mg.main() == 1
    out = capsys.readouterr().out
    assert out.splitlines()[-1].startswith("::error::") and CELL in out, out
    assert output.read_text(encoding="utf-8") == ""


def test_the_gate_fails_where_the_plan_named_no_run(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """No cells and no answer from the plan: the matrix was skipped for some
    other reason, and the gate fails without asking GitHub."""
    _environment(monkeypatch, tmp_path, PROVED="")
    github = GitHub()
    monkeypatch.setattr(subprocess, "run", _gh(github))
    assert mg.main() == 1
    assert github.asked == []


@pytest.mark.parametrize(
    ("changed", "why"),
    [({"PLAN_RESULT": "failure"}, "plan"), ({"RELEASE": ""}, "no release answer"),
     ({"TEST_RESULT": "cancelled"}, "cancelled"), ({"MACOS_RESULT": "success"}, "success beside skipped")],
)
def test_a_proof_stands_in_for_a_stood_down_matrix_alone(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path,
    changed: dict[str, str], why: str,
) -> None:
    _environment(monkeypatch, tmp_path, **changed)
    github = GitHub()
    monkeypatch.setattr(subprocess, "run", _gh(github))
    assert mg.main(lambda _run, _attempt: []) == 1
    assert github.asked == []
    assert why in capsys.readouterr().out


# ---------------------------------------------------------------------------
# The wiring table, derived from ci.yml and the gate
# ---------------------------------------------------------------------------


def _demands(context: dict[str, object], ran: bool) -> str:
    """What the gate demands of a run in which the matrix's jobs ran, or
    stood down: read from its own verdicts, on the values ci.yml's
    matrix-gate hands it."""
    (step,) = [step for step in JOBS["matrix-gate"]["steps"] if step.get("id") == "gate"]
    env = {name: render(str(step["env"][name]), context) for name in ("RELEASE", "PROVED")}
    answers = set()
    for cells, proof in itertools.product((True, False), repeat=2):
        listed = GREEN if cells else RED
        jobs = mg.job_listing(_reads(lambda *args, of=listed: _page(of, int(args[0].rsplit("=", 1)[1]))), "a run")
        found = mg.Proof(RUN if proof else None, "as asked")
        if mg.gate(
            "success", env["RELEASE"], "success" if ran else "skipped", "28+24" if ran else "+",
            lambda jobs=jobs: jobs, (lambda found=found: found) if env["PROVED"] else None,
        ).passed:
            answers.add((cells, proof))
    return {
        frozenset(itertools.product((True, False), repeat=2)): "nothing",
        frozenset({(True, True), (True, False)}): "its own cells",
        frozenset({(True, True), (False, True)}): "a proving run",
        frozenset(): "fails",
    }[frozenset(answers)]


def _row(context: dict[str, object]) -> tuple[tuple[str, ...], str]:
    ran = tuple(job for job in (*FULL, "watch") if evaluate(str(JOBS[job]["if"]), context))
    assert ("test" in ran) == ("test-macos" in ran)
    for job in ran:
        assert "--matrix=full" in _pytest_args(job, context), job
    return ran, _demands(context, "test" in ran)


NIGHT = (*FULL, "watch")

#: What runs, and what the gate demands, by the event, the plan's `release`
#: (empty where its step does not run), whether it named a run, and whether
#: the run is the nightly's.
TABLE = {
    ("pull_request", "false", False, False): ((), "nothing"),
    ("pull_request", "true", False, False): (FULL, "its own cells"),
    ("push", "false", False, False): ((), "nothing"),
    ("push", "true", False, False): (FULL, "its own cells"),
    ("push", "true", True, False): ((), "a proving run"),
    ("schedule", "", False, True): (NIGHT, "its own cells"),
    ("workflow_dispatch", "", False, True): (NIGHT, "its own cells"),
}


def _context(event: str, release: str, proved: bool, nightly: bool) -> dict[str, object]:
    return {
        "github.event_name": event, "inputs.nightly": True if nightly else "",
        "needs.plan.outputs.release": release, "needs.plan.outputs.proved": str(RUN) if proved else "",
    }


@pytest.mark.parametrize("row", TABLE, ids=lambda row: "-".join(map(str, row)))
def test_the_table(row: tuple[str, str, bool, bool]) -> None:
    assert _row(_context(*row)) == TABLE[row]


def test_no_row_passes_a_version_raising_commit_on_nothing() -> None:
    """Over every combination, the ones the plan cannot write too: a green
    gate on a commit that raises the version has its own cells or a proof
    behind it, and a nightly run's has its own cells."""
    rows = 0
    for event, release, proved, nightly in itertools.product(
        ("pull_request", "push", "schedule", "workflow_dispatch"), ("true", "false", ""), (True, False), (True, False),
    ):
        if nightly:
            expected = (NIGHT, "its own cells")
        elif release == "true":
            expected = ((), "a proving run") if proved else (FULL, "its own cells")
        else:
            expected = ((), "nothing" if release else "fails")
        assert _row(_context(event, release, proved, nightly)) == expected, (event, release, proved, nightly)
        rows += 1
    assert rows == 48


def test_the_modelled_events_are_the_table_s() -> None:
    """tests/test_gate_placement.py's events, on which every gate is held to
    run, state the results the table derives."""
    for event, context in EVENTS.items():
        ran, _ = _row(context)
        for job_id in FULL:
            assert context[f"needs.{job_id}.result"] == ("success" if job_id in ran else "skipped"), event
    assert _row(EVENTS[PROVED_EVENT]) == ((), "a proving run")


def test_the_plan_asks_on_a_release_push_alone_and_its_failure_runs_the_matrix() -> None:
    """The step runs on a push that raises the version, cannot fail the plan,
    and takes the job's own token, whose permission is the checkout's."""
    job = JOBS["plan"]
    assert job["permissions"] == {"contents": "read"}
    assert job["outputs"]["proved"] == "${{ steps.proved.outputs.proved }}"
    (step,) = [step for step in job["steps"] if step.get("id") == "proved"]
    assert step["run"] == "python scripts/matrix_gate.py --find-proof"
    assert step["continue-on-error"] is True
    assert step["env"] == {"GH_TOKEN": "${{ github.token }}"}
    asks = {
        (event, release)
        for event in ("pull_request", "push", "schedule", "workflow_dispatch") for release in ("true", "false", "")
        if evaluate(str(step["if"]), {"github.event_name": event, "steps.release.outputs.release": release})
    }
    assert asks == {("push", "true")}


@pytest.mark.parametrize("job_id", FULL)
def test_the_cells_check_out_what_the_event_names(job_id: str) -> None:
    """The proof reads a pull request's cells as a test of GitHub's merge of
    its head into the base, which is what a checkout with no `ref` takes."""
    (checkout,) = [step for step in JOBS[job_id]["steps"] if str(step.get("uses", "")).startswith("actions/checkout@")]
    assert checkout["with"] == {"persist-credentials": False}


# ---------------------------------------------------------------------------
# A cell is the same cell on every event
# ---------------------------------------------------------------------------

#: The step that runs the tests, whole: an edit to it is read by a person.
TEST_STEP = {
    "name": "Run tests",
    "shell": "bash",
    "env": {"SHARD": "${{ matrix.shard }}/${{ matrix.shards }}"},
    "run": 'pytest -v -n auto --shard="$SHARD" --matrix=full',
}

#: Every expression the two jobs hold, and why it cannot make a pull request's
#: cell another cell than a push's.  The jobs' own `if:` is the one place the
#: event may decide anything about them: it says whether the cells run at all,
#: a run in which they did not has no cells to prove by, and a cell cannot
#: read it.
EXPRESSIONS = {
    "inputs.nightly || (needs.plan.outputs.release == 'true' && needs.plan.outputs.proved == '')":
        "the jobs' `if:`, the stand-down",
    "inputs.nightly && 3 || 5": "`max-parallel` of test-macos: how many cells run at once, not what one does",
    "matrix.os": "the cell's own", "matrix.python-version": "the cell's own", "matrix.shard": "the cell's own",
    "matrix.shards": "the cell's own", "matrix.advisory": "the cell's own",
    "strategy.job-total": "the number of cells",
    "env.KIND": "the job's `env:`, a literal", "runner.temp": "the runner's directory",
}

#: Where the two that read an event-made value may stand.
READS_THE_EVENT = {
    ("if",): "inputs.nightly || (needs.plan.outputs.release == 'true' && needs.plan.outputs.proved == '')",
    ("strategy", "max-parallel"): "inputs.nightly && 3 || 5",
}

#: The variables of GitHub's own that a cell's shell may name.  The others say
#: which event, branch or commit the run is for.
GITHUB_FILES = {"GITHUB_PATH", "GITHUB_STEP_SUMMARY"}

#: The actions a cell uses: a local or an unknown one could read the event.
ACTIONS = {"actions/upload-artifact", "actions/checkout", "actions/setup-python"}

JOB_KEYS = {"name", "needs", "if", "continue-on-error", "outputs", "env", "permissions", "strategy", "runs-on", "steps"}


def _values(node: object, at: tuple[object, ...] = ()) -> Iterator[tuple[tuple[object, ...], str]]:
    """Every string of a workflow's node, a key too, and where it stands."""
    if isinstance(node, dict):
        for key, value in node.items():
            yield (*at, key), str(key)
            yield from _values(value, (*at, key))
    elif isinstance(node, list):
        for n, value in enumerate(node):
            yield from _values(value, (*at, n))
    elif isinstance(node, str):
        yield at, node


def _event_readers(workflow: dict[str, Any], job_id: str) -> list[str]:
    """What in a job of the full matrix could make a cell of a pull request's
    run another cell than a push run's."""
    job, found = workflow["jobs"][job_id], []
    for key in {"env", "defaults"} & set(workflow):
        found.append(f"the workflow's `{key}:`, which its cells inherit")
    found += [f"the job's `{key}:`" for key in sorted(set(job) - JOB_KEYS)]
    if job.get("env") != {"KIND": "test"}:
        found.append("the job's `env:` is not KIND alone")
    for at, text in _values(job):
        where = ".".join(map(str, at))
        held = [text] if at[-1] == "if" and text != "if" else re.findall(r"\$\{\{\s*(.*?)\s*\}\}", text, re.S)
        for expression in held:
            reads = expression in READS_THE_EVENT.values()
            if expression not in EXPRESSIONS or (reads and READS_THE_EVENT.get(at) != expression):  # type: ignore[call-overload]
                found.append(f"{where} reads `{expression}`")
        if text.count("${{") != len(re.findall(r"\$\{\{.*?\}\}", text, re.S)):
            found.append(f"{where} holds an expression that does not end")
        found += [f"{where} names {name}" for name in re.findall(r"GITHUB_\w+", text) if name not in GITHUB_FILES]
        if "PYTEST_ADDOPTS" in text:
            found.append(f"{where} names PYTEST_ADDOPTS")
    for n, step in enumerate(job["steps"]):
        if "if" in step:
            found.append(f"step {n} has an `if:`")
        if "uses" in step and step["uses"].split("@")[0] not in ACTIONS:
            found.append(f"step {n} uses {step['uses']}")
    tests = [step for step in job["steps"] if "pytest" in str(step.get("run", ""))]
    if tests != [TEST_STEP] or job["steps"][-1] != TEST_STEP:
        found.append("the step that runs the tests is not TEST_STEP, last of the job's")
    return found


@pytest.mark.parametrize("job_id", FULL)
def test_a_pull_request_s_cell_is_a_push_s(job_id: str) -> None:
    """A proof says that the pull request's cells ran what the push's would
    have.  So nothing in them reads the event, or a value made from it."""
    assert _event_readers(WORKFLOW, job_id) == []


def test_every_expression_allowed_is_one_a_cell_holds() -> None:
    held = {expression for job_id in FULL for at, text in _values(JOBS[job_id]) for expression in (
        [text] if at == ("if",) and text != "if" else re.findall(r"\$\{\{\s*(.*?)\s*\}\}", text, re.S))}
    assert held == set(EXPRESSIONS)


#: Edits that make a pull request's cell another cell, and what is said of
#: each.  An edit takes the workflow and the job's steps by name.
ON_PULL_REQUEST = "github.event_name != 'pull_request'"
FEWER = "${{ github.event_name == 'pull_request' && '--co' || '' }}"
_EDITS: dict[str, tuple[Callable[[dict[str, Any], dict[str, Any], dict[str, Any]], object], str]] = {
    "the tests are skipped": (lambda w, j, s: s["Run tests"].update({"if": ON_PULL_REQUEST}), "reads `github.event_name"),
    "PYTEST_ADDOPTS on the step": (
        lambda w, j, s: s["Run tests"]["env"].update(PYTEST_ADDOPTS=FEWER), "names PYTEST_ADDOPTS"),
    "PYTEST_ADDOPTS on the job": (lambda w, j, s: j["env"].update(PYTEST_ADDOPTS=FEWER), "names PYTEST_ADDOPTS"),
    "PYTEST_ADDOPTS on the workflow": (lambda w, j, s: w.update(env={"PYTEST_ADDOPTS": FEWER}), "the workflow's `env:`"),
    "PYTEST_ADDOPTS by a file": (
        lambda w, j, s: s["Install dependencies"].update(
            run=s["Install dependencies"]["run"] + 'echo "PYTEST_ADDOPTS=--co" >> "$GITHUB_ENV"\n'), "names GITHUB_ENV"),
    "the checkout is skipped": (lambda w, j, s: s["checkout"].update({"if": ON_PULL_REQUEST}), "reads `github.event_name"),
    "the checkout is another commit": (
        lambda w, j, s: s["checkout"]["with"].update(ref="${{ github.head_ref }}"), "reads `github.head_ref`"),
    "a step is skipped by a constant": (lambda w, j, s: s["Install dependencies"].update({"if": "true"}), "has an `if:`"),
    "the event by another spelling": (
        lambda w, j, s: s["Install dependencies"].update(env={"E": "${{ GitHub['event_name'] }}"}), "reads `GitHub["),
    "the shell reads the event": (
        lambda w, j, s: s["Install dependencies"].update(run='[ "$GITHUB_EVENT_NAME" = push ]'), "names GITHUB_EVENT_NAME"),
    "the plan's changed files": (
        lambda w, j, s: s["Install dependencies"].update(env={"C": "${{ needs.plan.outputs.changed }}"}),
        "reads `needs.plan.outputs.changed`"),
    "the runner is another": (
        lambda w, j, s: j.update({"runs-on": "${{ github.ref == 'refs/heads/main' && matrix.os || 'x' }}"}), "runs-on reads"),
    "a cell's matrix reads the stand-down": (
        lambda w, j, s: j["strategy"].update(matrix={"os": ["${{ " + READS_THE_EVENT[("if",)] + " }}"]}),
        "strategy.matrix.os.0 reads"),
    "a local action": (lambda w, j, s: j["steps"].insert(0, {"uses": "./.github/actions/x"}), "uses ./.github"),
    "a job key of its own": (lambda w, j, s: j.update(container="x"), "the job's `container:`"),
    "the job's defaults": (lambda w, j, s: j.update(defaults={"run": {"shell": "true {0}"}}), "the job's `defaults:`"),
    "a sample": (lambda w, j, s: s["Run tests"].update(run='pytest -v -n auto --shard="$SHARD"'), "is not TEST_STEP"),
    "a red test step that passes": (lambda w, j, s: s["Run tests"].update({"continue-on-error": True}), "is not TEST_STEP"),
}


@pytest.mark.parametrize("edit", _EDITS)
@pytest.mark.parametrize("job_id", FULL)
def test_an_edit_that_splits_the_cells_by_event_is_named(job_id: str, edit: str) -> None:
    # Loaded anew: the two jobs' steps are one list by alias, and it is edited.
    workflow = yaml.safe_load(CI.read_text(encoding="utf-8"))
    job = workflow["jobs"][job_id]
    steps = {step.get("name", str(step.get("uses")).split("@")[0].removeprefix("actions/")): step for step in job["steps"]}
    change, said = _EDITS[edit]
    change(workflow, job, steps)
    found = _event_readers(workflow, job_id)
    assert any(said in one for one in found), found


# ---------------------------------------------------------------------------
# The jobs and the workflow that act on a failed run
# ---------------------------------------------------------------------------


def test_a_gate_that_finds_no_proof_files_no_cell_and_is_not_re_run() -> None:
    """The push run whose matrix stood down and whose gate failed: no cell of
    it failed or was dropped, so matrix-issue files nothing, and
    matrix-rerun.yml's script leaves it to a person."""
    assert not evaluate(str(JOBS["matrix-issue"]["if"]), EVENTS[PROVED_EVENT])
    spec = importlib.util.spec_from_file_location("matrix_rerun_once", ROOT / "scripts" / "matrix_rerun.py")
    assert spec is not None and spec.loader is not None
    rerun = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rerun)
    run = rerun.Run("CI", "push", "main", "failure", 1, 1, True)
    stood_down = [rerun.Job(n, str(JOBS[job_id]["name"]), "skipped", 0) for n, job_id in enumerate(FULL, 1)]
    gate = rerun.Job(3, "matrix-gate", "failure", 5)
    decision = rerun.decide(run, [*stood_down, gate])
    assert not decision.rerun
    assert "did not run in this attempt" in decision.why
