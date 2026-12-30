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
from collections.abc import Callable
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
JOBS: dict[str, Any] = yaml.safe_load(CI.read_text(encoding="utf-8"))["jobs"]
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

NAMES = [render(str(JOBS[job_id]["name"]), cell) for job_id in FULL for cell in _matrix_cells(JOBS[job_id])]


def _job(name: str, conclusion: str = "success", steps: int = 9) -> dict[str, Any]:
    return {"name": name, "status": "completed", "conclusion": conclusion, "steps": [{}] * steps}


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
    """`gh api` as `prove` calls it, over one run.  It applies none of the
    filters a request names, so a check that leans on one is seen."""

    def __init__(
        self, *, parents: tuple[str, ...] = (MAIN, HEAD), run: dict[str, Any] | None = None,
        fork_point: str = MAIN, listing: str = "every cell passed", before: int = 0,
        fail: Callable[[int], Exception | None] = lambda _call: None,
    ) -> None:
        self.parents, self.fork_point, self.fail = parents, fork_point, fail
        self.attempts = LISTINGS[listing][0]
        self.run = {"id": RUN, "run_attempt": 2, "path": ".github/workflows/ci.yml", "event": "pull_request",
                    "conclusion": "success", "repository": REPO, "head": HEAD, "tree": TREE, **(run or {})}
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
            return json.dumps({"tree": TREE, "parents": list(self.parents)})
        if path.startswith("actions/workflows/ci.yml/runs?"):
            page = int(path.rsplit("&page=", 1)[1])
            return json.dumps([*self.newer, self.run][(page - 1) * mg.PAGE:page * mg.PAGE])
        if path == f"compare/{MAIN}...{self.run['head']}?per_page=1":
            return self.fork_point + "\n"
        found = re.fullmatch(rf"actions/runs/{RUN}/attempts/(\d+)/jobs\?per_page={mg.PAGE}&page=(\d+)", path)
        assert found, path
        return _page(self.attempts[int(found[1])], int(found[2]))

    def prove(self) -> Any:
        return mg.prove(REPO, MERGE, _reads(self))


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
        "GITHUB_RUN_ID": "52488201741", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_OUTPUT": str(output), **changed,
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
    assert calls == 1 + 1 + 1 + 3, whole.asked
    for call, status in itertools.product(range(1, calls + 1), (403, 404, 422, 502, None)):

        def fail(n: int, at: int = call, code: int | None = status) -> Exception | None:
            return mg.ApiError("refused", code) if n >= at else None  # type: ignore[no-any-return]

        found = GitHub(parents=KINDS[kind], fail=fail).prove()
        assert found.run is None and "is not known" in found.why, (call, status, found.why)


@pytest.mark.parametrize("answer", ["", "null", "{}", "[1]", "[{}]", '{"tree": null, "parents": []}', "\x00"])
@pytest.mark.parametrize("call", range(1, 7))
def test_an_answer_it_cannot_read_proves_nothing(call: int, answer: str) -> None:
    github = GitHub()

    def api(*args: str) -> str:
        body = github(*args)
        return answer if len(github.asked) >= call else body

    found = mg.prove(REPO, MERGE, _reads(api))
    assert found.run is None and "is not known" in found.why, found.why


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

    assert mg.prove(REPO, sha, mg.Reads(api)).run is None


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
