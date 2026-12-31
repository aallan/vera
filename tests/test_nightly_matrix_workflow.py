"""The nightly full matrix is a workflow of its own, and every gating job runs on a pinned image.

`release.yml` starts on the completion of the workflow named CI (ci.yml),
and its gate goes on only for CI's successful push run on main.  The nightly
full matrix was a schedule of ci.yml's own, so each night's completion
started a release run that the gate skipped whole, a grey run on the
Actions page every morning (run 40857508689, 2026-10-29).  The nightly run
is `nightly-matrix.yml`, Nightly matrix, which calls ci.yml with
`nightly: true`.  A called workflow's jobs run inside its caller's run,
which carries the caller's name and event: python/cpython's
`reusable-docs.yml` is called by its `build.yml` and pushed to directly,
and its run list holds its own push and dispatch runs and none of the calls
(measured 2026-10-29), so no run of Nightly matrix is a run of CI.  The
matrix keeps one definition, ci.yml's, and the release workflow is as it
was.

The runners: every job of every workflow runs on an explicit image (README
§ Supported platforms), so a label GitHub moves to a new OS release never
changes what a merge or a release is tested on; macOS was pinned for that
reason before.  The nightly run alone also runs the `watch` job on the
floating `-latest` labels and the newest release image no pinned cell runs:
advisory cells, whose failure files an issue (matrix-issue) and blocks
nothing.  Under every push and pull-request event, no job that runs takes a
runner outside the pinned images.

The re-run: a run of either workflow on main that failed only because GitHub
dropped cells unrun is re-run by `matrix-rerun.yml` (#1958), which hears
both workflows by name, holds `actions: write`, `checks: read` and
`contents: read` alone, runs `scripts/matrix_rerun.py` with nothing from
the event in its command, and is no workflow release.yml hears.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest
import yaml

from tests.test_gate_placement import EVENTS, PROVED_EVENT, _matrix_cells, evaluate, render
from tests.test_matrix_gate import FULL_MATRIX

ROOT = Path(__file__).resolve().parent.parent
WORKFLOWS = ROOT / ".github" / "workflows"
CI = WORKFLOWS / "ci.yml"
NIGHTLY = WORKFLOWS / "nightly-matrix.yml"
RELEASE = WORKFLOWS / "release.yml"

#: The images every job runs on, the watch job's cells apart: the ones README
#: § Supported platforms names.  `windows-2025-vs2026` is the Windows Server
#: 2025 image by its own name: GitHub moved `windows-latest` and
#: `windows-2025` to it from the Visual Studio 2022 image in June 2026
#: (actions/runner-images#14017).
PINNED = frozenset({"ubuntu-24.04", "ubuntu-24.04-arm", "macos-15", "macos-26", "windows-2025-vs2026"})

#: The images the nightly run watches: the floating labels, and the newest
#: release image GitHub lists that no pinned cell runs.  The newest macOS
#: and Windows release images, `macos-26` and `windows-2025-vs2026`, are
#: pinned cells; `xcode-27`, macOS 27 with Xcode 27, is a preview, which
#: joins when GitHub lists it as a release image.
WATCHED = frozenset({"ubuntu-latest", "windows-latest", "macos-latest", "ubuntu-26.04"})

#: The events on which the merge path runs: every pull request and push.
GATING = tuple(event for event in EVENTS if not event.startswith("nightly"))
NIGHTLY_EVENTS = ("nightly schedule", "nightly dispatch")


#: The events a failed cell files an issue on: every push, and the schedule.
FILING = {"push of a merge into main", "push of a release merge into main", PROVED_EVENT, "nightly schedule"}


def _load(path: Path) -> dict[Any, Any]:
    return dict(yaml.safe_load(path.read_text(encoding="utf-8")))


def _triggers(workflow: dict[Any, Any]) -> dict[str, Any]:
    # YAML 1.1 reads the bare key `on` as True.
    return dict(workflow["on"] if "on" in workflow else workflow[True])


def _runners(job: dict[str, Any]) -> list[str]:
    """The runner each of a job's cells takes; a runner that names no matrix
    value is every cell's."""
    runs_on = str(job.get("runs-on", ""))
    if "${{" not in runs_on:
        return [runs_on]
    return [render(runs_on, cell) for cell in _matrix_cells(job)]


def _runs(job: dict[str, Any], event: str) -> bool:
    condition = job.get("if")
    return condition is None or bool(evaluate(str(condition), EVENTS[event]))


# ---------------------------------------------------------------------------
# The nightly run is a workflow of its own, which calls ci.yml
# ---------------------------------------------------------------------------


def test_ci_runs_on_a_push_a_pull_request_and_a_call_and_on_no_schedule() -> None:
    """A schedule of ci.yml's own is a run of CI, whose completion starts a
    release run; the nightly run's schedule is nightly-matrix.yml's."""
    on = _triggers(_load(CI))
    assert "schedule" not in on
    assert set(on) == {"push", "pull_request", "workflow_call"}, on
    assert on["push"] == {"branches": ["main"]} and on["pull_request"] == {"branches": ["main"]}


def test_ci_takes_the_nightly_input_and_the_one_secret_it_reads() -> None:
    """`nightly` is what runs the full matrix and the watched images on a
    call, and the Codecov token is the one secret ci.yml reads beyond the
    token every called workflow gets."""
    call = _triggers(_load(CI))["workflow_call"]
    assert set(call["inputs"]) == {"nightly"}
    assert call["inputs"]["nightly"]["type"] == "boolean"
    assert call["inputs"]["nightly"]["default"] is False
    read = set(re.findall(r"\bsecrets\.(\w+)", CI.read_text(encoding="utf-8"))) - {"GITHUB_TOKEN"}
    assert read == {"CODECOV_TOKEN"}
    assert call["secrets"] == {name: {"required": False} for name in read}


def test_the_nightly_runs_on_its_schedule_and_on_demand() -> None:
    nightly = _load(NIGHTLY)
    assert nightly["name"] == "Nightly matrix"
    on = _triggers(nightly)
    assert set(on) == {"schedule", "workflow_dispatch"}, on
    assert on["schedule"] == [{"cron": "0 19 * * *"}]
    assert on["workflow_dispatch"] is None


def test_the_nightly_calls_ci_and_defines_no_matrix_of_its_own() -> None:
    """One definition of the full matrix: the nightly's one job is a call of
    ci.yml with `nightly: true`, so the test and watch matrices, matrix-gate
    and matrix-issue are ci.yml's own jobs, the run lists them under the
    job's name (`CI / test (ubuntu-24.04, 3.11)`), and nothing here runs a
    step."""
    nightly = _load(NIGHTLY)
    assert list(nightly["jobs"]) == ["ci"], nightly["jobs"]
    job = nightly["jobs"]["ci"]
    assert job["name"] == "CI"
    assert job["uses"] == "./.github/workflows/ci.yml"
    assert job["with"] == {"nightly": True}
    assert not {"strategy", "steps", "runs-on"} & set(job), job


def test_the_call_grants_what_ci_s_jobs_ask_and_passes_the_secrets_they_read() -> None:
    """A called workflow's jobs get no more than the caller grants, and a
    secret only when the caller passes it; the workflow itself grants
    nothing."""
    ci = _load(CI)
    asked: dict[str, str] = {}
    for job in ci["jobs"].values():
        for scope, level in (job.get("permissions") or {}).items():
            if asked.get(scope) != "write":
                asked[scope] = level
    nightly = _load(NIGHTLY)
    job = nightly["jobs"]["ci"]
    assert nightly["permissions"] == {}
    assert job["permissions"] == asked, (job["permissions"], asked)
    declared = _triggers(ci)["workflow_call"]["secrets"]
    assert job["secrets"] == {name: f"${{{{ secrets.{name} }}}}" for name in declared}


def test_the_nightly_sets_no_concurrency_group_of_its_own() -> None:
    """ci.yml's group governs the called run, under the caller's name, and
    a caller group of the same name would wait on itself."""
    nightly = _load(NIGHTLY)
    assert "concurrency" not in nightly
    assert all("concurrency" not in job for job in nightly["jobs"].values())


def test_the_nightly_run_has_a_concurrency_group_of_its_own() -> None:
    """A called workflow's `github.workflow` is its caller's, so the nightly
    run's group is neither a push run's nor a pull request's, and the
    `schedule` branch the group carried is gone."""
    concurrency = _load(CI)["concurrency"]
    assert "schedule" not in str(concurrency["group"])
    groups = {event: render(str(concurrency["group"]), {**EVENTS[event], "github.sha": "1" * 40})
              for event in EVENTS}
    assert groups["nightly schedule"] == "Nightly matrix-refs/heads/main"
    assert groups["nightly schedule"] not in {groups[event] for event in GATING}
    assert not evaluate(str(concurrency["cancel-in-progress"]), EVENTS["nightly schedule"])


def test_the_full_matrix_runs_nightly_and_where_the_version_rises() -> None:
    """The full matrix's jobs run on the nightly run, scheduled or
    dispatched, and on a pull request or push that raises
    [project].version, and nowhere else: not on the push of a release merge
    whose files its pull request's run tested."""
    for job_id in FULL_MATRIX:
        job = _load(CI)["jobs"][job_id]
        running = {event for event in EVENTS if _runs(job, event)}
        assert running == {
            "pull request that raises the version", "push of a release merge into main", *NIGHTLY_EVENTS,
        }, (job_id, running)


def test_a_failed_cell_files_on_the_scheduled_nightly_and_the_push_run() -> None:
    """matrix-issue files where no pull request's checks show the failure:
    the push run and the scheduled nightly run.  A dispatched nightly run is
    watched by whoever started it."""
    job = _load(CI)["jobs"]["matrix-issue"]
    failed = {"needs.test.result": "failure", "needs.matrix-gate.outputs.failed": '["test (macos-15, 3.11)"]'}
    filing = {event for event in EVENTS if evaluate(str(job["if"]), {**EVENTS[event], **failed})}
    assert filing == FILING, filing


def test_a_failed_watched_cell_alone_files_where_a_failed_cell_does() -> None:
    """A night on which only a watched cell failed: the matrix passed, the
    gate named no failed cell, and its `watched` output names one.
    matrix-issue files on the events it files a failed cell on, and on no
    other."""
    job = _load(CI)["jobs"]["matrix-issue"]
    watched = {"needs.matrix-gate.outputs.watched": '["watch (ubuntu-latest, 3.12)"]'}
    filing = {event for event in EVENTS if evaluate(str(job["if"]), {**EVENTS[event], **watched})}
    assert filing == FILING, filing


def test_a_cell_that_never_started_on_the_last_attempt_files_where_a_failed_cell_does() -> None:
    """A night still red after matrix-rerun.yml's last re-run: the matrix's
    result is `abandoned`, the gate named no failed cell, and its `dropped`
    output names the cell that never started.  matrix-issue files on the
    events it files a failed cell on, and on no other."""
    job = _load(CI)["jobs"]["matrix-issue"]
    dropped = {"needs.test.result": "abandoned",
               "needs.matrix-gate.outputs.dropped": '["test (macos-15, 3.12)"]'}
    filing = {event for event in EVENTS if evaluate(str(job["if"]), {**EVENTS[event], **dropped})}
    assert filing == FILING, filing


def test_the_release_trigger_and_gate_are_as_they_were() -> None:
    """The move asks nothing of release.yml: it hears CI's completed runs on
    main, and its gate admits a dispatch and CI's successful push run of
    this repository on main.  Pinned as text, so an edit to either is a
    deliberate one; tests/test_await_ci.py evaluates the gate over every
    run it can hear."""
    release = _load(RELEASE)
    assert _triggers(release)["workflow_run"] == {
        "workflows": ["CI"], "types": ["completed"], "branches": ["main"],
    }
    assert release["jobs"]["ci"]["if"] == (
        "github.event_name == 'workflow_dispatch'"
        " || (github.event.workflow_run.conclusion == 'success'"
        " && github.event.workflow_run.event == 'push'"
        " && github.event.workflow_run.head_branch == 'main'"
        " && github.event.workflow_run.head_repository.full_name == github.repository)"
    )
    assert _load(CI)["name"] == "CI"


# ---------------------------------------------------------------------------
# The images: pinned for gating, latest for watching
# ---------------------------------------------------------------------------


def test_every_job_but_the_watch_job_runs_on_a_pinned_image() -> None:
    """Every workflow's every job, every cell of a matrix job's, names an
    explicit image; a call runs the called workflow's jobs, which the loop
    reads there."""
    for path in sorted(WORKFLOWS.glob("*.yml")):
        for job_id, job in _load(path)["jobs"].items():
            if "uses" in job or (path.name, job_id) == ("ci.yml", "watch"):
                continue
            for runner in _runners(job):
                assert runner in PINNED, (path.name, job_id, runner)


def test_no_running_job_of_a_push_or_pull_request_takes_an_image_outside_the_pinned() -> None:
    """The merge path's events, the required checks among their jobs: under
    each, every job that runs takes a pinned image on every cell."""
    jobs = _load(CI)["jobs"]
    for event in GATING:
        for job_id, job in jobs.items():
            if _runs(job, event):
                for runner in _runners(job):
                    assert runner in PINNED, (event, job_id, runner)


def test_the_watched_images_run_on_the_nightly_alone_and_block_nothing() -> None:
    """The watch job's cells are the floating labels and the newest release
    image no pinned cell runs, at Python 3.12; it runs on the nightly run
    alone, and each cell may fail without failing the run."""
    job = _load(CI)["jobs"]["watch"]
    assert set(_runners(job)) == WATCHED
    assert {cell["matrix.python-version"] for cell in _matrix_cells(job)} == {"3.12"}
    assert not WATCHED & PINNED
    assert {event for event in EVENTS if _runs(job, event)} == set(NIGHTLY_EVENTS)
    assert job["continue-on-error"] is True


def test_the_watched_labels_appear_in_no_other_job() -> None:
    """A watched label in any other job's runner or matrix, in any workflow,
    would run it where the watch job's condition does not hold."""
    for path in sorted(WORKFLOWS.glob("*.yml")):
        for job_id, job in _load(path)["jobs"].items():
            if (path.name, job_id) == ("ci.yml", "watch"):
                continue
            text = yaml.safe_dump({key: job.get(key) for key in ("runs-on", "strategy")})
            for label in sorted(WATCHED):
                assert label not in text, (path.name, job_id, label)


def test_the_cells_steps_and_parts_are_stated_once() -> None:
    """The macOS and the watched cells' steps and parts are the test job's
    own, by alias, not copies that agree: the loader gives an alias the very
    object its anchor names.  Runner, permissions and dependency are the
    same, so a cell's red is its image's."""
    jobs = _load(CI)["jobs"]
    for job_id in ("test-macos", "watch"):
        assert jobs[job_id]["steps"] is jobs["test"]["steps"], job_id
        for key in ("shard", "shards"):
            assert jobs[job_id]["strategy"]["matrix"][key] is jobs["test"]["strategy"]["matrix"][key], (job_id, key)
        for key in ("runs-on", "permissions", "needs"):
            assert jobs[job_id][key] == jobs["test"][key], (job_id, key)
    assert jobs["test-macos"]["if"] == jobs["test"]["if"]
    assert jobs["test-macos"]["name"] == jobs["test"]["name"]


def test_every_cell_records_the_image_it_ran_on() -> None:
    """A label names an image only until GitHub moves it, so a cell's first
    steps keep the image its runner booted, by `ImageOS` and `ImageVersion`,
    in a record named for the cell, and matrix-gate waits for every cell
    whose record matrix-issue reads.  The upload fails soft: the record is
    a diagnostic, and an artifact service's error on a version-raising pull
    request would otherwise fail a cell matrix-gate reads."""
    jobs = _load(CI)["jobs"]
    record, keep = jobs["test"]["steps"][:2]
    assert record["name"] == "Record the runner image"
    assert "$ImageOS" in record["run"] and "$ImageVersion" in record["run"]
    assert keep["uses"].startswith("actions/upload-artifact@")
    assert keep["with"]["overwrite"] is True
    assert keep["continue-on-error"] is True
    assert {*FULL_MATRIX, "watch"} <= set(jobs["matrix-gate"]["needs"])


def test_no_two_cells_keep_a_record_under_one_name() -> None:
    """The records are artifacts of one run, uploaded with `overwrite`, and
    matrix-issue downloads them into one folder: two parts of an image and
    Python version sharing an artifact's name, or a file's, would leave one
    record for both, and an issue naming the wrong build.  The name follows
    the cell's own, whichever job runs the cell.  Each name is one
    upload-artifact and Windows accept, and the pattern matrix-issue fetches."""
    jobs = _load(CI)["jobs"]
    artifacts, files, cells = [], [], []
    for job_id in (*FULL_MATRIX, "watch"):
        record, keep = jobs[job_id]["steps"][:2]
        for cell in _matrix_cells(jobs[job_id]):
            context = {"github.job": job_id, "env.KIND": jobs[job_id].get("env", {}).get("KIND"), **cell}
            kind = "watch" if job_id == "watch" else "test"
            expected = (f"runner-image-{kind}-{cell['matrix.os']}-{cell['matrix.python-version']}"
                        f"-{cell['matrix.shard']}-of-{cell['matrix.shards']}")
            assert render(str(keep["with"]["name"]), context) == expected, job_id
            artifacts.append(render(str(keep["with"]["name"]), context))
            files.append(render(str(record["env"]["RECORD"]), context))
            cells.append((render(str(record["env"]["CELL"]), context), render(str(jobs[job_id]["name"]), context)))
    assert len(set(artifacts)) == len(artifacts) == 28 + 24 + 16, sorted(artifacts)
    assert len(set(files)) == len(files), sorted(files)
    for name in [*artifacts, *files]:
        assert re.fullmatch(r"[\w.-]+", name), name
    assert all(name.startswith("runner-image-") for name in artifacts)
    assert all(recorded == listed for recorded, listed in cells), cells


def test_the_full_matrix_is_the_platforms_the_readme_supports() -> None:
    """README § Supported platforms names each image and its Python versions
    for a reader; the full matrix's two jobs are what runs."""
    section = (ROOT / "README.md").read_text(encoding="utf-8").split("Supported platforms\n", 1)[1]
    bullets = [line for line in section.split("These are the supported images", 1)[0].splitlines()
               if line.startswith("- ")]
    images = {
        "macOS 15": "macos-15", "macOS 26": "macos-26",
        "Windows Server 2025": "windows-2025-vs2026",
    }
    named = set()
    for line in bullets:
        found = {image for words, image in images.items() if words in line}
        if "Ubuntu 24.04 LTS" in line:
            found.add("ubuntu-24.04-arm" if "aarch64" in line else "ubuntu-24.04")
        assert found, line
        named |= {(image, python) for image in found for python in re.findall(r"\b3\.\d+\b", line)}
    cells = {(cell["matrix.os"], cell["matrix.python-version"])
             for job_id in FULL_MATRIX for cell in _matrix_cells(_load(CI)["jobs"][job_id])}
    assert cells == named, cells ^ named


# ---------------------------------------------------------------------------
# The full matrix asks for no more macOS runners than run at once
# ---------------------------------------------------------------------------

#: The macOS jobs GitHub runs at once for this account.  The nightly runs of
#: 25 November to 1 December 2026 each asked for seven together (six cells of
#: the full matrix and the watched `macos-latest`): five started, and the
#: other two waited in GitHub's own queue until one finished, over an hour
#: later.  A job that waited 74 minutes there was served; one that waited 82
#: (run 46421553468) and one that waited 85 (run 46735253579) were dropped,
#: "The job was not acquired by Runner of type hosted even after multiple
#: attempts", and matrix-gate failed on a cell that never ran.
MACOS_RUNNERS = 5


def _is_macos(cell: dict[str, object]) -> bool:
    return str(cell["matrix.os"]).startswith("macos")


def test_the_macos_cells_are_in_the_job_that_holds_them_back() -> None:
    """Every macOS cell of the full matrix is in the job whose
    `max-parallel` limits it, and no other cell is, so no Linux or Windows
    cell waits behind a macOS runner."""
    jobs = _load(CI)["jobs"]
    assert not any(map(_is_macos, _matrix_cells(jobs["test"])))
    macos = _matrix_cells(jobs["test-macos"])
    assert len(macos) == 24 and all(map(_is_macos, macos))
    assert "max-parallel" in jobs["test-macos"]["strategy"]


@pytest.mark.parametrize("event", EVENTS)
def test_a_run_asks_for_the_macos_runners_there_are_and_no_more(event: str) -> None:
    """`max-parallel` holds a job's other cells back inside the workflow.  On
    the nightly run three tested cells run beside two watched ones, which
    may both be macOS ones; on any other run the watch job does not run, and
    the macOS cells of the full matrix, where they run, take all five."""
    limits = {
        job_id: evaluate(str(job["strategy"]["max-parallel"]), EVENTS[event])
        for job_id, job in _load(CI)["jobs"].items()
        if "strategy" in job and any(str(cell.get("matrix.os")).startswith("macos") for cell in _matrix_cells(job))
        and _runs(job, event)
    }
    if event in NIGHTLY_EVENTS:
        assert limits == {"test-macos": 3, "watch": 2}
    elif _runs(_load(CI)["jobs"]["test"], event):
        assert limits == {"test-macos": 5}
    else:
        assert limits == {}
    assert not limits or sum(limits.values()) == MACOS_RUNNERS


def test_no_cell_waits_in_a_concurrency_group() -> None:
    """A group keeps one job waiting and cancels it for a third arrival, and
    matrix-gate fails on a cancelled cell: no job that runs in parts has one."""
    jobs = _load(CI)["jobs"]
    for job_id in (*FULL_MATRIX, "watch"):
        assert "concurrency" not in jobs[job_id], job_id


#: The jobs GitHub runs at once for this account, the macOS ones among them.
RUNNERS = 20

#: The jobs of the nightly mutation sweep, which can still be running when the
#: nightly matrix starts, as scripts/mutate_sweep.py states them.
SWEEP = int(re.findall(r"^JOBS = ([0-9]+)$", (ROOT / "scripts" / "mutate_sweep.py").read_text(encoding="utf-8"), re.M)[0])

#: The runner-hours of the full matrix's Linux and Windows cells and of its
#: macOS cells, every class-instrument cell in them, on v0.2.12's push run
#: (52488201741).
LINUX_WINDOWS_HOURS, MACOS_HOURS = 46.4, 35.7


@pytest.mark.parametrize("event", EVENTS)
def test_the_linux_and_windows_cells_leave_the_macos_cells_their_runners(event: str) -> None:
    """GitHub has no job priority, so the Linux and Windows cells' own
    `max-parallel` is what keeps them off the runners the macOS cells wait
    for.  Beside the macOS and the watched cells, it leaves room for the long
    jobs that run at the same time: a push's coverage shards, the nightly
    sweep's jobs.  A release pull request's shards do not all fit, but they
    end within the hour, and no waiting cell takes a runner that they free."""
    jobs = _load(CI)["jobs"]
    if not _runs(jobs["test"], event):
        return
    held = sum(
        int(str(evaluate(str(jobs[job_id]["strategy"]["max-parallel"]), EVENTS[event])))
        for job_id in (*FULL_MATRIX, "watch") if _runs(jobs[job_id], event)
    )
    beside = SWEEP if event in NIGHTLY_EVENTS else (
        len(_matrix_cells(jobs["coverage-shard"])) if _runs(jobs["coverage-shard"], event) else 0)
    assert held + beside <= RUNNERS, (event, held, beside)


def test_the_linux_and_windows_limit_does_not_make_a_run_longer() -> None:
    """The macOS cells, five at once, are still the run's longest part."""
    limit = _load(CI)["jobs"]["test"]["strategy"]["max-parallel"]
    assert limit == 8
    assert LINUX_WINDOWS_HOURS / limit < MACOS_HOURS / MACOS_RUNNERS


# ---------------------------------------------------------------------------
# A run that lost only cells GitHub never ran is re-run (#1958)
# ---------------------------------------------------------------------------

RERUN = WORKFLOWS / "matrix-rerun.yml"


def test_the_re_run_hears_ci_and_the_nightly_completing_on_main() -> None:
    """The names it hears are the two workflows' own: a renamed workflow
    would leave it deaf."""
    rerun = _load(RERUN)
    assert rerun["name"] == "Matrix re-run"
    on = _triggers(rerun)
    assert set(on) == {"workflow_run"}, on
    assert on["workflow_run"] == {
        "workflows": [_load(CI)["name"], _load(NIGHTLY)["name"]], "types": ["completed"], "branches": ["main"],
    }
    assert on["workflow_run"]["workflows"] == ["CI", "Nightly matrix"]


def test_the_re_run_holds_what_it_needs_and_no_more() -> None:
    """`actions: write` to read the run and re-run its jobs, `checks: read`
    for the dropped jobs' annotations, `contents: read` for the checkout;
    the workflow grants nothing, and the token stays out of `.git/config`."""
    rerun = _load(RERUN)
    assert rerun["permissions"] == {}
    (job,) = rerun["jobs"].values()
    assert job["permissions"] == {"actions": "write", "checks": "read", "contents": "read"}
    (checkout,) = [step for step in job["steps"] if str(step.get("uses", "")).startswith("actions/checkout@")]
    assert checkout["with"] == {"persist-credentials": False}
    assert "ref" not in checkout["with"]


def test_the_re_run_puts_nothing_from_the_event_into_a_command() -> None:
    """The one step runs the script, whose decision reads the event from
    the file Actions writes; no `${{ }}` reaches a `run:` line, and the only
    value the step's environment takes is the token."""
    (job,) = _load(RERUN)["jobs"].values()
    runs = [step for step in job["steps"] if "run" in step]
    assert [step["run"].strip() for step in runs] == ["python3 scripts/matrix_rerun.py"]
    assert runs[0]["env"] == {"GH_TOKEN": "${{ github.token }}"}
    for step in job["steps"]:
        assert "${{" not in str(step.get("run", "")), step
        for value in (step.get("with") or {}).values():
            assert "github.event" not in str(value), step


@pytest.mark.parametrize("event", ["push", "schedule", "pull_request", "workflow_dispatch"])
@pytest.mark.parametrize("conclusion", ["failure", "success", "cancelled"])
def test_the_re_run_job_starts_on_a_failed_push_or_scheduled_run(event: str, conclusion: str) -> None:
    """The job's condition is a cheap filter, which the script checks again
    with the rest (tests/test_matrix_rerun.py)."""
    (job,) = _load(RERUN)["jobs"].values()
    starts = bool(evaluate(str(job["if"]), {
        "github.event.workflow_run.conclusion": conclusion, "github.event.workflow_run.event": event,
    }))
    assert starts is (conclusion == "failure" and event in ("push", "schedule"))


def test_the_re_run_leaves_the_release_gate_as_it_was() -> None:
    """A re-run that turns CI's push run green completes that run again, and
    release.yml's gate reads it as it reads any: the trigger and the gate are
    the ones test_the_release_trigger_and_gate_are_as_they_were pins, and the
    re-run workflow is no name release.yml hears."""
    release = _triggers(_load(RELEASE))["workflow_run"]
    assert _load(RERUN)["name"] not in release["workflows"]
