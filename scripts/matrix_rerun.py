#!/usr/bin/env python
"""Whether a failed full-matrix run on main lost only cells GitHub never ran,
and if so, its failed jobs re-run.

GitHub sometimes drops a job before any runner takes it: the job waits in
GitHub's own queue, is cancelled with no step run, and its check run carries
the failure annotation ``The job was not acquired by Runner of type hosted
even after multiple attempts``.  A dropped cell of the full test matrix
fails ``matrix-gate`` (scripts/matrix_gate.py), as it should, since the cell
never ran; and nothing asks GitHub again.  The nightly run of 7 December 2026
(run 47820449304) lost ``test (macos-15, 3.12)`` so on its first attempt and
on its second, and the night of 8 December (run 48074674748) lost the same
cell on its first, every test that ran green each time.

``matrix-rerun.yml`` runs this script when a run of CI or of Nightly matrix
on main completes.  :func:`decide` answers from the run and the job listing
of the attempt that completed:

- the run must be one of the two that gate something nobody else watches:
  Nightly matrix's scheduled run, and CI's run for a push (the full matrix
  runs there when the push raises the version, and its completion is the one
  ``release.yml`` waits for), on ``main`` of this repository.  A pull
  request's run is re-run by whoever owns the pull request, and a dispatched
  nightly run by whoever started it;
- the run's conclusion must be ``failure``, and the full matrix must have
  run in it: some cell ``test (<os>, <python>, part K/N)`` in the listing is
  not skipped;
- the attempt must be the run's latest, so a re-run someone else started
  is not asked for twice, and below :data:`LAST_ATTEMPT`, so one run is
  re-run at most twice.  On the attempt it leaves, ``matrix-gate`` hands
  the cells that never started to ``matrix-issue``, which files the run
  (scripts/matrix_gate.py's ``LAST_ATTEMPT`` is this one);
- every job that concluded anything but ``success`` or ``skipped`` must be
  either dropped (:func:`is_dropped`: ``cancelled``, no steps, and the
  annotation above) or ``matrix-gate`` concluding ``failure``, which a
  dropped cell fails by itself; and at least one job must be dropped.  Any
  other job that did not succeed, a cell or a watched cell that ran and
  failed above all, leaves the run alone, as it was before.

When the answer is yes, the script asks GitHub to re-run the run's failed
jobs (``POST .../actions/runs/{id}/rerun-failed-jobs``), which runs the
dropped cells and every job that needs them, ``matrix-gate`` and
``matrix-issue`` among them, as a new attempt of the same run.  Its
completion brings this workflow back, with the attempt's number one higher.

Everything read from the run is compared, and none of it is put into a
command line, a shell or an expression: the job names and annotation text
come from GitHub's API, and the workflow that runs this holds a token that
can re-run jobs.  The run's id and attempt are checked to be numbers before
they go into an API path.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from typing import Any, NamedTuple

#: The annotation GitHub puts on the check run of a job it dropped unrun.
DROPPED = "The job was not acquired by Runner of type hosted even after multiple attempts"

#: The attempt that is not re-run: attempts 1 and 2 may be, so one run is
#: re-run at most twice.
LAST_ATTEMPT = 3

#: The runs that qualify, by workflow name and event.  The nightly run is a
#: run of Nightly matrix, which calls ci.yml; a push run is CI's own.
QUALIFYING = frozenset({("Nightly matrix", "schedule"), ("CI", "push")})

#: The branch the runs must be on.
BRANCH = "main"

#: The conclusions that need no re-run.
_FINE = frozenset({"success", "skipped"})

#: The job a dropped cell fails by itself (ci.yml's ``matrix-gate``).
GATE = "matrix-gate"

#: A cell of the full matrix as ci.yml names it; scripts/matrix_gate.py's
#: ``CELL``, which tests/test_matrix_rerun.py holds this equal to.
CELL = re.compile(r"test \([^,()]+, [^,()]+, part [1-9][0-9]*/[1-9][0-9]*\)")

#: The calling job's name before a job's own, as a call's run lists the
#: called workflow's jobs (``CI / ``); matrix_gate.py's ``_CALLER``.
_CALLER = re.compile(r"[^/]+ / ")

#: A run's id and an attempt's number: a positive decimal number.
_NUMBER = re.compile(r"[1-9][0-9]*")

#: How long one `gh` call has to answer, in seconds.
TIMEOUT = 120


class Job(NamedTuple):
    """What the decision reads of one job: its id, its name as the listing
    gives it, its conclusion (empty while it runs), how many steps it ran,
    and the messages of its check run's annotations."""

    id: int
    name: str
    conclusion: str
    steps: int
    annotations: tuple[str, ...] = ()


class Run(NamedTuple):
    """What the decision reads of the run: the workflow's name, the event,
    the head branch, the conclusion, the attempt that completed, the run's
    latest attempt now, and whether its head is this repository's."""

    workflow: str
    event: str
    branch: str
    conclusion: str
    attempt: int
    latest: int
    own: bool


class Decision(NamedTuple):
    """Whether to re-run the failed jobs, why, and the dropped jobs."""

    rerun: bool
    why: str
    dropped: tuple[str, ...] = ()


class ApiError(Exception):
    """A GitHub API call failed or answered with something unreadable."""


def bare(name: str) -> str:
    """A job's name as ci.yml gives it, without a caller's ``CI / ``."""
    caller = _CALLER.match(name)
    return name[caller.end():] if caller else name


def is_dropped(job: Job) -> bool:
    """A job GitHub dropped before it ran: cancelled, no step run, and the
    annotation that says no runner took it."""
    return job.conclusion == "cancelled" and job.steps == 0 and DROPPED in job.annotations


def decide(run: Run, jobs: Sequence[Job]) -> Decision:
    """Whether the run's failed jobs are re-run, and why."""
    if (run.workflow, run.event) not in QUALIFYING:
        return Decision(False, f"a {run.event} run of {run.workflow} is not re-run here")
    if run.branch != BRANCH or not run.own:
        return Decision(False, f"the run is not on {BRANCH} of this repository")
    if run.conclusion != "failure":
        return Decision(False, f"the run concluded {run.conclusion or 'nothing'}, not failure")
    if run.attempt != run.latest:
        return Decision(False, (
            f"attempt {run.attempt} completed, and the run is at attempt {run.latest} now"
        ))
    if run.attempt >= LAST_ATTEMPT:
        return Decision(False, (
            f"attempt {run.attempt} is the last this workflow re-runs to: a run is re-run"
            f" at most {LAST_ATTEMPT - 1} times"
        ))
    if not any(CELL.fullmatch(bare(job.name)) and job.conclusion != "skipped" for job in jobs):
        return Decision(False, "the full test matrix did not run in this attempt")
    dropped = tuple(sorted(job.name for job in jobs if is_dropped(job)))
    other = sorted(
        f"{job.name} ({job.conclusion or 'no conclusion'})"
        for job in jobs
        if job.conclusion not in _FINE
        and not is_dropped(job)
        and not (bare(job.name) == GATE and job.conclusion == "failure")
    )
    if other:
        return Decision(False, (
            f"jobs did not succeed for reasons of their own: {', '.join(other)}"
        ), dropped)
    if not dropped:
        return Decision(False, "no job was dropped unrun, so nothing here is GitHub's to run again")
    return Decision(True, (
        f"every job that did not succeed in attempt {run.attempt} was dropped unrun,"
        f" or is {GATE} failing on it: {', '.join(dropped)}"
    ), dropped)


# ---------------------------------------------------------------------------
# Reading the run from GitHub, and asking for the re-run
# ---------------------------------------------------------------------------


def _number(value: object, what: str) -> int:
    text = str(value)
    if isinstance(value, bool) or not _NUMBER.fullmatch(text):
        raise ApiError(f"{what} {value!r} is not a positive number")
    return int(text)


def _text(value: object) -> str:
    return value if isinstance(value, str) else ""


def run_of(payload: Mapping[str, Any], repository: str, latest: int) -> Run:
    """The run a ``workflow_run`` event's payload describes."""
    run = payload.get("workflow_run")
    if not isinstance(run, dict):
        raise ApiError("the event holds no workflow_run")
    head = run.get("head_repository")
    head_name = head.get("full_name") if isinstance(head, dict) else None
    return Run(
        workflow=_text(run.get("name")),
        event=_text(run.get("event")),
        branch=_text(run.get("head_branch")),
        conclusion=_text(run.get("conclusion")),
        attempt=_number(run.get("run_attempt"), "the run's attempt"),
        latest=latest,
        own=head_name == repository,
    )


def parse_job(data: object) -> tuple[int, str, str, int]:
    """A job of the API's listing as (id, name, conclusion, steps), or
    ApiError."""
    if not isinstance(data, dict) or not isinstance(data.get("name"), str):
        raise ApiError(f"a job in the listing has no name: {data!r:.200}")
    conclusion = data.get("conclusion")
    steps = data.get("steps")
    if not isinstance(conclusion, (str, type(None))) or not isinstance(steps, (list, type(None))):
        raise ApiError(f"a job in the listing has no readable conclusion or steps: {data!r:.200}")
    return _number(data.get("id"), "a job's id"), data["name"], conclusion or "", len(steps or [])


def parse_annotations(lines: str) -> tuple[str, ...]:
    """The messages of a check run's annotations, one JSON object a line."""
    messages = []
    for line in lines.splitlines():
        if not line.strip():
            continue
        try:
            item = json.loads(line)
        except ValueError as exc:
            raise ApiError(f"an annotation is not JSON ({exc})") from None
        if isinstance(item, dict) and isinstance(item.get("message"), str):
            messages.append(item["message"])
    return tuple(messages)


def read_jobs(
    rows: Sequence[object], annotations_of: Callable[[int], tuple[str, ...]],
) -> list[Job]:
    """The listing's jobs, with the annotations of each job that could have
    been dropped (cancelled, no steps); no other job's are fetched."""
    jobs = []
    for row in rows:
        job_id, name, conclusion, steps = parse_job(row)
        notes = annotations_of(job_id) if conclusion == "cancelled" and steps == 0 else ()
        jobs.append(Job(job_id, name, conclusion, steps, notes))
    return jobs


def gh(*args: str) -> str:
    """`gh api` with these arguments, its output, or ApiError.  The arguments
    go to the process as a list, through no shell."""
    command = ["gh", "api", *args]
    try:
        result = subprocess.run(
            command, capture_output=True, text=True, encoding="utf-8", check=False, timeout=TIMEOUT,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise ApiError(f"`{' '.join(command)}` did not run: {exc}") from None
    if result.returncode != 0:
        raise ApiError(f"`{' '.join(command)}` failed: {result.stderr.strip() or result.returncode}")
    return result.stdout


def _lines(text: str) -> list[object]:
    try:
        return [json.loads(line) for line in text.splitlines() if line.strip()]
    except ValueError as exc:
        raise ApiError(f"the listing is not JSON ({exc})") from None


def say(prefix: str, text: str) -> None:
    """Print one line: *text* holds what GitHub's API said, so a line
    break in it could start a workflow command of its own; it is folded
    onto the line *prefix* begins."""
    print(prefix + re.sub(r"[\r\n]+", " ", text))


def main(api: Callable[..., str] = gh) -> int:
    env = os.environ
    repository = env.get("GITHUB_REPOSITORY", "")
    try:
        with open(env.get("GITHUB_EVENT_PATH", ""), encoding="utf-8") as handle:
            payload = json.load(handle)
        workflow_run = payload.get("workflow_run") if isinstance(payload, dict) else None
        if not isinstance(workflow_run, dict):
            raise ApiError("the event holds no workflow_run")
        run_id = _number(workflow_run.get("id"), "the run's id")
        attempt = _number(workflow_run.get("run_attempt"), "the run's attempt")
        base = f"repos/{repository}/actions/runs/{run_id}"
        latest = _number(api(base, "--jq", ".run_attempt").strip(), "the run's latest attempt")
        run = run_of(payload, repository, latest)
        rows = _lines(api("--paginate", f"{base}/attempts/{attempt}/jobs?per_page=100", "--jq", ".jobs[]"))
        jobs = read_jobs(rows, lambda job_id: parse_annotations(
            api("--paginate", f"repos/{repository}/check-runs/{job_id}/annotations", "--jq", ".[]")
        ))
    except (OSError, ValueError, ApiError) as exc:
        say("::error::the run cannot be read, so it is left alone: ", str(exc))
        return 1
    decision = decide(run, jobs)
    if not decision.rerun:
        say("Left alone: ", decision.why)
        return 0
    say(f"Re-running the failed jobs of attempt {run.attempt}: ", decision.why)
    try:
        api("--method", "POST", f"{base}/rerun-failed-jobs")
    except ApiError as exc:
        say("::error::the re-run was not started: ", str(exc))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
