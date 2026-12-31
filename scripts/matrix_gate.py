#!/usr/bin/env python
"""The matrix gate: whether the full test matrix ran where it had to, and passed.

ci.yml's ``matrix-gate`` job runs on every run once the ``plan`` job and the
full matrix, the ``test`` and ``test-macos`` jobs, are done, whatever their outcome, and is the required check
that makes the full OS x Python matrix mandatory on a pull request that
raises ``[project].version`` and absent from every other: the matrix's own
cells are not required checks, since they report nothing on a pull request
that keeps the version.  The job hands this script five values:

- ``PLAN_RESULT``: the plan job's result, ``needs.plan.result``;
- ``RELEASE``: the plan job's answer to "does this change raise the
  version?", ``true`` or ``false``, and empty on the nightly run, where the
  step that answers does not run;
- ``TEST_RESULT`` and ``MACOS_RESULT``: the results of the matrix's two jobs,
  ``needs.test.result`` and ``needs.test-macos.result``, which
  :func:`one_result` reads as one matrix's;
- ``PROVED``: the run the plan job says tested this commit's files, or empty.

The gate passes when the plan succeeded and either every cell of the matrix
passed, or the version stays (``RELEASE`` is ``false``) and the matrix was
skipped, or the version rises, the matrix was skipped because the plan named
a run that proves it (``PROVED``), and the gate finds such a run itself (the
last section below).  Anything else fails it: a plan that failed (its matrix is skipped
for that reason, not because the version stays, and the shard jobs that
need it are skipped too), a cell that failed or was cancelled, a matrix
skipped on a change that raises the version, and any value the gate cannot
read.

The matrix's result alone does not say every cell passed (#1659).  It is
the aggregate GitHub computes over the cells that ran in the current attempt
of the run, so where one of two failed cells is re-run on its own and
passes, the new attempt's result reads ``success`` while the other cell is
still failed.  So wherever the matrix ran, the gate also lists the run's
jobs in this attempt (``job_listing`` in scripts/run_jobs.py, with the job's
``GH_TOKEN``), and passes only when that listing holds
as many cells as the matrix runs, ``MATRIX_CELLS`` (the two jobs' ``cells``
outputs, each its ``strategy.job-total``, as ``28+24``), and every one of them, the
advisory cells apart, concluded ``success``.  Each image and Python version
runs in parts, each part a cell whose name says which it is and of how many,
``test (<os>, <python>, part K/N)``, and the listing must hold parts 1 to N
of each, once each.  A re-run attempt lists every
job of the run: the ones it ran again, and a copy of each other job with the
conclusion it had (tests/fixtures/matrix_gate/ holds the two attempts of a
run whose second re-ran its one failed cell).  A listing the gate cannot
read whole after the reader's tries, which end within 1,920 seconds of the
360 minutes GitHub gives a job that sets no limit, a run id, attempt or size it cannot read, and a listing that holds
another number of cells each fail it.

The blocking cells whose conclusion is ``failure`` go to the step's
``failed`` output, a JSON list written only when it is not empty, which
``matrix-issue`` names in the issue it files.

A cell GitHub dropped before any runner took it is ``cancelled`` with no
step run (:func:`never_started`), and the matrix's result then reads
``abandoned`` (the nights of 7 and 8 December 2026, #1958).  It fails the
gate, since the cell never ran, and the gate says so in those words: it
names the cell as one that never started, and never as one that failed, as
no test ran in it.  ``matrix-rerun.yml`` re-runs the failed jobs of such an
attempt while its number is below :data:`LAST_ATTEMPT`; from that attempt,
which it leaves as it ends, the gate writes the cells that never started to
the step's ``dropped`` output, a JSON list written only when it is not
empty, so ``matrix-issue`` files the night that stayed red.  A listing
whose jobs carry no steps names no cell as never started.

The nightly run is a run of ``nightly-matrix.yml``, which calls ci.yml, and
a call's run lists every job of the called workflow under the calling job's
name: ``CI / test (ubuntu-24.04, 3.11, part 1/4)``.  The gate reads a cell's name
through that prefix, so the nightly run's listing holds the cells a push
run's does, and names them as ci.yml does.  On the nightly run the listing
also holds the ``watch`` job's cells, ``watch (<os>, <python>, part K/N)``, on the
floating ``-latest`` labels and the newest image no cell of the matrix
runs.  They are advisory and no cell of the full matrix: the verdict reads
none of them, and the ones whose conclusion is ``failure`` go to the
step's ``watched`` output, a JSON list written only when it is not empty,
which ``matrix-issue`` files too.

The push of a release merge does not run the matrix again when the release
pull request's own run tested the same files.  :func:`prove` says whether
there is such a run, and is the one place that does.  The plan job asks it
(``matrix_gate.py --find-proof``) to decide whether the matrix runs, and the
gate asks it again before it passes without cells of its own: the plan's
answer says only that the matrix was told to stand down, never that it
passed.  For the pushed commit C, a proving run is

1. a run of ci.yml in this repository, whose head is this repository's and
   no fork's;
2. of the event ``pull_request``, concluded ``success``, whose job listing
   holds the :data:`FULL_CELLS` cells of the full matrix and passes
   :func:`judge`, the function that judges the gate's own run;
3. on a head commit H with the git tree of C;
4. where C's first parent, the ``main`` the merge went into, is an ancestor
   of H;
5. whose pull request, and every other one GitHub lists at H, is into
   :data:`BASE`;
6. created before C was committed;
7. each of whose blocking cells finished no more than :data:`PROOF_HOURS`
   hours before the push run's attempt started.

A cell of a pull request's run checks out GitHub's merge of H into the base
as the base stood when the run was created, and every attempt of the run
checks out that same commit.  By 5 the base is ``main``, which only moves
forward, and by 6 the run was created before ``main`` could hold C, so that
base is C's first parent or an ancestor of it, and by 4 an ancestor of H.  A
merge of H with its own ancestor has H's tree, which by 3 is C's.  The tree
holds ci.yml, so the run used C's own, whose cells run every cell of every
class-instrument matrix.

The same files are not the same tests for ever: a cell installs the newest
release of each runtime dependency, and 7 bounds what can have changed since.
It reads the cells' own times, since a re-run attempt lists a cell that
passed in an earlier one with the time it passed there.  5 is read from the
pull requests at H, because GitHub empties a run's own list of them once the
pull request is merged.  6 reads the run's ``created_at`` from the listing of
runs, where a re-run leaves it as it was and moves ``run_started_at``, and C's
committer date.

For a merge commit H is C's second parent.  A squash has none, so each of the
last :data:`PAGE` x :data:`RUN_PAGES` successful pull-request runs is a
candidate.  Where nothing proves C, or a read fails, there is no proof: the
plan then names no run and the matrix runs, and the gate fails.
"""

from __future__ import annotations

import json
import os
import re
import sys
from collections.abc import Callable, Iterator, Sequence
from datetime import UTC, datetime, timedelta
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))

from run_jobs import PAGE, ApiError, Job, Reads, job_listing, number, say

_RESULTS = frozenset({"success", "failure", "cancelled", "skipped", "abandoned"})
_RELEASES = frozenset({"true", "false", ""})

#: The matrix's results under which it ran, so its listing has cells to read.
#: ``abandoned`` is the result of a matrix GitHub dropped a cell of.
_RAN = frozenset({"success", "failure", "cancelled", "abandoned"})

#: The first attempt ``matrix-rerun.yml`` does not re-run: scripts/matrix_rerun.py's
#: ``LAST_ATTEMPT``, which tests/test_matrix_gate.py holds this equal to.
LAST_ATTEMPT = 3

#: A cell of the full matrix as ci.yml names it: the ``test`` and
#: ``test-macos`` jobs' name, ``test (<os>, <python>, part K/N)``.  A shard of a pull request's suite,
#: ``test (<os>, 3.12, shard K/N)``, is no cell.
CELL = re.compile(r"test \([^,()]+, [^,()]+, part [1-9][0-9]*/[1-9][0-9]*\)")

#: A cell of the watched images as ci.yml names it: the ``watch`` job's
#: name, ``watch (<os>, <python>, part K/N)``, on the nightly run alone.
WATCHED = re.compile(r"watch \([^,()]+, [^,()]+, part [1-9][0-9]*/[1-9][0-9]*\)")

#: The part a cell's name ends with.
_PART = re.compile(r", part ([1-9][0-9]*)/([1-9][0-9]*)\)")

#: The calling job's name before a job's own, as a call's run lists the
#: called workflow's jobs: ``CI / ``.  A part's or shard's ``K/N`` has no space
#: around its slash, so no name ci.yml gives a job holds one.
_CALLER = re.compile(r"[^/]+ / ")

#: The image and Python version whose every part is allowed to fail: the
#: matrix's ``advisory`` entries, which ci.yml runs with ``continue-on-error``
#: (README § Supported platforms).  Each is a cell's name without its part.
ADVISORY = frozenset({"test (ubuntu-24.04-arm, 3.12)"})

#: A run's id, its attempt's number and the matrix's size, as Actions writes
#: them: a positive decimal number.
_NUMBER = re.compile(r"[1-9][0-9]*")


#: How many cells the full matrix runs.  A run whose matrix stood down states
#: no size of its own, so the listing of the run that proves it is held to
#: this one, which tests/test_matrix_gate.py holds equal to ci.yml's matrices.
FULL_CELLS = 52

#: The workflow whose runs can prove a commit, by its file and its path.
WORKFLOW = "ci.yml"
WORKFLOW_PATH = f".github/workflows/{WORKFLOW}"

#: A proof is refused when its oldest blocking cell finished more than this many
#: hours before the push run's current attempt started.  A cell tests the
#: dependency releases it installed when it ran, and none made since.
PROOF_HOURS = 24

#: The branch a proving run's pull request goes into.
BASE = "main"

#: How many pages of pull-request runs are read for a commit with no second
#: parent.
RUN_PAGES = 5

#: A commit's or a tree's full name.
_SHA = re.compile(r"[0-9a-f]{40}")


class Verdict(NamedTuple):
    """The gate's answer, why, the blocking cells that failed, the watched
    cells that failed, which the answer does not read, and the blocking
    cells that never started."""

    passed: bool
    why: str
    failed: tuple[str, ...]
    watched: tuple[str, ...] = ()
    dropped: tuple[str, ...] = ()


class Proof(NamedTuple):
    """The run that tested a commit's files with every cell of the full
    matrix green, or None, and why."""

    run: int | None
    why: str


class Commit(NamedTuple):
    """A commit's tree, its parents and when it was committed."""

    tree: str
    parents: tuple[str, ...]
    committed: datetime


class Candidate(NamedTuple):
    """A workflow run as the REST API lists it, its fields after the first
    three `None` where the listing gives none."""

    id: int
    attempt: int
    created: datetime
    path: str | None
    event: str | None
    conclusion: str | None
    repository: str | None
    head: str | None
    tree: str | None


class ListingError(Exception):
    """The run's job listing could not be read."""


def one_result(*results: str) -> str:
    """The full matrix's result, from the results of the jobs it is split
    into: theirs where they agree, and otherwise the worst of them, so the
    matrix passes, or is skipped, only where every job does.  A result
    `decide` cannot read stays one, and a job skipped beside one that passed
    makes one, since the jobs run on the same condition."""
    for result in results:
        if result not in _RESULTS:
            return result
    if len(set(results)) == 1:
        return results[0]
    for worst in ("failure", "cancelled", "abandoned"):
        if worst in results:
            return worst
    return "success beside skipped"


def decide(plan: str, release: str, matrix: str) -> tuple[bool, str]:
    """Whether the gate passes, and why, from the plan job's result, its
    release answer and the matrix's result."""
    if plan not in _RESULTS:
        return False, f"the plan job's result {plan!r} is not one the gate can read"
    if release not in _RELEASES:
        return False, f"the plan job's release answer {release!r} is not true or false"
    if matrix not in _RESULTS:
        return False, f"the matrix's result {matrix!r} is not one the gate can read"
    if plan != "success":
        return False, (
            f"the plan job's result is {plan}, so whether the full matrix must"
            " run is not known"
        )
    if matrix == "success":
        return True, "the full test matrix ran and every cell passed"
    if matrix == "abandoned":
        return False, (
            "the full test matrix's result is abandoned: GitHub gave up on a cell"
            " before it ran"
        )
    if matrix == "skipped":
        if release == "false":
            return True, "the change keeps [project].version, so the full test matrix does not run"
        if release == "true":
            return False, "the change raises [project].version and the full test matrix was skipped"
        return False, "the full test matrix was skipped and the plan job gave no release answer"
    return False, f"the full test matrix concluded {matrix}"


def matrix_size(text: str) -> int:
    """The number of cells the matrix runs, the sum of its jobs' `cells`
    outputs as ci.yml writes them, `28+24`, or ListingError."""
    sizes = text.split("+")
    if not all(_NUMBER.fullmatch(size) for size in sizes):
        raise ListingError(
            f"the matrix's size {text!r}, its jobs' `cells` outputs, is not a number of cells"
        )
    return sum(map(int, sizes))


def list_run_jobs(run_id: str, attempt: str, reads: Reads | None = None) -> list[Job]:
    """The jobs of this repository's run `run_id`, in its attempt `attempt`,
    or ListingError."""
    if not _NUMBER.fullmatch(run_id):
        raise ListingError(f"GITHUB_RUN_ID {run_id!r} is not a run's id")
    if not _NUMBER.fullmatch(attempt):
        raise ListingError(f"GITHUB_RUN_ATTEMPT {attempt!r} is not an attempt's number")
    repository = os.environ.get("GITHUB_REPOSITORY", "")
    try:
        return job_listing(reads or Reads(), f"repos/{repository}/actions/runs/{run_id}/attempts/{attempt}")
    except ApiError as exc:
        raise ListingError(str(exc)) from None


def bare(name: str) -> str:
    """A job's name as ci.yml gives it: the listing's name without the
    calling job's, which a run of the nightly workflow puts before it."""
    caller = _CALLER.match(name)
    return name[caller.end():] if caller else name


def cells_of(jobs: Sequence[Job]) -> list[Job]:
    """The cells of the full matrix in a listing, the advisory ones too,
    each under the name ci.yml gives it."""
    return [job._replace(name=bare(job.name)) for job in jobs if CELL.fullmatch(bare(job.name))]


def watched_cells(jobs: Sequence[Job]) -> list[Job]:
    """The watched images' cells in a listing, each under the name ci.yml
    gives it."""
    return [job._replace(name=bare(job.name)) for job in jobs if WATCHED.fullmatch(bare(job.name))]


def failed_watched(jobs: Sequence[Job]) -> tuple[str, ...]:
    """The watched cells in a listing whose conclusion is `failure`."""
    return tuple(sorted(job.name for job in watched_cells(jobs) if job.conclusion == "failure"))


def whole(name: str) -> str:
    """A cell's name without its part: the image and Python version it runs
    a part of the suite on."""
    return _PART.sub(")", name)


def part_faults(cells: Sequence[Job]) -> tuple[str, ...]:
    """The images and Python versions a listing does not hold parts 1 to N
    of, once each, and the parts it does hold.  The number of cells alone
    would let one part listed twice stand in for another."""
    parts: dict[str, list[tuple[int, int]]] = {}
    for job in cells:
        for part, count in _PART.findall(job.name):
            parts.setdefault(whole(job.name), []).append((int(count), int(part)))
    return tuple(
        f"{name} has parts {', '.join(f'{part}/{count}' for count, part in sorted(held))}"
        for name, held in sorted(parts.items())
        if sorted(held) != [(held[0][0], part) for part in range(1, held[0][0] + 1)]
    )


def blocking_cells(jobs: Sequence[Job]) -> list[Job]:
    """The cells of the full matrix in a listing, the advisory ones apart."""
    return [job for job in cells_of(jobs) if whole(job.name) not in ADVISORY]


def failed_cells(jobs: Sequence[Job]) -> tuple[str, ...]:
    """The blocking cells in a listing whose conclusion is `failure`."""
    return tuple(sorted(job.name for job in blocking_cells(jobs) if job.conclusion == "failure"))


def is_unstarted(job: Job) -> bool:
    """A job that never started: cancelled with no step run, as GitHub
    leaves one it dropped before any runner took it.  A listing that does
    not give the job's steps does not say."""
    return job.conclusion == "cancelled" and job.steps == 0


def never_started(jobs: Sequence[Job]) -> tuple[str, ...]:
    """The blocking cells in a listing that never started."""
    return tuple(sorted(job.name for job in blocking_cells(jobs) if is_unstarted(job)))


def judge(jobs: Sequence[Job], size: int) -> Verdict:
    """Whether a listing holds the `size` cells the matrix runs, and every
    blocking one of them concluded `success`, with no part of an image and
    Python version missing or listed twice."""
    cells = cells_of(jobs)
    faults = part_faults(cells)
    blocking = blocking_cells(jobs)
    failed = failed_cells(jobs)
    unstarted = never_started(jobs)
    if not cells:
        return Verdict(False, (
            f"the run's job listing has no cell of the full test matrix, which runs {size}"
        ), failed)
    if len(cells) != size or faults:
        # A cell that never started is still handed on: a listing short of
        # a cell on the last attempt must not lose the one matrix-issue files.
        why = (
            f"the run's job listing has {len(cells)} cells of the full test matrix, and"
            f" the matrix runs {size}"
        )
        if faults:
            why += f"; not every part is listed once: {', '.join(faults)}"
        if unstarted:
            why += (
                f"; of those, these never started in this attempt: {', '.join(unstarted)}"
                " (cancelled before any step ran, so no test ran in them)"
            )
        return Verdict(False, why, failed, dropped=unstarted)
    short = sorted(
        f"{job.name} {job.conclusion or f'{job.status}, with no conclusion'}"
        for job in blocking if job.conclusion != "success" and job.name not in unstarted
    )
    reasons = []
    if unstarted:
        reasons.append(
            "cells of the full test matrix that never started in this attempt:"
            f" {', '.join(unstarted)} (cancelled before any step ran, so no test"
            " ran in them)"
        )
    if short:
        reasons.append(
            "cells of the full test matrix that did not pass in this attempt:"
            f" {', '.join(short)}"
        )
    if reasons:
        return Verdict(False, f"the run's job listing has {'; and '.join(reasons)}", failed,
                       dropped=unstarted)
    if not blocking:
        return Verdict(False, "the run's job listing has no blocking cell of the full test matrix", failed)
    return Verdict(True, (
        "the full test matrix ran and every blocking cell passed in this attempt"
        f" of the run: {len(blocking)} cells, the advisory ones apart"
    ), failed)


# ---------------------------------------------------------------------------
# The run that tested the same files
# ---------------------------------------------------------------------------


def _json(text: str) -> object:
    try:
        return json.loads(text)
    except ValueError as exc:
        raise ApiError(f"the body is not JSON ({exc}): {text[:200]!r}") from None


def _sha(value: object, what: str) -> str:
    if not isinstance(value, str) or not _SHA.fullmatch(value):
        raise ApiError(f"{what} {value!r} is not a full SHA")
    return value


def parse_commit(text: str) -> Commit:
    """A commit's tree, parents and committer date, or ApiError."""
    data = _json(text)
    if not isinstance(data, dict) or not isinstance(data.get("parents"), list):
        raise ApiError(f"the commit has no list of parents: {text[:200]!r}")
    return Commit(
        _sha(data.get("tree"), "the commit's tree"),
        tuple(_sha(parent, "a parent") for parent in data["parents"]),
        _time(data.get("committed"), "the commit's committer date"),
    )


def parse_candidates(text: str) -> list[Candidate]:
    """A page of workflow runs, or ApiError."""
    data = _json(text)
    if not isinstance(data, list) or not all(isinstance(run, dict) for run in data):
        raise ApiError(f"the runs are not a list: {text[:200]!r}")
    return [
        Candidate(
            number(run.get("id"), "a run's id"), number(run.get("run_attempt"), "a run's attempt"),
            _time(run.get("created"), "a run's creation"),
            *(run.get(key) for key in ("path", "event", "conclusion", "repository", "head", "tree")),
        )
        for run in data
    ]


def _time(value: object, what: str) -> datetime:
    """A time as GitHub writes it, `2026-12-29T09:09:30Z`, or ApiError."""
    try:
        return datetime.strptime(str(value), "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=UTC)
    except ValueError:
        raise ApiError(f"{what} {value!r} is not a time") from None


def parse_bases(text: str) -> list[tuple[str, str]]:
    """The head and the base branch of each pull request listed, or ApiError."""
    data = _json(text)
    if not isinstance(data, list) or not all(isinstance(pull, dict) for pull in data):
        raise ApiError(f"the pull requests are not a list: {text[:200]!r}")
    if not all(isinstance(pull.get("base"), str) for pull in data):
        raise ApiError(f"a pull request has no base: {text[:200]!r}")
    return [(_sha(pull.get("head"), "a pull request's head"), pull["base"]) for pull in data]


def candidates(reads: Reads, repository: str, commit: Commit) -> Iterator[Candidate]:
    """The runs that may have tested the commit's files, by what a listing of
    runs says of each.  What the request asks GitHub to filter by is checked
    here again."""
    head = commit.parents[1] if len(commit.parents) == 2 else None
    query = f"event=pull_request&status=success&per_page={PAGE}" + (f"&head_sha={head}" if head else "")
    for page in range(1, 2 if head else RUN_PAGES + 1):
        runs = reads.read(
            parse_candidates, f"repos/{repository}/actions/workflows/{WORKFLOW}/runs?{query}&page={page}",
            "--jq", "[.workflow_runs[] | {id, run_attempt, path, event, conclusion,"
            " repository: .head_repository.full_name, head: .head_sha, tree: .head_commit.tree_id,"
            " created: .created_at}]",
        )
        for run in runs:
            if (
                run.path == WORKFLOW_PATH
                and run.repository == repository
                and run.event == "pull_request"
                and run.conclusion == "success"
                and run.tree == commit.tree
                and head in (None, run.head)
            ):
                yield run
        if len(runs) < PAGE:
            return


def prove(repository: str, sha: str, push_run: str, attempt: str, reads: Reads | None = None) -> Proof:
    """The pull request's run that tested the files of the commit `sha` with
    every cell of the full matrix green, or no run: the module's docstring
    says what each check is for.  `push_run` and `attempt` are the push run
    that a proof would excuse from the matrix."""
    reads = reads or Reads()
    turned_down = []
    try:
        commit = reads.read(
            parse_commit, f"repos/{repository}/git/commits/{_sha(sha, 'the commit')}",
            "--jq", "{tree: .tree.sha, parents: [.parents[].sha], committed: .committer.date}",
        )
        if len(commit.parents) not in (1, 2):
            return Proof(None, f"{sha} has {len(commit.parents)} parents, so it is no merge of a pull request")
        base = commit.parents[0]
        started = reads.read(
            lambda text: _time(text.strip(), "the push run's start"),
            f"repos/{repository}/actions/runs/{number(push_run, 'the push run')}"
            f"/attempts/{number(attempt, 'its attempt')}", "--jq", ".run_started_at",
        )
        for run in candidates(reads, repository, commit):
            head = _sha(run.head, "a run's head")
            fork_point = reads.read(
                lambda text: _sha(text.strip(), "the merge base"),
                f"repos/{repository}/compare/{base}...{head}?per_page=1", "--jq", ".merge_base_commit.sha",
            )
            if fork_point != base:
                turned_down.append(f"run {run.id}'s head {head} does not hold {base}, which {sha} was merged into")
                continue
            pulls = reads.read(
                parse_bases, f"repos/{repository}/commits/{head}/pulls?per_page={PAGE}",
                "--jq", "[.[] | {head: .head.sha, base: .base.ref}]",
            )
            into = sorted({branch for tip, branch in pulls if tip == head})
            if into != [BASE]:
                turned_down.append(
                    f"run {run.id}'s head {head} is the head of"
                    f" {'a pull request into ' + ', '.join(into) if into else 'no pull request'}, not of one into {BASE}"
                )
                continue
            if run.created >= commit.committed:
                turned_down.append(
                    f"run {run.id} was created at {run.created:%Y-%m-%d %H:%M:%S} UTC, not before {sha} was"
                    f" committed at {commit.committed:%Y-%m-%d %H:%M:%S} UTC, so it may have tested a later {BASE}"
                )
                continue
            jobs = job_listing(reads, f"repos/{repository}/actions/runs/{run.id}/attempts/{run.attempt}")
            verdict = judge(jobs, FULL_CELLS)
            if not verdict.passed:
                turned_down.append(f"run {run.id}: {verdict.why}")
                continue
            oldest = min(_time(job.completed, f"the end of {job.name}") for job in blocking_cells(jobs))
            if started - oldest > timedelta(hours=PROOF_HOURS):
                turned_down.append(
                    f"run {run.id} has a cell that finished at {oldest:%Y-%m-%d %H:%M} UTC, more than"
                    f" {PROOF_HOURS} hours before this run started at {started:%Y-%m-%d %H:%M} UTC"
                )
                continue
            return Proof(run.id, (
                f"run {run.id}, attempt {run.attempt}, of the pull request at {head} tested the"
                f" files of {sha} (tree {commit.tree}), and {verdict.why}"
            ))
    except ApiError as exc:
        return Proof(None, f"whether a run tested the files of {sha} is not known: {exc}")
    return Proof(None, "; ".join([
        f"no pull request's run tested the files of {sha} (tree {commit.tree}) with every cell green", *turned_down,
    ]))


def gate(
    plan: str, release: str, matrix: str, size: str, listing: Callable[[], Sequence[Job]],
    proof: Callable[[], Proof] | None = None,
) -> Verdict:
    """`decide`'s verdict and, wherever the matrix ran, the listing's too:
    the gate passes only when both do.  `size` is the matrix's size as its
    jobs state it, and it and `listing` are read only there, as are
    the watched cells that failed, which the verdict does not read.  Where the
    plan told the matrix of a version-raising change to stand down, `proof`
    looks for the run that tested the same files, and its answer is the
    verdict."""
    if proof is not None and (plan, release, matrix) == ("success", "true", "skipped"):
        found = proof()
        return Verdict(found.run is not None, (
            f"the change raises [project].version and the full test matrix stood down: {found.why}"
        ), ())
    passed, why = decide(plan, release, matrix)
    if plan != "success" or matrix not in _RAN:
        return Verdict(passed, why, ())
    try:
        jobs = listing()
    except ListingError as exc:
        if passed:
            why = (
                f"the run's job listing cannot be read, so whether every cell of the"
                f" full test matrix passed is not known: {exc}"
            )
        return Verdict(False, why, ())
    watched = failed_watched(jobs)
    try:
        listed = judge(jobs, matrix_size(size))
    except ListingError as exc:
        listed = Verdict(False, (
            f"whether the run's job listing holds every cell of the full test matrix"
            f" is not known: {exc}"
        ), failed_cells(jobs), dropped=never_started(jobs))
    if not passed:
        # The listing says which cells, where it can: a matrix GitHub
        # abandoned is read from it as cells that never started.
        if listed.dropped:
            why = f"{why}; {listed.why}"
        return Verdict(False, why, listed.failed, watched, listed.dropped)
    return listed._replace(watched=watched)


def _prove_this_run() -> Proof:
    """`prove`, of the push run this is a job of, for the plan and the gate."""
    env = os.environ
    return prove(*(env.get(f"GITHUB_{name}", "") for name in ("REPOSITORY", "SHA", "RUN_ID", "RUN_ATTEMPT")))


def find_proof() -> int:
    """The plan job's question: name the run that proves the pushed commit in
    the step's `proved` output, or write nothing, and the matrix runs."""
    found = _prove_this_run()
    if found.run is None:
        say("The full test matrix runs: ", found.why)
        return 0
    say("The full test matrix does not run again: ", found.why)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as handle:
        handle.write(f"proved={found.run}\n")
    return 0


def main(list_jobs: Callable[[str, str], Sequence[Job]] | None = None) -> int:
    env = os.environ
    read = list_run_jobs if list_jobs is None else list_jobs
    verdict = gate(
        env.get("PLAN_RESULT", "<unset>"),
        env.get("RELEASE", "<unset>"),
        one_result(env.get("TEST_RESULT", "<unset>"), env.get("MACOS_RESULT", "<unset>")),
        env.get("MATRIX_CELLS", ""),
        lambda: read(env.get("GITHUB_RUN_ID", ""), env.get("GITHUB_RUN_ATTEMPT", "")),
        _prove_this_run if env.get("PROVED") else None,
    )
    # The cells that never started go on only from the attempt
    # matrix-rerun.yml leaves as it ends; an earlier one it re-runs.
    attempt = env.get("GITHUB_RUN_ATTEMPT", "")
    final = bool(_NUMBER.fullmatch(attempt)) and int(attempt) >= LAST_ATTEMPT
    dropped = verdict.dropped if final else ()
    output = env.get("GITHUB_OUTPUT")
    if output and (verdict.failed or verdict.watched or dropped):
        with open(output, "a", encoding="utf-8") as handle:
            if verdict.failed:
                handle.write(f"failed={json.dumps(list(verdict.failed))}\n")
            if verdict.watched:
                handle.write(f"watched={json.dumps(list(verdict.watched))}\n")
            if dropped:
                handle.write(f"dropped={json.dumps(list(dropped))}\n")
    say("" if verdict.passed else "::error::", verdict.why)
    if verdict.watched:
        say("::warning::watched cells that failed, which block nothing: ", ", ".join(verdict.watched))
    return 0 if verdict.passed else 1


if __name__ == "__main__":
    sys.exit(find_proof() if sys.argv[1:] == ["--find-proof"] else main())
