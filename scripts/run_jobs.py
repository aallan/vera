#!/usr/bin/env python
"""How a run's job listing is read from GitHub, and every other read of a run.

This is the one place that says how a run's jobs are listed:
``matrix_gate.py``, ``matrix_rerun.py`` and ``scorecard.py`` call
:func:`job_listing`, and none asks GitHub for a listing itself (#2148).

GitHub ends a request at about ten seconds, and the time one page of a job
listing takes grows with the jobs on it and with the attempt's number.  The
seventh attempt of CI run 52488201741, 71 jobs, answered HTTP 502 to every
read of 100 jobs a page, which is what ``gh run view --json jobs`` asks for,
so matrix-gate could not pass a run whose every cell was green.  A listing is
read :data:`PAGE` jobs at a time, and is taken only when it is whole: as many
jobs as its ``total_count`` says, no job twice.  A listing that is not whole
is read again from its first page, as a failed read is.

GitHub's API also fails for reasons that pass.  Every read goes through
:class:`Reads`, which tries such a read again (:func:`passes` says which),
up to :data:`TRIES` times, :data:`WAIT` seconds apart.  A read that fails for
a reason that stays, or on its last try, is an :class:`ApiError`, and what
that means for the run is the caller's to say.

What sorts a failure is the status line `gh api --include` prints before an
answer's body (:func:`split`), never the text of the message, which GitHub's
answer writes.  A failure with no status line had no answer, and is taken to
pass.  That is the safe way for a read, which changes nothing on GitHub and
whose tries are bounded, and for a request that changes something, which
may have been carried out and must not be taken for refused.

No try of a read starts later than :data:`BUDGET` seconds after its
:class:`Reads` was made, and `gh` is stopped :data:`TIMEOUT` seconds after a
try starts, so a caller's last try has ended by :data:`LONGEST`,
1,920 seconds, whatever GitHub does.  That is a bound on the tries, not on
the waits: a wait begins only where it would end inside the budget, but the
machine may return from it late, and then no try follows it.
"""

from __future__ import annotations

import json
import re
import subprocess
import time
from collections.abc import Callable
from typing import Any, NamedTuple, TypeVar

#: How many jobs one page of a listing asks for.  Reads of run 52488201741's
#: listing on 30 December 2026, in seconds:
#:
#:     attempt   10 a page   20 a page    30 a page    40 a page
#:           7   2.0-2.1     3.3-3.9      4.8-5.3      6.3-6.9
#:           5               2.9-4.6      4.3
#:           3               2.4-3.1      4.4
#:           1               1.5-1.6      2.5-2.6
#:
#: At attempt 7, 50 took 9 seconds, 60 took 10, and 80 and 100 answered 502
#: after 10 on every read.  The slowest page of 20 took 4.6 seconds, which
#: leaves about five of the ten.  A page's time grows with its jobs, so the
#: same slow answer would take about 7 seconds at 30 a page and 9 at 40.  10 a
#: page would leave more, for eight requests where 20 makes four for the 71
#: jobs and 100 made one; a page that does run out of time is read again.
PAGE = 20

#: How long one `gh` call has to answer, in seconds.
TIMEOUT = 120

#: How many times one read is made before its failure stands.  On 29 December
#: 2026, 9 of 15 reads of the listings of attempts 2 and 3 of that run, at 100
#: a page, answered HTTP 502, up to four in a row.
TRIES = 8

#: The seconds between two tries of a read.  Each of those 502s took 10 or 11
#: seconds to come, and reads 20 seconds apart failed and succeeded by turns.
WAIT = 20

#: The seconds after a `Reads` was made in which a read may start, over all
#: its reads: a listing has many pages, and a run may have many reads beside
#: it, so the tries of one read do not bound them all.
BUDGET = 1800

#: The seconds after a `Reads` was made by which its last try has ended.
LONGEST = BUDGET + TIMEOUT

#: The line `gh api --include` begins an answer's headers with:
#: ``HTTP/2.0 502 Bad Gateway``.
_STATUS = re.compile(r"HTTP/[0-9.]+ ([1-5][0-9]{2})\b")

#: `gh`'s exit status when it has no token to send.
_NO_TOKEN = 4

#: A run's id and an attempt's number: a positive decimal number.
_NUMBER = re.compile(r"[1-9][0-9]*")

_T = TypeVar("_T")


class Job(NamedTuple):
    """One job of a listing: its name, status, conclusion (empty while it
    runs), how many steps it ran (``None`` where the listing does not say),
    its id, and when it started and ended as GitHub writes them, or empty."""

    name: str
    status: str
    conclusion: str
    steps: int | None = None
    id: int = 0
    started: str = ""
    completed: str = ""


class Page(NamedTuple):
    """One page of a listing: how many jobs the whole listing has, and the
    page's own."""

    total: int
    jobs: list[Job]


class ApiError(Exception):
    """A GitHub API call failed or answered with something unreadable.  Its
    status is the failed answer's, or None where no status line came."""

    def __init__(self, text: str, status: int | None = None) -> None:
        super().__init__(text)
        self.status = status


class NotSent(ApiError):
    """`gh` could not make the call: it did not start, or has no token."""


class Spent(ApiError):
    """A read failed on its last try, or the budget ended it."""


def passes(error: ApiError) -> bool:
    """Whether a failed call may succeed if it is made again.  A 5xx answer
    passes, and so does a 2xx one `gh` could not read; no other status does.
    A failure without a status passes (the call ran out of time, or its
    connection did not open or broke), unless `gh` never sent the call: the
    module's docstring says why that is the safe way.  A read that has had
    its tries has no more."""
    if isinstance(error, (NotSent, Spent)):
        return False
    return error.status is None or error.status // 100 in (2, 5)


def say(prefix: str, text: str) -> None:
    """Print one line: *text* holds what GitHub's API said, so a line
    break in it could start a workflow command of its own; it is folded
    onto the line *prefix* begins."""
    print(prefix + re.sub(r"[\r\n]+", " ", text), flush=True)


def pause(seconds: float) -> None:
    """Wait this long."""
    time.sleep(seconds)


def split(output: str) -> tuple[int | None, str]:
    """The status and the bodies in what `gh api --include` printed: for each
    page a status line, its headers, a blank line and the body.

    The status is the first that is not 2xx, or else the last.  No body can
    change it.  Each page before the failed one is there as the JSON `--jq`
    writes, which begins no line with a status line, and the failed page's
    own status line comes before its body."""
    status, bodies, in_headers = None, [], False
    for line in output.split("\n"):
        if in_headers:
            in_headers = line != ""
        elif found := _STATUS.match(line):
            in_headers = True
            if status is None or status // 100 == 2:
                status = int(found[1])
        else:
            bodies.append(line)
    return status, "\n".join(bodies)


def gh(*args: str) -> str:
    """`gh api` with these arguments, its answer's body, or ApiError.  The
    arguments go to the process as a list, through no shell."""
    shown = f"`gh api {' '.join(args)}`"
    try:
        # A byte that is no UTF-8 is replaced, so that it cannot hide the status.
        result = subprocess.run(
            ["gh", "api", "--include", *args], capture_output=True, text=True, encoding="utf-8",
            errors="replace", check=False, timeout=TIMEOUT,
        )
    except OSError as exc:
        raise NotSent(f"{shown} did not run: {exc}") from None
    except subprocess.SubprocessError as exc:
        raise ApiError(f"{shown} gave no answer: {exc}") from None
    if result.returncode == _NO_TOKEN:
        raise NotSent(f"{shown} was not sent: {result.stderr.strip()}")
    status, body = split(result.stdout)
    if result.returncode != 0:
        came = f" with HTTP {status}" if status else ""
        raise ApiError(f"{shown} failed{came}: {result.stderr.strip() or result.returncode}", status)
    return body


class Reads:
    """The reads of GitHub's API, each tried again while its failure passes.

    No try starts later than BUDGET seconds after this was made."""

    def __init__(
        self,
        api: Callable[..., str] = gh,
        sleep: Callable[[float], None] = pause,
        clock: Callable[[], float] = time.monotonic,
    ) -> None:
        self._api, self._sleep, self._clock = api, sleep, clock
        self._end = clock() + BUDGET

    def read(self, parse: Callable[[str], _T], *args: str) -> _T:
        """What *parse* makes of the answer to `gh api` with these arguments,
        or the ApiError of the last try.  An answer *parse* refuses is not the
        JSON asked for, which passes."""
        call = f"`gh api {' '.join(args)}`"

        def once() -> _T:
            answer = self._api(*args)
            try:
                return parse(answer)
            except ApiError as exc:
                raise ApiError(f"{call} answered, but {exc}") from None

        return self.again(once, call)

    def again(self, once: Callable[[], _T], what: str) -> _T:
        """What *once*, which reads *what*, gives, made again while its
        failure passes, or the ApiError of the last try."""
        error, tried = None, 0
        # Before every try, not the first alone: a wait can return late.
        while self._clock() <= self._end:
            try:
                return once()
            except ApiError as exc:
                if not passes(exc):
                    raise
                error, tried = exc, tried + 1
            if tried == TRIES or self._clock() + WAIT > self._end:
                break
            say(f"Read {tried} of at most {TRIES} failed, and is made again in {WAIT} seconds: ", str(error))
            self._sleep(WAIT)
        if error is None:
            raise Spent(f"the reads have taken {BUDGET} seconds, and {what} is still to make")
        raise Spent(f"{error} (read {tried} times)", error.status)


# ---------------------------------------------------------------------------
# A run's job listing
# ---------------------------------------------------------------------------


def number(value: object, what: str) -> int:
    """A positive decimal number, or ApiError."""
    text = str(value)
    if isinstance(value, bool) or not _NUMBER.fullmatch(text):
        raise ApiError(f"{what} {value!r} is not a positive number")
    return int(text)


def _job(data: object) -> Job:
    """A job as the REST API lists it, or ApiError.  A job still running has
    no conclusion, which reads as the empty string."""
    if not (
        isinstance(data, dict)
        and isinstance(data.get("name"), str)
        and isinstance(data.get("status"), str)
        and all(isinstance(data.get(key), (str, type(None))) for key in ("conclusion", "started_at", "completed_at"))
        and isinstance(data.get("steps"), (list, type(None)))
    ):
        raise ApiError(f"a job in the listing has no name, status and conclusion: {data!r:.200}")
    steps = data.get("steps")
    return Job(
        name=data["name"], status=data["status"], conclusion=data.get("conclusion") or "",
        steps=None if steps is None else len(steps), id=number(data.get("id"), "a job's id"),
        started=data.get("started_at") or "", completed=data.get("completed_at") or "",
    )


def parse_page(text: str) -> Page:
    """One page of a job listing, or ApiError."""
    try:
        data: Any = json.loads(text)
    except ValueError as exc:
        raise ApiError(f"the listing is not JSON ({exc}): {text[:200]!r}") from None
    jobs = data.get("jobs") if isinstance(data, dict) else None
    if not isinstance(jobs, list):
        raise ApiError(f"the listing holds no list of jobs: {text[:200]!r}")
    total = data.get("total_count")
    if isinstance(total, bool) or not isinstance(total, int) or total < 0:
        raise ApiError(f"the listing's total_count {total!r} is not a number of jobs")
    return Page(total, [_job(job) for job in jobs])


def job_listing(reads: Reads, run: str) -> list[Job]:
    """Every job of *run*, ``repos/<owner>/<name>/actions/runs/<id>`` with or
    without ``/attempts/<n>``, or ApiError."""
    what = f"the job listing of {run}"

    def page(which: int) -> Page:
        return reads.read(
            parse_page, f"{run}/jobs?per_page={PAGE}&page={which}", "--jq", "{total_count, jobs}",
        )

    def whole() -> list[Job]:
        first = page(1)
        pages = [first, *(page(which) for which in range(2, -(-first.total // PAGE) + 1))]
        jobs = [job for one in pages for job in one.jobs]
        totals = sorted({one.total for one in pages})
        if totals != [len(jobs)]:
            raise ApiError(f"{what} holds {len(jobs)} jobs, and says it has {' and '.join(map(str, totals))}")
        if len({job.id for job in jobs}) != len(jobs):
            raise ApiError(f"{what} holds a job twice")
        return jobs

    return reads.again(whole, what)
