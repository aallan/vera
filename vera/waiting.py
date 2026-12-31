"""Saying that the solver is still working, while it works (#2145).

Two facts, each in one place:

* *What the solver is being asked about* is said where an obligation is
  decided, by :func:`asking` (a function's scope) and :func:`about` (an
  obligation of it).
* *That an obligation has been with the solver for longer than the threshold*
  is found here and nowhere else.  Every question of the verifier and of the
  tester's input search is a :class:`WatchedSolver`'s ``check``, which is the
  one call that waits.

This module writes nothing.  It tells the listener a front end installed with
:func:`watching`, on a thread of its own, since ``check`` blocks its caller in
native code.  Where no front end listens (the language server, the Python
API) a question starts no thread and is asked as `z3.Solver` asks it.
"""

from __future__ import annotations

import contextlib
import gc
import threading
import time
from collections.abc import Callable, Iterator
from contextvars import ContextVar
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Literal

import z3

from vera.obligations.core import ObligationKind

if TYPE_CHECKING:
    from vera.ast import Span

#: How long an obligation is with the solver before a listener is told, in
#: seconds.  Two seconds is long enough that a run whose questions are
#: answered promptly says nothing, and short enough to come well before the
#: ten seconds at which a silent command is taken for a hung one (ten is also
#: the default budget of one question, `smt.DEFAULT_Z3_TIMEOUT_MS`).
NOTICE_AFTER_S = 2.0

#: The name of the thread that waits beside a question.
WAITER = "vera-solver-wait"

#: What a question is about: an obligation, by its kind, or one of the three
#: things the solver is asked that no obligation records.  They are what a
#: function's body establishes as it is translated, whether its premises have
#: a model, and the tester's search for inputs.
AskedKind = ObligationKind | Literal["body", "premises", "inputs"]


@dataclass(frozen=True)
class Asked:
    """What the solver is being asked about.

    It is the obligation's identity as a reader has it: its function, its
    kind and the place its record is located at.  So an obligation asked
    again (on a later pass of the disclosure fixpoint, or for another
    instance of a generic) is the same one, and two on one line are two.
    Obligations of one kind that start at one place are one here: two
    preconditions of one call, or the two divisions of `a / b / c`."""

    fn_name: str
    kind: AskedKind
    file: str | None
    line: int
    column: int
    #: The budget of one question, in milliseconds.
    budget_ms: int

    def at(self, kind: AskedKind, file: str | None, site: Span | None) -> Asked:
        """This function's *kind* obligation at *site* of *file*.  The line
        and the column are read off one span, or are both 0 without one, as
        an obligation's record has them."""
        return replace(
            self, kind=kind, file=file, line=site.line if site else 0,
            column=site.column if site else 0)


@dataclass(frozen=True)
class Wait:
    """An obligation the solver has had for longer than the threshold."""

    asked: Asked
    #: How long the solver has had it, over every question asked of it.
    seconds: float


#: The clock, and the wait for a question's end: True where *over* was
#: released within *seconds*.  Read at each call, so a test replaces both.
_now: Callable[[], float] = time.monotonic


def _ended_within(over: threading.Lock, seconds: float) -> bool:
    return over.acquire(timeout=seconds)


class SolverWatch:
    """The time each obligation has spent with the solver, and which of them
    the listener has been told of: each once, however often it is asked."""

    def __init__(
        self, tell: Callable[[Wait], None], threshold_s: float,
    ) -> None:
        self._tell = tell
        self._threshold_s = threshold_s
        self._spent: dict[Asked, float] = {}
        self._told: set[Asked] = set()

    @contextlib.contextmanager
    def question(self, asked: Asked) -> Iterator[None]:
        """Watch the question asked in the block, one about *asked*.

        No garbage collection runs in the block.  The thread that waits runs
        Python while the solver runs, and a collection there would release Z3
        terms in the context the solver is using, which is not thread-safe
        (#1673).  The thread has ended when the block has, so the listener is
        never told of a question that is over."""
        if asked in self._told:
            yield
            return
        started = _now()
        over = threading.Lock()
        over.acquire()
        waiter = threading.Thread(
            target=self._wait, args=(asked, started, over),
            name=WAITER, daemon=True)
        collecting = gc.isenabled()
        gc.disable()
        try:
            waiter.start()
            try:
                yield
            finally:
                over.release()
                waiter.join()
        finally:
            if collecting:
                gc.enable()
            self._spent[asked] = (
                self._spent.get(asked, 0.0) + _now() - started)

    def _wait(
        self, asked: Asked, started: float, over: threading.Lock,
    ) -> None:
        spent = self._spent.get(asked, 0.0)
        if _ended_within(over, max(0.0, self._threshold_s - spent)):
            return
        self._told.add(asked)
        self._tell(Wait(asked, spent + _now() - started))


_watch: ContextVar[SolverWatch | None] = ContextVar("_watch", default=None)
_asked: ContextVar[Asked | None] = ContextVar("_asked", default=None)


@contextlib.contextmanager
def watching(
    tell: Callable[[Wait], None], *, threshold_s: float = NOTICE_AFTER_S,
) -> Iterator[None]:
    """Tell *tell* of each obligation the solver works on in the block for
    longer than *threshold_s*, once, while it works.  THE one way a front end
    asks for it.  *tell* is called on another thread, and must neither touch
    a Z3 object nor raise."""
    token = _watch.set(SolverWatch(tell, threshold_s))
    try:
        yield
    finally:
        _watch.reset(token)


@contextlib.contextmanager
def asking(asked: Asked) -> Iterator[None]:
    """The questions of the block are about *asked*."""
    token = _asked.set(asked)
    try:
        yield
    finally:
        _asked.reset(token)


@contextlib.contextmanager
def about(
    kind: AskedKind, file: str | None, site: Span | None,
) -> Iterator[None]:
    """The questions of the block are about the *kind* obligation at *site*
    of *file*, one of the function in scope (:func:`asking`)."""
    outer = _asked.get()
    if outer is None:  # an `SmtContext` driven by no verifier
        yield
        return
    with asking(outer.at(kind, file, site)):
        yield


@contextlib.contextmanager
def about_inputs_of(fn_name: str, site: Span | None) -> Iterator[None]:
    """The questions of the block look for inputs of *fn_name*, declared at
    *site* of the program whose test run is in scope (:func:`asking`)."""
    outer = _asked.get()
    if outer is None:  # a helper called outside a test run
        yield
        return
    with asking(replace(outer, fn_name=fn_name).at(
            "inputs", outer.file, site)):
        yield


class WatchedSolver(z3.Solver):  # type: ignore[misc]
    """THE solver every question is asked of.  Its ``check`` is the one call
    that waits, so it is the one place that wait is watched."""

    def check(self, *assumptions: z3.ExprRef) -> z3.CheckSatResult:
        watch, asked = _watch.get(), _asked.get()
        if watch is None or asked is None:
            return super().check(*assumptions)
        with watch.question(asked):
            return super().check(*assumptions)
