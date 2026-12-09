"""A Z3 object the cyclic garbage collector reclaims on another thread is
released on the test's own thread (#1673).

The crash #1673 reports was two threads in one Z3 context at once.  The test
thread was inside ``Z3_solver_check_assumptions``, which ctypes calls with
the GIL released, and the execnet thread of the pytest-xdist worker, running
Python meanwhile, set off a garbage collection that reclaimed a ``Solver``
of the same context and called ``Z3_solver_dec_ref`` from its finalizer.  A
Z3 context is not thread-safe, so the check faulted.  The worker's last
traceback shows both threads: the receiver in ``Solver.__del__`` under
xdist's ``steal``, the test thread in ``check`` with "Garbage-collecting".

``tests/z3_finalizers.py``, installed by ``tests/conftest.py``, holds every
Z3 finalizer a thread other than the test's own runs, and the conftest runs
them on the test's thread at each test's teardown.  These cells collect a
Z3 object on a thread of their own, which is the same reclamation without a
check in flight, so they cannot crash, and ask which thread released it.
"""

from __future__ import annotations

import gc
import threading
from collections.abc import Iterator

import pytest
import z3

from tests import z3_finalizers


@pytest.fixture
def no_automatic_collection() -> Iterator[None]:
    """Automatic collection off, so the cycle below is reclaimed by the
    collection the cell runs on its own thread and by no other."""
    gc.collect()
    z3_finalizers.drain()
    was_enabled = gc.isenabled()
    gc.disable()
    try:
        yield
    finally:
        if was_enabled:
            gc.enable()


def _collect_on_a_thread_of_its_own() -> int:
    collector = threading.Thread(target=gc.collect)
    collector.start()
    collector.join()
    assert collector.ident is not None
    return collector.ident


@pytest.mark.usefixtures("no_automatic_collection")
def test_repro_a_solver_reclaimed_on_another_thread_is_released_on_this_one(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    released_on: list[int] = []
    release = z3.z3.Z3_solver_dec_ref

    def recording(ctx: object, solver: object) -> None:
        released_on.append(threading.get_ident())
        release(ctx, solver)

    monkeypatch.setattr(z3.z3, "Z3_solver_dec_ref", recording)
    cycle: list[object] = [z3.Solver()]
    cycle.append(cycle)
    del cycle

    collector = _collect_on_a_thread_of_its_own()
    assert collector not in released_on, (
        "the collecting thread released the Solver itself, which is a Z3 "
        "call in the test thread's context while that thread may be in one")
    assert released_on == []

    z3_finalizers.drain()
    assert released_on == [threading.get_ident()]


@pytest.mark.usefixtures("no_automatic_collection")
def test_a_context_and_its_terms_reclaimed_together_are_released_in_order(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A context collected in the same cycle as a term of its own: the held
    finalizers run in the order the collector called them, so a term whose
    context went first finds it gone and skips its release, as Z3's own
    finalizers do on one thread."""
    calls: list[str] = []
    dec_ref, del_context = z3.z3.Z3_dec_ref, z3.z3.Z3_del_context

    def recording_dec_ref(ctx: object, ast: object) -> None:
        calls.append("dec_ref")
        dec_ref(ctx, ast)

    def recording_del_context(ctx: object) -> None:
        calls.append("del_context")
        del_context(ctx)

    monkeypatch.setattr(z3.z3, "Z3_dec_ref", recording_dec_ref)
    monkeypatch.setattr(z3.z3, "Z3_del_context", recording_del_context)
    ctx = z3.Context()
    cycle: list[object] = [ctx, z3.Int("x", ctx=ctx)]
    cycle.append(cycle)
    del ctx, cycle
    calls.clear()  # the release of the sort `Int` built and dropped

    _collect_on_a_thread_of_its_own()
    assert calls == []
    z3_finalizers.drain()
    assert "del_context" in calls, calls


def _finalizing_classes() -> list[type]:
    return [
        cls for module in z3_finalizers.MODULES
        for cls in vars(module).values()
        if isinstance(cls, type) and cls.__module__ == module.__name__
        and "__del__" in vars(cls)
    ]


def test_z3_still_has_the_finalizers_this_file_counts() -> None:
    """The class of objects is every Z3 class with a finalizer of its own;
    a Z3 release that drops them all, or this listing gone wrong, would
    leave the cell below with nothing to hold."""
    assert len(_finalizing_classes()) >= 20


@pytest.mark.parametrize(
    "cls", _finalizing_classes(), ids=lambda cls: cls.__qualname__)
def test_every_z3_finalizer_is_held_off_the_test_thread(cls: type) -> None:
    """Each Z3 class that releases a Z3 object in ``__del__`` has that
    finalizer held when it runs on a thread other than the test's."""
    assert z3_finalizers.is_held(vars(cls)["__del__"]), cls
