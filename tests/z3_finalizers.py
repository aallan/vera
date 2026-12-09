"""Run Z3's finalizers on the test's own thread (#1673).

A Z3 context is not thread-safe, and Z3's Python objects release what they
hold in ``__del__`` (``Z3_solver_dec_ref``, ``Z3_dec_ref``, ...), a call
into the context they belong to.  Reference counting runs a finalizer on
the thread that drops the last reference, which for the compiler is the
thread that uses the context.  The cyclic garbage collector runs it on
whichever thread happens to trigger a collection, and in a pytest-xdist
worker that can be the execnet receiver thread, running Python while the
test's thread is inside a Z3 call that ctypes made with the GIL released.
Two threads in one context at once is the segmentation fault #1673 reports.

:func:`install` replaces each Z3 finalizer with one that runs it at once on
the thread that installed it, the one that runs the tests, and on any other
thread holds the object, alive and unreleased, for :func:`drain` to finalize
on the test's thread later.  ``tests/conftest.py`` installs it at
``pytest_configure`` and drains it as each test's teardown ends, when no Z3
call of the test is in flight.  Held finalizers run in the order the
collector called them, so a term whose context went first finds the context
gone and skips its release, as Z3's finalizers do on one thread.

Python calls an object's ``__del__`` once (PEP 442), so the object a held
finalizer keeps alive is freed without a second call once :func:`drain` has
run the finalizer and dropped it.
"""

from __future__ import annotations

import threading
from collections import deque
from collections.abc import Callable
from types import ModuleType

import z3
import z3.z3num
import z3.z3rcf

#: The modules whose classes hold Z3 objects.
MODULES: tuple[ModuleType, ...] = (z3.z3, z3.z3num, z3.z3rcf)

#: The thread finalizers run on at once: the one that installed them.
_owner: int | None = None

#: Finalizers held from other threads, in the order they were called.
_held: deque[tuple[Callable[[object], None], object]] = deque()

#: Each wrapper, to the finalizer it wraps.
_wrapped: dict[Callable[..., None], Callable[[object], None]] = {}


def _holding(finalize: Callable[[object], None]) -> Callable[[object], None]:
    def __del__(
        self: object,
        _finalize: Callable[[object], None] = finalize,
        _ident: Callable[[], int] = threading.get_ident,
        _hold: Callable[[tuple[Callable[[object], None], object]], None]
        = _held.append,
    ) -> None:
        if _ident() == _owner:
            _finalize(self)
        else:
            _hold((_finalize, self))

    __del__.__qualname__ = getattr(finalize, "__qualname__", "__del__")
    _wrapped[__del__] = finalize
    return __del__


def is_held(finalizer: object) -> bool:
    """Whether *finalizer* is one :func:`install` put in place."""
    return finalizer in _wrapped


def install() -> None:
    """Hold every Z3 finalizer that runs off this thread.  Again from
    another thread, it moves the owner there and wraps nothing twice."""
    global _owner
    _owner = threading.get_ident()
    for module in MODULES:
        for cls in list(vars(module).values()):
            if not (isinstance(cls, type) and cls.__module__ == module.__name__):
                continue
            finalize = vars(cls).get("__del__")
            if finalize is None or is_held(finalize):
                continue
            cls.__del__ = _holding(finalize)  # type: ignore[attr-defined]


def drain() -> None:
    """Run every held finalizer, on the calling thread, oldest first.  Call
    it on the thread that installed them, with no Z3 call in flight."""
    while _held:
        finalize, obj = _held.popleft()
        finalize(obj)
