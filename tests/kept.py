"""How much a test process keeps of what its tests computed: one bound, here.

A generated matrix makes a different program in every cell, so a cache with no
bound holds the result of every cell until its worker exits.  Eleven thousand
cells at a megabyte each take a CI runner's memory, and the runner dies with
no test named.  So a function under ``tests/`` that remembers its results by
argument is decorated with :func:`kept`::

    @kept
    def _verified(source: str) -> pipeline.Verified: ...

Every such function shares one store, which holds the :data:`KEPT` results
used most recently, whichever functions made them.  A test that asks for a
result again soon finds it, and a result that no test asks for again goes.

``tests/test_kept.py`` fails a ``functools`` cache on a function that takes a
parameter.  A function of no parameters may keep ``functools.cache``, whose one
entry is its bound.  A cache whose keys are a small set fixed by construction
may stay where a comment on its line says which set::

    @functools.cache  # kept-exempt: the ten properties of the Unicode tables
"""

from __future__ import annotations

import functools
from collections import OrderedDict
from collections.abc import Callable, Hashable
from typing import Any, ParamSpec, Protocol, TypeVar, cast

P = ParamSpec("P")
R = TypeVar("R")
R_co = TypeVar("R_co", covariant=True)

#: How many results a test process keeps, over every function that uses `kept`.
KEPT = 128

#: The results, the least recently used first.  A key is the function, its
#: positional arguments and its keyword arguments.
_store: OrderedDict[tuple[Hashable, ...], Any] = OrderedDict()

_MISSING = object()


class Kept(Protocol[P, R_co]):
    """A function whose results are kept."""

    __wrapped__: Callable[P, R_co]

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> R_co: ...

    def cache_clear(self) -> None:
        """Forget this function's results, and no other's."""


def kept(fn: Callable[P, R]) -> Kept[P, R]:
    """Remember *fn*'s results by argument, in the store every such function
    shares.  The arguments are hashable, and are the same argument where they
    are equal, as `functools.cache` has it.  An exception is not kept."""

    @functools.wraps(fn)
    def call(*args: P.args, **kwargs: P.kwargs) -> R:
        key = (call, args, tuple(sorted(kwargs.items())))
        found = _store.get(key, _MISSING)
        if found is not _MISSING:
            _store.move_to_end(key)
            return cast(R, found)
        # `fn` may itself ask for kept results, so the room is made after it.
        result = fn(*args, **kwargs)
        _store[key] = result
        _store.move_to_end(key)
        while len(_store) > KEPT:
            _store.popitem(last=False)
        return result

    def cache_clear() -> None:
        for key in [key for key in _store if key[0] is call]:
            del _store[key]

    call.cache_clear = cache_clear  # type: ignore[attr-defined]
    return cast("Kept[P, R]", call)
