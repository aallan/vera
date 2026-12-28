"""A kept result holds no copy of the library.

The library's text is one buffer in a process: the span of every prelude
declaration indexes into it (``vera.prelude._library_text``).  It was joined
afresh for each program, so each linked program held a copy of its own,
1.7 MiB once the Unicode tables joined the library.  A process that keeps
results (a language server's sessions, a test file's cache) grew by that much
for every program it kept.

The class is a result that owns something the size of the library, whichever
field holds it.  The instrument therefore measures the result rather than the
one buffer: what a stage's result reaches that the result of the same program
text does not, summed by ``sys.getsizeof``.  Two runs of one text take the
same library files, so the parsed library and everything else a process
shares falls out of the difference, and what is left is the result's own.
"""

from __future__ import annotations

import gc
import sys
import types
from collections.abc import Callable

import pytest

from tests import pipeline

#: A program with a contract to verify, a call to compile and a prelude type.
PROGRAM = """\
public fn double(@Int -> @Int)
  requires(@Int.0 >= 0)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0
}

public fn first_or(@Option<Int>, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  option_unwrap_or(@Option<Int>.0, double(0) + @Int.0)
}
"""

#: What a result of PROGRAM may own, by ``sys.getsizeof``.  The largest stage
#: owns under half of this (the module's text and its tables); a copy of
#: the library's text alone is three times this.
OWN_BOUND = 512 * 1024

#: Every stage whose result a process can keep.
STAGES: dict[str, Callable[[str], object]] = {
    "parse": lambda src: pipeline.parse(src, file="own.vera"),
    "check": lambda src: pipeline.check(src, file="own.vera"),
    "typed": lambda src: pipeline.typed(src, file="own.vera"),
    "verify": lambda src: pipeline.verify(src, file="own.vera"),
    "reconciled": lambda src: pipeline.verify(
        src, file="own.vera", reconcile=True),
    "compile": lambda src: pipeline.compile(src, file="own.vera"),
}

#: What every result reaches and none owns.
_SHARED = (type, types.ModuleType, types.FunctionType,
           types.BuiltinFunctionType, types.MethodType, types.CodeType)


def _reached(root: object) -> dict[int, object]:
    seen: dict[int, object] = {}
    todo = [root]
    while todo:
        item = todo.pop()
        if id(item) in seen or isinstance(item, _SHARED):
            continue
        seen[id(item)] = item
        todo.extend(gc.get_referents(item))
    return seen


def _own(stage: Callable[[str], object]) -> list[object]:
    """What the second of two results of PROGRAM reaches that the first does
    not.  A run before them fills everything the process reads once."""
    stage(PROGRAM)
    first = _reached(stage(PROGRAM + "\n"))
    second = _reached(stage(PROGRAM + "\n\n"))
    return [item for key, item in second.items() if key not in first]


def test_repro_two_programs_link_one_library_text() -> None:
    """The reported instance: each linked program held the library's text as
    an object of its own."""
    one = pipeline.typed(PROGRAM, file="one.vera")
    other = pipeline.typed(PROGRAM + "\n", file="other.vera")
    text = one.linked.prelude_source
    assert len(text) > 100_000, len(text)
    assert other.linked.prelude_source is text


def test_a_changed_library_is_read_afresh(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The one text is not a stale one.  A test that changes the library
    calls ``clear_parsed_library``; the next program then links the changed
    text, and the library's own once the change is undone."""
    from vera import prelude

    mark = "-- changed for test_library_text_once"
    source = prelude.library_source

    def changed(name: str) -> str:
        return source(name) + (f"{mark}\n" if name == "core" else "")

    assert mark not in pipeline.typed(PROGRAM).linked.prelude_source
    monkeypatch.setattr(prelude, "library_source", changed)
    prelude.clear_parsed_library()
    try:
        assert mark in pipeline.typed(PROGRAM).linked.prelude_source
    finally:
        monkeypatch.undo()
        prelude.clear_parsed_library()
    assert mark not in pipeline.typed(PROGRAM).linked.prelude_source


@pytest.mark.parametrize("name", sorted(STAGES))
def test_a_result_owns_nothing_the_size_of_the_library(name: str) -> None:
    own = _own(STAGES[name])
    size = sum(sys.getsizeof(item) for item in own)
    largest = max(own, key=sys.getsizeof, default=None)
    assert size < OWN_BOUND, (
        f"a {name} result owns {size} bytes; the largest is a "
        f"{type(largest).__name__} of {sys.getsizeof(largest)} bytes"
        + (f" starting {largest[:60]!r}" if isinstance(largest, str) else ""))


def test_the_measure_sees_a_copy_of_the_library() -> None:
    """The instrument is not blind: a result that holds a fresh copy of the
    library's text is over the bound by that copy alone."""
    from vera import prelude

    def holds_a_copy(src: str) -> object:
        return (pipeline.parse(src, file="own.vera"),
                "".join([prelude._library_text(), " "]))

    size = sum(sys.getsizeof(item) for item in _own(holds_a_copy))
    assert size > OWN_BOUND, size
