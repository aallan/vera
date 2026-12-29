"""Reading the `VERA_*` diagnostic flags.

One predicate, so the knobs catalogued in `ENVIRONMENT.md` agree about
what "set" means.  Two of them are read from opposite ends of the
compiler — `VERA_EAGER_GC` in `vera/codegen/assembly.py` at emit time,
`VERA_DEBUG_HOST_ERRORS` in `vera/codegen/api.py` at execution time —
and a second copy of the parsing rule is how one of them quietly starts
accepting a spelling the other rejects, in a variable a user only ever
sets while something is already going wrong.

Deliberately a leaf: this module imports nothing from `vera`, so any
layer can read a flag without an import cycle.
"""

from __future__ import annotations

import contextlib
import os
from collections.abc import Iterator
from contextvars import ContextVar

# The spellings that mean "on".  Compared after stripping surrounding
# whitespace and lowercasing, so ` TRUE ` counts.  Anything else —
# including `0`, `no`, `false` and the empty string — means off, so a
# variable left set to `0` in a shell profile does not silently enable a
# debugging mode.
#
# The set is the UNION of what the two read sites accepted before they
# were unified: `VERA_EAGER_GC` took `on` and `VERA_DEBUG_HOST_ERRORS`
# did not, and neither ENVIRONMENT.md section mentioned it.  Widening
# the narrower knob is safe; narrowing the wider one would quietly stop
# honouring `VERA_EAGER_GC=on` for whoever is already typing it.
_TRUTHY = ("1", "true", "yes", "on")


#: Whether the code now running was asked to read every flag as off.
_ALL_OFF: ContextVar[bool] = ContextVar("vera_flags_all_off", default=False)


@contextlib.contextmanager
def flags_off() -> Iterator[None]:
    """Read every flag as off in the block, whatever the process has set.

    For code whose answer must not depend on the environment: the
    evaluator (`vera.evaluate`) compiles and runs a built-in in one fixed
    configuration, so no setting changes a verdict.  Held per context, so
    another thread's compile keeps the flags it was run with."""
    token = _ALL_OFF.set(True)
    try:
        yield
    finally:
        _ALL_OFF.reset(token)


def flag_enabled(name: str) -> bool:
    """Is the `VERA_*` diagnostic flag ``name`` set to a truthy value?
    Never inside :func:`flags_off`."""
    if _ALL_OFF.get():
        return False
    return os.environ.get(name, "").strip().lower() in _TRUTHY
