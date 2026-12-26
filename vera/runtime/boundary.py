"""The rule at the host boundary (#1502, spec §12.7.4).

A host-backed built-in whose result type has a failure value (``Result<T,
String>``; :func:`vera.builtins.host_failure`) returns ``Err`` for any exception its host raises on an input the signature accepts,
around the whole call: the parse, the domain walk and the marshalling into
the module's memory.  :func:`failure_valued` is that rule, applied once where
the import is bound (``vera.codegen.api._ExactLinker``) rather than as a
catch list in each host function, which is how each one used to decide by
hand which exceptions to convert and around which part of its work.

What it does not catch, so that nothing that stopped the program before
returns a value now:

- the runtime's own trap types: a ``wasmtime.Trap`` or ``WasmtimeError``
  (a guest trap inside an allocation, the out-of-bounds containment of
  ``heap._require_readable``);
- ``AssertionError`` and :class:`~vera.runtime.RuntimeInvariantError`, an
  internal invariant of the host or of the runtime's own state (a missing
  export, a host handle its table does not hold, a corrupt shadow-stack
  pointer), which is a bug to report rather than a property of the input;
- ``KeyboardInterrupt`` and ``SystemExit``, which are not ``Exception``\\ s.

``VERA_DEBUG_HOST_ERRORS`` (ENVIRONMENT.md) re-raises the host's own
exception, as ``execute()`` does past its conversion.

The message is Vera's own: it names the built-in and says what was
refused, never the library's text, which named no built-in and once told a
Vera author to call ``sys.set_int_max_str_digits()``.  The browser runtime
states the same rule and the same messages (``failureValued`` in
``vera/browser/runtime.mjs``).
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import wasmtime

from vera.envflags import flag_enabled
from vera.runtime import RuntimeInvariantError, runtime_export
from vera.runtime.heap import _alloc_result_err_string

#: What leaves a failure-valued import as it entered it.
_PASSED_ON: tuple[type[BaseException], ...] = (
    wasmtime.Trap, wasmtime.WasmtimeError, AssertionError,
    RuntimeInvariantError)


def refusal_message(builtin: str, exc: BaseException) -> str:
    """The failure message for *exc*, raised by *builtin*'s host on its
    input: the built-in, then what about the input this host could not
    process."""
    if isinstance(exc, MemoryError):
        why = "it needs more memory than this host can allocate"
    elif isinstance(exc, OverflowError):
        why = "a number in it is larger than this host can represent"
    else:
        why = "this host's implementation failed on it"
    return f"{builtin} cannot process this input on this host: {why}"


def _shadow_sp(caller: wasmtime.Caller) -> tuple[wasmtime.Global, int] | None:
    """The module's ``$gc_sp`` and its value, or None in a module without
    the collector."""
    try:
        sp = caller[runtime_export("gc_sp")]
    except KeyError:
        return None
    if not isinstance(sp, wasmtime.Global):  # pragma: no cover — not ours
        return None
    value = sp.value(caller)
    return (sp, value) if isinstance(value, int) else None


def failure_valued(builtin: str, func: Callable[..., Any]) -> Callable[..., Any]:
    """*func*, a host callback taking the caller first, returning
    ``Err`` for any exception it raises bar :data:`_PASSED_ON`.

    The shadow stack is restored to where it stood at the call before the
    failure value is built: a root the host pushed and did not pop before it
    raised would hold its object, and the window, for the rest of the run.
    """
    def bound(caller: wasmtime.Caller, *args: Any) -> Any:
        entry = _shadow_sp(caller)
        try:
            return func(caller, *args)
        except _PASSED_ON:
            raise
        except Exception as exc:  # the boundary: every other exception is the failure value
            if flag_enabled("VERA_DEBUG_HOST_ERRORS"):
                raise
            if entry is not None:
                entry[0].set_value(caller, entry[1])
            return _alloc_result_err_string(caller, refusal_message(builtin, exc))

    return bound
