"""Vera execution runtime.

The wasmtime host layer, extracted from `vera/codegen/api.py` (#421):

- `traps.py` — trap classification + source-backtrace resolution
  (`WasmTrapError`, `_classify_trap`, `_resolve_trap_frames`).
- `heap.py` — WASM linear-memory marshalling primitives, the ADT /
  Option / Array codecs, `_ShadowGuard`, and the helpers a host builds
  and reads a `Map<String, V>` through, which call the module's own map
  functions (#1676).
- `boundary.py` — the rule at the host boundary (#1502): a built-in that
  returns a `Result` or an `Option` returns its failure value for any
  exception its host raises (`failure_valued`, `HostRefusal`), bar a
  `RuntimeInvariantError` (defined here, with `runtime_item`), a defect in
  the runtime's own state, which stops the program.
- one module per **optional effect family**, each exposing a single
  `register_<family>(linker, ...)` that defines and registers its
  wasmtime host callbacks: `random`, `math`, `md`, `json`, `regex`,
  `html`, `decimal`, `http`, `inference`, `state`.

The IO host bindings are deliberately NOT here: IO is execute()'s
observation channel (its buffers become `ExecuteResult` fields), not a
pluggable adapter, so it stays inline in `codegen/api.py`.  See
`vera/README.md`, "Host-binding families (`vera/runtime/`)", for the
boundary rationale.
"""

#: What every name the compiled module exports its runtime under starts
#: with (#1694): the memory, the allocator, the GC globals a host walks the
#: shadow stack through, the wrapper registration and the WASI adapter's
#: table, arena and realloc.  ``.`` is no Vera identifier's character, so a
#: program's public function named ``alloc`` is exported beside the
#: allocator, never over it.  Code generation writes these names and every
#: host reads them through :func:`runtime_export`.
RUNTIME_EXPORT_PREFIX = "vera."


def runtime_export(name: str) -> str:
    """The export name of the runtime's *name* (``memory``, ``alloc``, …)."""
    return RUNTIME_EXPORT_PREFIX + name


class RuntimeInvariantError(RuntimeError):
    """The runtime's own state is not what it must be: an export the host
    reads is missing, a host handle names nothing in its table, a value
    the module handed over cannot be read, a marshalling walk met a tag
    no constructor has.  None of these is about the input a built-in was
    given, so the failure-value boundary (``vera.runtime.boundary``,
    #1502, spec §12.7.4) lets it through and the program stops with a
    ``host_error`` naming the defect, where any other exception of a
    ``Result``- or ``Option``-returning built-in's host is its failure
    value.  The browser runtime's ``RuntimeInvariantError`` is the same
    type."""


def runtime_item(caller: object, name: str) -> object:
    """The module's runtime export *name* (``memory``, ``alloc``, …), read
    through *caller* (a ``wasmtime.Caller`` or anything indexed the same
    way); a module without it is a :class:`RuntimeInvariantError`, never
    the ``KeyError`` of the lookup, which a failure-valued import would
    otherwise return as its failure value."""
    try:
        return caller[runtime_export(name)]  # type: ignore[index]
    except KeyError:
        raise RuntimeInvariantError(
            f"the module exports no {runtime_export(name)}, which the host "
            "reads; it was not built by this compiler for this runtime "
            "(a runtime defect: please report it)") from None
