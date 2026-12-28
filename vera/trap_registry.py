"""Every trap code generation can emit, named once (#1479).

A runtime trap reaches its user through three hops — the check code
generation emits, the signal that check raises, and the host that turns the
signal into a ``trap_kind``, a message and a Fix paragraph — and each hop
used to state the trap on its own terms.  This module is the one statement
all of them read:

* :data:`TRAP_KINDS` — every ``trap_kind`` value a host can report, with the
  code the :data:`TRAP_SIGNAL` import carries for it, its canonical
  description and its Fix paragraph.
* :data:`TRAP_EMITTERS` — every code-generation function that emits a check
  able to trap, the kind that check raises, and the verifier obligation kind
  (:data:`vera.obligations.core.ObligationKind`) it is the runtime half of.
* :class:`EmittedCheck` — one entry of the per-module record,
  ``CompileResult.emitted_checks``: which check a compiled module actually
  contains, at which source span.

The registry is data about the backend, so it is held to the backend rather
than trusted: ``tests/test_named_traps_1479.py`` scans the code-generation
package for every trap it emits and compares the answer with these tables.
"""

from __future__ import annotations

import re
from collections.abc import Iterator
from dataclasses import dataclass

#: The one host import a named check calls before its ``unreachable``.  Its
#: first argument is a :attr:`TrapKind.code`, the other two the
#: ``(pointer, length)`` of the check's own message in the data section (both
#: zero for a kind whose sites carry none).  One import carries every kind,
#: so naming a new trap costs a row in :data:`TRAP_KINDS` rather than a new
#: import and its fan-in.
TRAP_SIGNAL = "trap"

#: The contract channel: the message-carrying import every ``requires``,
#: ``ensures``, ``decreases`` and refinement check calls.  Its kind is always
#: ``contract_violation`` and its message is the contract's own text.
CONTRACT_SIGNAL = "contract_fail"

#: The import ``IO.exit`` calls, with the exit code.  It is a signal as the
#: two above are: the host records the code and returns, and the module's
#: own ``unreachable`` ends the program (:func:`exit_instructions`).
EXIT_SIGNAL = "exit"


@dataclass(frozen=True)
class TrapKind:
    """One ``trap_kind`` value a host can report."""

    name: str
    """The ``trap_kind`` value: ``WasmTrapError.kind``, the JSON envelope's
    ``trap_kind``, and the browser runtime's ``VeraTrap.kind``."""

    code: int
    """The ``i32`` :data:`TRAP_SIGNAL` carries for this kind; ``0`` for a kind
    no check signals (a native instruction trap, the contract channel, a host
    error, or the generic ``unreachable``)."""

    description: str
    """The canonical one-line description.  It is the whole message for a
    kind whose sites carry none, and the fallback for one whose site message
    is missing."""

    fix: str
    """The Fix paragraph every host prints beneath the message.  Empty where
    the message itself is the instruction (a contract's text, a host
    binding's refusal) or no suggestion is possible (``unknown``).  The
    ``unreachable`` paragraph is derived from the internal roster rather than
    written here — see ``unreachable_fix_paragraph``."""

    site_message: bool = False
    """Whether each emission of this kind carries its own message: the
    operands of a subtraction, the text of an assertion, the index and its
    bound.  A kind whose sites carry none reports :attr:`description`."""


def _kinds(*rows: TrapKind) -> dict[str, TrapKind]:
    out: dict[str, TrapKind] = {}
    for row in rows:
        if row.name in out:  # pragma: no cover — a duplicate is a table typo
            raise ValueError(f"trap kind {row.name!r} declared twice")
        out[row.name] = row
    codes = [r.code for r in out.values() if r.code]
    if len(codes) != len(set(codes)):  # pragma: no cover — table typo
        raise ValueError("two trap kinds share a signal code")
    return out


# =====================================================================
# The generic `unreachable` kind and the causes that reach it
# =====================================================================

@dataclass(frozen=True)
class UnreachableCause:
    """One cause the generic ``unreachable`` Fix paragraph names.

    Every ``unreachable`` code generation emits either follows a signal that
    names its own kind, or sits at a site on :data:`INTERNAL_TRAPS`, whose
    entries each name one of these.  The paragraph is DERIVED from this
    table, so it names exactly the causes that can reach it — no cause the
    roster lacks, and no roster cause it omits.
    """

    key: str
    text: str
    """The sentences the paragraph carries for this cause."""


#: What the collector's wrapper table holds: every value whose registration
#: passes one of these wrap kinds (``vera/wasm/calls_containers.py``'s
#: ``_WRAP_KIND_*``), and nothing else; ``tests/test_named_traps_1479.py``
#: holds the keys to the kinds every registration, code generation's
#: ``_emit_wrap_handle``, is made with.  (Every other value is a plain heap
#: object and never enters it.)  The table grows with the heap (#1719), so no cause of the
#: generic trap names it: a registration that cannot grow it reports
#: ``heap_exhausted``, as every other allocation does.
WRAP_TABLE_VALUES: dict[str, str] = {
    "_WRAP_KIND_FUTURE": "pending async requests",
}

UNREACHABLE_CAUSES: tuple[UnreachableCause, ...] = (
    UnreachableCause(
        "wasi_io_failure",
        "Under `--target wasi-p2`, a standard stream, file or HTTP body the "
        "host provides failed part-way through an operation — a write to a "
        "closed stdout, a read error on stdin — and the adapter stopped the "
        "program rather than lose data.  The host's I/O failed, not the "
        "program's logic: check what the program's input and output are "
        "connected to.",
    ),
    UnreachableCause(
        "compiler_bug",
        "An internal consistency check failed: a garbage-collector "
        "invariant (`VERA_GC_CHECK_MARKS`), a runtime tripwire, or code the "
        "compiler places where execution cannot arrive — after a call that "
        "never returns (`IO.exit`, a handler that always throws) or in a "
        "function it dropped.  A well-typed program cannot reach any of "
        "these, so reaching one is a bug in Vera: please file a minimal "
        "reproducer at https://github.com/aallan/vera/issues/new.",
    ),
)

_COUNT_WORDS = ("One", "Two", "Three", "Four", "Five", "Six", "Seven",
                "Eight", "Nine")


def unreachable_fix_paragraph(
    causes: tuple[UnreachableCause, ...] = UNREACHABLE_CAUSES,
) -> str:
    """The generic ``unreachable`` Fix paragraph, derived from *causes*.

    A trap reaches the generic kind only by executing an ``unreachable`` no
    signal named, and every such site is on :data:`INTERNAL_TRAPS`; so the
    paragraph can say exactly which causes those are, and that none of them
    is a check on a value the program computed — each of those reports its
    own kind.
    """
    n = len(causes)
    lead = ("One cause reaches this trap, and it is not" if n == 1 else
            "Two causes reach this trap, and neither is" if n == 2 else
            f"{_COUNT_WORDS[n - 1]} causes reach this trap, and none of them is")
    head = (
        f"{lead} a check on a value the program computed — every such "
        "check reports its own kind."
    )
    body = "  ".join(
        f"({n}) {cause.text}" for n, cause in enumerate(causes, start=1))
    return f"{head}  {body}"


TRAP_KINDS: dict[str, TrapKind] = _kinds(
    TrapKind(
        "overflow", 1, "Integer overflow",
        "Integer arithmetic produced a value outside the representable "
        "range — the signed i64 range `[-2^63, 2^63)`, which `@Nat` shares "
        "as its non-negative half `[0, 2^63)`; `abs(-2^63)` is `2^63`, past "
        "it too.  Add a `requires` precondition that constrains the operands "
        "so Z3 can prove the result is representable, or change the "
        "operation to a saturating / checked variant via a helper function.",
    ),
    TrapKind(
        "nat_guard", 2, "Negative value bound into a @Nat slot",
        "A negative `@Int` was bound into a `@Nat` slot — a `let @Nat = "
        "<@Int>`, a match or tuple-destructure binding, a constructor field, "
        "or a call / effect-operation argument whose formal is `@Nat`.  The "
        "verifier could not prove the value non-negative, so it left a "
        "runtime check here (Tier 3).  Add a `requires(... >= 0)` "
        "precondition, or narrow through an explicit branch "
        "(`if x >= 0 then { ... }`), so Z3 discharges it at compile time and "
        "the check becomes dead.",
    ),
    TrapKind(
        "nat_underflow", 4, "@Nat subtraction would be negative",
        "A `@Nat` subtraction's right operand was larger than its left, so "
        "the result would have been negative, which no `@Nat` can hold.  "
        "The verifier could not prove the operands ordered, so it left a "
        "runtime check here (Tier 3).  Add the `requires(lhs >= rhs)` the "
        "message names to the enclosing function, or branch on the "
        "comparison first (`if lhs >= rhs then { lhs - rhs } else { ... }`), "
        "or compute in `@Int` where a negative result means something; "
        "`vera verify` then discharges the `nat_sub` obligation at compile "
        "time.",
        site_message=True,
    ),
    TrapKind(
        "assertion_failed", 5, "Assertion failed",
        "An `assert(...)` evaluated to false at run time: the property it "
        "states did not hold at that point, so either the property or the "
        "code reaching it is wrong — the message quotes the assertion.  When "
        "the property follows from the function's inputs, state it as a "
        "`requires(...)` so every caller must establish it and `vera verify` "
        "proves the assertion at compile time (Tier 1); `vera verify` also "
        "reports an assertion it can prove false as E507.",
        site_message=True,
    ),
    TrapKind(
        "index_out_of_bounds", 6, "Array index out of bounds",
        "An array index fell outside `[0, array_length(arr))`, so the read "
        "would have been outside the array.  Add a precondition naming the "
        "index and the array — `requires(i >= 0 && i < array_length(arr))` "
        "— or guard the access with an explicit branch, and `vera verify` "
        "proves the index in bounds at compile time (Tier 1); it reports an "
        "index it can prove out of bounds as E527.",
        site_message=True,
    ),
    TrapKind(
        "string_index_out_of_bounds", 7, "String index out of bounds",
        "`string_char_code(s, i)` reads the byte at index `i`, so `i` must "
        "lie in `[0, string_length(s))`.  `string_length` counts the BYTES "
        "of the UTF-8 encoding, not characters, so a string holding "
        "non-ASCII text is longer than its character count.  Add "
        "`requires(i >= 0 && i < string_length(s))`, or guard the call with "
        "an explicit branch.",
        site_message=True,
    ),
    TrapKind(
        "float_conversion", 8, "Float64 value outside the @Int range",
        "A `Float64` → `Int` conversion (`float_to_int`, `floor`, `ceil` or "
        "`round`) was given NaN, an infinity, or a value whose integer part "
        "lies outside `@Int`'s range `[-2^63, 2^63)`, none of which an "
        "`@Int` can hold.  Check the value first — `float_is_nan(x)`, "
        "`float_is_infinite(x)` and a range bound — in a `requires(...)` or "
        "an explicit branch; `vera verify` reports a constant argument it "
        "can prove out of the domain as E529.",
        site_message=True,
    ),
    TrapKind(
        "heap_exhausted", 9, "Heap exhausted",
        "The program ran out of heap memory.  The heap has a 2 GiB ceiling "
        "— one allocation, and all live data together, must stay below "
        "2^31 bytes (`$alloc` in `vera/codegen/assembly.py`) — and the host "
        "may refuse to grow memory before that.  An allocation collects "
        "before it grows memory, so the live data itself is usually what is "
        "too large: build smaller values (a very long `string_repeat`, "
        "`array_range` or accumulated string is the usual cause), or process "
        "the input in pieces instead of holding it all at once.  A deep "
        "recursion can also stop here with unreachable data still in the "
        "heap: the shadow stack grows by allocating a chunk without a "
        "collection, so make the recursion shallower (an accumulator and a "
        "tail call) where its depth grows with the input.  Memory holds the "
        "heap, room for the collector's mark bitmap (one sixty-fourth of the "
        "heap) and, after a collection, free space up to the bytes that "
        "survived it, so under a memory limit the host sets, raise the limit "
        "before shrinking a program whose live data fits it.  Under "
        "`--target wasi-p2`, one host result (an argument "
        "list, a line of input) must also fit the adapter's 64 KiB arena.",
    ),
    TrapKind(
        "contract_violation", 0, "Contract violation",
        "",
        site_message=True,
    ),
    TrapKind(
        "divide_by_zero", 0, "Integer division by zero",
        "Add a precondition `requires(divisor != 0)` on the function "
        "performing the division, or guard the division site with a "
        "non-zero check.  The Z3 verifier will then prove the division "
        "is safe at every call site at compile time.",
    ),
    TrapKind(
        "out_of_bounds", 0, "Out-of-bounds memory access",
        "A linear-memory load or store fell outside the module's memory.  "
        "Every array index and `string_char_code` index is bounds-checked "
        "before its access and reports `index_out_of_bounds` or "
        "`string_index_out_of_bounds` instead, and `string_slice` clamps its "
        "indices, so no check on a value your program computed reaches this "
        "kind: a runtime helper (`gc_collect`, `alloc`, a host binding) read "
        "or wrote outside memory, which is a bug in Vera rather than in the "
        "program — please file a minimal reproducer at "
        "https://github.com/aallan/vera/issues/new.",
    ),
    TrapKind(
        "stack_exhausted", 0, "WASM call stack exhausted",
        "Vera compiles tail-position calls to WASM `return_call` (#517, "
        "shipped in v0.0.126; allocating tail calls covered by GC-aware "
        "TCO in #549, v0.0.154), so iteration-shaped recursion runs in "
        "constant stack space — if you're still hitting this trap the "
        "recursion isn't actually in tail position.  Restructure with "
        "an accumulator parameter so the recursive call is the LAST "
        "thing the function does (no work after it, no `let`-binding "
        "of its result, no enclosing arithmetic).  A postcondition or a "
        "refined return type does not cost a function its self tail "
        "calls: the check code generation compiles for it runs once, "
        "where the function returns to its "
        "caller (#1851).  What still compiles a call in tail position to "
        "plain `call`: a guard on the call's result where it becomes a "
        "type with a `Nat` component (an `@Option<Int>` returned as "
        "`@Option<Nat>`); a tail call between two functions that recurse "
        "through each other under `decreases` clauses (mutual recursion "
        "is bounded by the call stack); and a tail call of another function from a function "
        "with a postcondition that never calls itself in tail position.  "
        "Where the iteration walks a collection, use `array_fold` / "
        "`array_map`, which compile to WASM loops rather than "
        "recursion; otherwise write the loop as one function calling "
        "itself, or keep the recursion's depth inside the engine's call "
        "stack, a few tens of thousands of steps.",
    ),
    TrapKind(
        "unreachable", 0, "Reached `unreachable` WASM instruction",
        unreachable_fix_paragraph(),
    ),
    TrapKind(
        "uncaught_exception", 10, "Uncaught exception",
        "An `Exn<T>` was thrown and no `handle[Exn<T>]` caught it before the "
        "call returned to the host: the entry point declares `Exn<T>` in its "
        "effect row, which lets the exception leave it.  Catch it where the "
        "program starts — wrap the throwing call in `handle[Exn<T>] { throw(@T) "
        "-> ... } in { ... }` inside `main`, or inside the function `vera run "
        "--fn` or `vera test` called — or stop declaring `Exn<T>` on that "
        "function once nothing in it throws.",
        site_message=True,
    ),
    TrapKind("host_error", 0, "Host binding error", "", site_message=True),
    TrapKind("unknown", 0, "Unclassified trap", ""),
)


def kind_for_code(code: int) -> TrapKind | None:
    """The kind :data:`TRAP_SIGNAL` names by *code*, or None for a code no
    kind carries (which a module this compiler emitted never passes)."""
    for kind in TRAP_KINDS.values():
        if kind.code and kind.code == code:
            return kind
    return None


# =====================================================================
# The emitters
# =====================================================================

@dataclass(frozen=True)
class TrapEmitter:
    """One code-generation function that emits a check able to trap."""

    emitter: str
    """``<module under vera/>:<function>`` — the function whose decision it
    is to emit the check, e.g. ``"wasm/operators.py:_emit_nat_sub_guard"``.
    Every :class:`EmittedCheck` names one of these keys."""

    kind: str
    """The :data:`TRAP_KINDS` entry a failing check reports."""

    obligations: tuple[str, ...]
    """The verifier obligation kinds this check is the runtime half of —
    what a Tier-3 discharge of one of them relies on.  Empty for a check no
    obligation describes: a resource limit such as heap exhaustion."""

    via: str
    """How the check traps: ``"signal"`` (:data:`TRAP_SIGNAL`),
    ``"contract"`` (:data:`CONTRACT_SIGNAL`), or ``"native:<instruction>"``
    for a WASM instruction that traps by itself."""

    span: str
    """What an :class:`EmittedCheck` from this emitter locates: the node its
    span is taken from."""

    per_site: bool = True
    """Whether each emission is recorded in ``CompileResult.emitted_checks``.
    False for what checks no value at a source site: a runtime function
    (the allocator) emitted once per module, and an entry point's exception
    boundary, emitted once per export."""


def _emitters(*rows: TrapEmitter) -> dict[str, TrapEmitter]:
    out: dict[str, TrapEmitter] = {}
    for row in rows:
        if row.emitter in out:  # pragma: no cover — table typo
            raise ValueError(f"trap emitter {row.emitter!r} declared twice")
        if row.kind not in TRAP_KINDS:  # pragma: no cover — table typo
            raise ValueError(f"{row.emitter}: unknown trap kind {row.kind!r}")
        out[row.emitter] = row
    return out


_VALUE = "the value expression the guard checks"
_OPERATION = "the expression performing the operation"

TRAP_EMITTERS: dict[str, TrapEmitter] = _emitters(
    # --- arithmetic ----------------------------------------------------
    TrapEmitter(
        "wasm/operators.py:_emit_overflow_guard", "overflow",
        ("int_overflow",), "signal", _OPERATION,
    ),
    TrapEmitter(
        "wasm/operators.py:_emit_nat_sub_guard", "nat_underflow",
        ("nat_sub",), "signal", _OPERATION,
    ),
    TrapEmitter(
        "wasm/operators.py:_translate_binary", "divide_by_zero",
        ("div_zero",), "native:i64.div_s i64.rem_s", _OPERATION,
    ),
    # The same `i64.div_s` also traps on the one quotient that leaves the
    # i64 range, `INT_MIN / -1` — a second condition of one instruction, so
    # a second entry on it wherever the divisor can hold -1's bits (a `@Nat`
    # division is `i64.div_s` too, reading 2^63 and 2^64 - 1 as the pair).
    TrapEmitter(
        "wasm/operators.py:_note_quotient_overflow", "overflow",
        ("int_overflow",), "native:i64.div_s", _OPERATION,
    ),
    TrapEmitter(
        "wasm/calls_math.py:_translate_abs", "overflow",
        ("int_overflow",), "signal", "the `abs(...)` call",
    ),
    # --- the @Int / @Nat boundary -------------------------------------
    TrapEmitter(
        "wasm/operators.py:_emit_nat_bind_guard", "nat_guard",
        ("nat_bind",), "signal", _VALUE,
    ),
    # A composite value's `Int` component coerced to a `Nat` component
    # (#1542's shape): its store's guard, or the walk of an opaque value or a
    # binder along every such component.  The runtime half of an obligation
    # kind no reader records yet, so `vera verify` reports each as W004
    # until #1695's obligation table gives it a row.
    TrapEmitter(
        "wasm/coercion.py:_emit_component_coercion", "nat_guard",
        ("component_coercion",), "signal",
        "the coerced value expression, or the binder the walk checks",
    ),
    # --- assertions and indexing --------------------------------------
    TrapEmitter(
        "wasm/operators.py:_translate_assert", "assertion_failed",
        ("assert",), "signal", "the `assert(...)` expression",
    ),
    TrapEmitter(
        "wasm/data.py:_translate_index_expr", "index_out_of_bounds",
        ("index_bounds",), "signal", "the index expression `arr[i]`",
    ),
    # A built-in's declared domain (#1480, #1978, #1502): its `requires`,
    # compiled at the call over the call's own arguments
    # (`WasmContext._lower_domain_call`), the one check of the domain.  It
    # reports through the contract channel, as a precondition does, except
    # `string_char_code`'s, which reports the index kind its sites carry.
    TrapEmitter(
        "wasm/calls.py:_domain_contract_trap", "contract_violation",
        ("call_pre",), "contract",
        "the call of a built-in whose domain is declared",
    ),
    TrapEmitter(
        "wasm/calls.py:_domain_index_trap", "string_index_out_of_bounds",
        ("call_pre",), "signal", "the `string_char_code(...)` call",
    ),
    # --- Float64 -> Int -------------------------------------------------
    TrapEmitter(
        "wasm/calls_math.py:_translate_float_to_int", "float_conversion",
        ("float_to_int_domain",), "signal", "the conversion call",
    ),
    TrapEmitter(
        "wasm/calls_math.py:_translate_floor", "float_conversion",
        ("float_to_int_domain",), "signal", "the conversion call",
    ),
    TrapEmitter(
        "wasm/calls_math.py:_translate_ceil", "float_conversion",
        ("float_to_int_domain",), "signal", "the conversion call",
    ),
    TrapEmitter(
        "wasm/calls_math.py:_translate_round", "float_conversion",
        ("float_to_int_domain",), "signal", "the conversion call",
    ),
    # --- contracts ------------------------------------------------------
    TrapEmitter(
        "codegen/contracts.py:_compile_preconditions", "contract_violation",
        ("requires", "call_pre"), "contract", "the `requires(...)` clause",
    ),
    TrapEmitter(
        "codegen/contracts.py:_compile_postconditions", "contract_violation",
        ("ensures",), "contract", "the `ensures(...)` clause",
    ),
    TrapEmitter(
        "codegen/contracts.py:_emit_refinement_check", "contract_violation",
        ("refine_bind",), "contract",
        "the guarded binding's value, or the refined type expression at a "
        "function boundary (a tuple component's or an element's guard there "
        "names its position in the check's path)",
    ),
    TrapEmitter(
        "codegen/contracts.py:_compile_decreases_entry", "contract_violation",
        ("decreases",), "contract", "the `decreases(...)` clause",
    ),
    TrapEmitter(
        "codegen/contracts.py:_dec_self_tail_prefix", "contract_violation",
        ("decreases",), "contract", "the `decreases(...)` clause",
    ),
    # --- runtime functions: one per module, no source site --------------
    TrapEmitter(
        "codegen/assembly.py:heap_trap", "heap_exhausted", (), "signal",
        "none: renders the trap of the allocator, `$alloc_with` (a request "
        "of 2 GiB or more, a "
        "refused `memory.grow`, the 2 GiB heap ceiling), of "
        "`$extend` (a value extended past the request limit, spec "
        "§12.5.2), and of the growth of the "
        "explicit stack a `decreases` rank walk keeps above the heap "
        "(`$dec_size_<T>`, #1883), runtime functions emitted once per "
        "module or once per measured type", per_site=False,
    ),
    TrapEmitter(
        "codegen/wasi.py:_emit_cabi_realloc", "heap_exhausted", (), "signal",
        "none: the WASI host-data arena is a runtime function",
        per_site=False,
    ),
    # --- entry points: one per export whose row declares `Exn<T>` ---------
    TrapEmitter(
        "codegen/functions.py:_exn_boundary", "uncaught_exception", (),
        "signal",
        "none: the export an entry point is called through, which catches an "
        "exception leaving it; it checks no value", per_site=False,
    ),
)


# =====================================================================
# The one rendering of a named trap
# =====================================================================

#: The import declaration a module carries when anything in it signals.
TRAP_IMPORT_WAT = (
    f'  (import "vera" "{TRAP_SIGNAL}" '
    f"(func $vera.{TRAP_SIGNAL} (param i32 i32 i32)))"
)


def signal_instructions(
    kind: str, ptr: int = 0, length: int = 0, marker: str = "",
    *, operands: tuple[str, str] | None = None,
) -> list[str]:
    """The instructions that raise trap *kind*: the signal, then the trap.

    The ONE place code generation writes the ``unreachable`` of a named
    check.  ``contract_violation`` goes through :data:`CONTRACT_SIGNAL` with
    the contract's text; every other kind through :data:`TRAP_SIGNAL` with
    its code and the check's own message (``ptr``/``length`` of an interned
    string, both zero for a kind whose sites carry none).  Callers splice
    the result where the trap belongs — inside the ``if`` that tests the
    check's condition — and raise the import's ``_needs_...`` flag beside
    the splice; ``WasmContext._emit_trap`` does both and records the check,
    passing the record's *marker* (:func:`check_marker`) for the signal's
    ``call`` to carry.  *operands* replaces the two constants with the
    instructions that push a message built at run time — the one message
    that is: an exception escaping an entry point, which quotes the value
    thrown.
    """
    row = TRAP_KINDS[kind]
    message = (list(operands) if operands is not None
               else [f"i32.const {ptr}", f"i32.const {length}"])
    if kind == "contract_violation":
        return [
            *message,
            f"call $vera.{CONTRACT_SIGNAL}{marker}",
            "unreachable",
        ]
    if not row.code:
        raise ValueError(f"trap kind {kind!r} is not raised by a signal")
    return [
        f"i32.const {row.code}",
        *message,
        f"call $vera.{TRAP_SIGNAL}{marker}",
        "unreachable",
    ]


def exit_instructions() -> list[str]:
    """The instructions that end a program at ``IO.exit``, its code on the
    stack: the signal, then the trap.

    The ONE place that decides how a program ends and which endings a clause
    of the module may intercept (spec §11.8.5, #2099).  Every host and every
    emitter of a ``try_table`` follows two rules:

    - the module ends the program, by a trap.  No clause of any kind catches
      a trap, on any host.  A host records what it is told and returns, and
      never throws to stop the program: a JavaScript engine offers what an
      import throws to every ``catch_all`` and ``catch_all_ref`` clause on
      the stack, and wasmtime offers it to none.  Under WASI 0.2 the host
      stops the component inside ``wasi:cli/exit``, which is a trap too;
    - a clause keeps only an exception it names by its tag.  A
      ``catch_all`` drops what it catches, so none is emitted.  Clean-up
      that must run on every exception goes under a ``catch_all_ref``
      whose landing runs straight to a ``throw_ref``.

    ``tests/test_exit_through_clauses_2099.py`` holds every corpus module to
    both.
    """
    return [f"call $vera.{EXIT_SIGNAL}", "unreachable"]


#: While a module is assembled, every recorded check carries this WAT block
#: comment on the instruction that IS the check — a signal's ``call``, a
#: native division — naming the record entry it came from.  The per-module
#: record is read back from the assembled text
#: (``CodeGenerator._assemble_emitted_checks``), which then strips the
#: comments: a check whose instructions were thrown away is not in the text,
#: and one spliced twice is in it twice, so the record holds exactly the
#: checks the module holds, in the function that holds them.  Always found
#: and stripped through :func:`find_check_markers` and
#: :func:`strip_check_markers`, never through this pattern alone.
CHECK_MARKER_RE = re.compile(r" \(;vera-check:(\d+);\)")

#: A marker, or one of the two WAT lexemes that can hold a marker's text
#: without being one: a string literal — a data segment holds the program's
#: strings, printable characters verbatim — and a line comment.  Matched
#: left to right, so each literal and comment is consumed whole and only a
#: marker outside them is seen (it alone sets group 1).
_WAT_MARKER_LEXEMES = re.compile(
    r'"(?:[^"\\]|\\.)*"|;;[^\n]*|' + CHECK_MARKER_RE.pattern)


def check_marker(check_id: int) -> str:
    """The marker of record entry *check_id* (see :data:`CHECK_MARKER_RE`)."""
    return f" (;vera-check:{check_id};)"


def find_check_markers(
    wat: str, start: int = 0, end: int | None = None,
) -> Iterator[re.Match[str]]:
    """Every record marker in ``wat[start:end]`` — none inside a string
    literal or a comment, whatever the program's own text spells.  The
    entry id is ``group(1)``."""
    for match in _WAT_MARKER_LEXEMES.finditer(
            wat, start, len(wat) if end is None else end):
        if match.group(1) is not None:
            yield match


def strip_check_markers(wat: str) -> str:
    """*wat* without its record markers, every string literal and comment
    left exactly as it was."""
    return _WAT_MARKER_LEXEMES.sub(
        lambda match: "" if match.group(1) is not None else match.group(0),
        wat)


def signal_call_pattern(kind: str) -> re.Pattern[str]:
    """A pattern matching the signal :func:`signal_instructions` renders for
    *kind*, whatever its indentation, line breaks or message pointer — the
    way a test or an instrument asks "does this module raise *kind*?"
    without restating the rendering."""
    if kind == "contract_violation":
        return re.compile(
            rf"i32\.const \d+\s+i32\.const \d+\s+call \$vera\.{CONTRACT_SIGNAL}\b")
    code = TRAP_KINDS[kind].code
    if not code:
        raise ValueError(f"trap kind {kind!r} is not raised by a signal")
    return re.compile(
        rf"i32\.const {code}\s+i32\.const \d+\s+i32\.const \d+\s+"
        rf"call \$vera\.{TRAP_SIGNAL}\b")


# =====================================================================
# Every other trap site, by why it is not named
# =====================================================================

@dataclass(frozen=True)
class InternalTrap:
    """An ``unreachable`` code generation emits with no signal before it."""

    site: str
    """``<module under vera/>:<function or table>`` holding the literal."""

    cause: str
    """The :data:`UNREACHABLE_CAUSES` key the generic paragraph names it by."""

    count: int
    """How many such ``unreachable`` literals the site holds for this cause."""

    note: str


#: Every ``unreachable`` that reaches the generic kind.  A new bare
#: ``unreachable`` anywhere in the code-generation package is a failure of
#: the static scan until it is either named through :func:`signal_instructions`
#: or entered here under one of the causes the generic paragraph lists.
INTERNAL_TRAPS: tuple[InternalTrap, ...] = (
    InternalTrap(
        "codegen/assembly.py:_emit_gc_collect", "compiler_bug", 1,
        "the shadow stack's chain of chunks ending before the chunk `$gc_sp` "
        "is in, which no push builds (#1719)",
    ),
    InternalTrap(
        "codegen/assembly.py:_emit_gc_assert_base", "compiler_bug", 1,
        "the VERA_GC_CHECK_MARKS invariant (a debugging knob)",
    ),
    InternalTrap(
        "codegen/wasi.py:_op_exit", "compiler_bug", 1,
        "after `wasi:cli/exit`, which never returns",
    ),
    InternalTrap(
        "wasm/context.py:_end_never", "compiler_bug", 1,
        "after an expression of type `Never` whose code does not already "
        "end where control stops, which does not complete (#1870)",
    ),
    InternalTrap(
        "codegen/core.py:_DROPPED_CLOSURE_BODY", "compiler_bug", 1,
        "the body of a closure whose enclosing function was dropped; its "
        "table slot survives and nothing can construct it",
    ),
    InternalTrap(
        "codegen/wasi.py:_emit_cabi_realloc", "compiler_bug", 1,
        "arena exhaustion in a component with no trap import, which "
        "performs no lowering that calls `cabi_realloc`",
    ),
    InternalTrap(
        "codegen/wasi.py:_write_or_trap", "wasi_io_failure", 1,
        "a failed blocking write to a standard stream",
    ),
    InternalTrap(
        "codegen/wasi.py:_serve_handle", "wasi_io_failure", 6,
        "the server world's request / response stream failures",
    ),
)

#: The ``unreachable`` literals that ARE a signal: the WASI adapter's
#: implementations of the two imports, which trap after writing the
#: message.  Named, so they neither need a roster cause nor reach the
#: generic kind.
SIGNAL_SITES: tuple[tuple[str, int], ...] = (
    ("codegen/wasi.py:_op_contract_fail", 1),
    ("codegen/wasi.py:_op_trap", 2),
)


@dataclass(frozen=True)
class NativeSite:
    """A WASM instruction that traps by itself, at one site."""

    site: str
    instruction: str
    count: int
    reason: str
    """Why it cannot trap (a safe site), or which kind it traps as."""

    kind: str | None = None
    """The trap kind a user-reachable native trap reports; None for a site
    that cannot trap."""

    emitter: str | None = None
    """The :data:`TRAP_EMITTERS` key that emits (and records) a
    user-reachable native trap; None for a safe site."""


#: Natively trapping instructions a user program reaches.  Each is named by
#: the host's own trap message rather than by a signal, and recorded as a
#: check by its emitter.
NATIVE_TRAP_SITES: tuple[NativeSite, ...] = (
    NativeSite(
        "wasm/inference.py:_ARITH_OPS", "i64.div_s", 1,
        "`/` over @Int / @Nat: a zero divisor traps as divide_by_zero, "
        "and `INT_MIN / -1` as overflow",
        kind="divide_by_zero", emitter="wasm/operators.py:_translate_binary",
    ),
    NativeSite(
        "wasm/inference.py:_ARITH_OPS", "i64.rem_s", 1,
        "`%` over @Int / @Nat: a zero divisor traps as divide_by_zero",
        kind="divide_by_zero", emitter="wasm/operators.py:_translate_binary",
    ),
)

#: Natively trapping instructions that cannot trap where they are emitted.
SAFE_NATIVE_SITES: tuple[NativeSite, ...] = (
    NativeSite(
        "wasm/operators.py:_ARITH_OPS_I32_BYTE", "i32.div_u", 1,
        "`@Byte` is not a numeric type (`vera.types.NUMERIC_TYPES`), so the "
        "checker refuses `/` on it and no user division lowers here",
    ),
    NativeSite(
        "wasm/operators.py:_ARITH_OPS_I32_BYTE", "i32.rem_u", 1,
        "`@Byte` is not a numeric type, so the checker refuses `%` on it",
    ),
    NativeSite(
        "wasm/operators.py:_emit_int_mul_guard", "i64.div_s", 1,
        "reached only when the left operand is neither 0 nor -1",
    ),
    NativeSite(
        "wasm/operators.py:_emit_euclidean", "i64.rem_s", 1,
        "the Euclidean quotient's remainder, of the operands the checked "
        "`i64.div_s` before it has divided: the divisor is not zero, and "
        "`INT_MIN rem_s -1` is 0",
    ),
    NativeSite(
        "wasm/calls_encoding.py:_translate_base64_encode", "i32.div_u", 1,
        "divides by the constant 3",
    ),
    NativeSite(
        "wasm/calls_encoding.py:_translate_base64_encode", "i32.rem_u", 1,
        "divides by the constant 3",
    ),
    NativeSite(
        "wasm/calls_strings.py:_to_string_core", "i64.rem_u", 1,
        "divides by the constant 10",
    ),
    NativeSite(
        "wasm/calls_strings.py:_to_string_core", "i64.div_u", 1,
        "divides by the constant 10",
    ),
    NativeSite(
        "wasm/calls_math.py:_trunc_after_domain_check", "i64.trunc_f64_s", 1,
        "preceded by the [-2^63, 2^63) domain check whose failure its "
        "caller signals as float_conversion",
    ),
    NativeSite(
        "codegen/functions.py:_exn_boundary_digits", "i64.div_u", 2,
        "divides by the constant 10",
    ),
    NativeSite(
        "codegen/functions.py:_exn_boundary_digits", "i64.rem_u", 1,
        "divides by the constant 10",
    ),
    NativeSite(
        "codegen/wasi.py:_op_time", "i64.div_u", 1,
        "divides by the constant 10^6",
    ),
    NativeSite(
        "codegen/assembly.py:_gc_grow_heap", "i64.div_u", 1,
        "divides by the growth rule's constant denominator "
        "(`GC_FREE_FRACTION`), which is not zero",
    ),
    NativeSite(
        "codegen/wasi.py:_op_random_int", "i64.rem_u", 2,
        "a zero range (the full 2^64 span) returns before either remainder",
    ),
)

#: The emitter of a built-in's domain check, by the trap kind its record
#: reports (`vera.builtins.Domain.kind`): the rows above.
DOMAIN_CHECK_EMITTERS: dict[str, str] = {
    "contract_violation": "wasm/calls.py:_domain_contract_trap",
    "string_index_out_of_bounds": "wasm/calls.py:_domain_index_trap",
}


@dataclass(frozen=True)
class NarrowingSite:
    """An ``i32.wrap_i64`` code generation emits by hand, at one site."""

    site: str
    count: int
    reason: str
    """Why the value is below 2^32 where it is narrowed (a safe site), or
    what it reduces modulo 2^32 (a known defect)."""

    issue: int | None = None
    """The issue that tracks a known defect; None for a safe site."""


#: The one emitter that narrows a 64-bit index no declared clause bounds to
#: 32 bits (#1502): it compares the value with its bound in i64 and raises
#: the caller's trap row before it wraps, so nothing is ever reduced modulo
#: 2^32.  Every other ``i32.wrap_i64`` sits at a site below.
NARROWING_EMITTER = "wasm/context.py:_narrow_to_i32"

#: The reason of a narrowing a built-in's declared domain makes exact: the
#: clause, compiled at the call over the same values, runs before the
#: built-in's translation does (`WasmContext._lower_domain_call`), on every
#: path, proved or not.
_BY_THE_DOMAIN = (
    "held below 2^32 by the built-in's declared domain, which the call "
    "checks over the same values before the translation runs "
    "(`_lower_domain_call`): "
)

#: The sites that narrow by hand a value that is not a size, or a value
#: something before it has bounded below 2^32, each with its reason.  A new
#: raw ``i32.wrap_i64`` fails `tests/test_named_traps_1479.py` until it is
#: routed through :data:`NARROWING_EMITTER` or entered here.
SAFE_NARROWING_SITES: tuple[NarrowingSite, ...] = (
    NarrowingSite(
        "wasm/calls_strings.py:_translate_from_char_code", 1,
        _BY_THE_DOMAIN + "the code point, below 128 (spec §9.6.14)",
    ),
    NarrowingSite(
        "wasm/calls_strings.py:_translate_char_code", 1,
        _BY_THE_DOMAIN + "the index, in [0, string_length(s))",
    ),
    NarrowingSite(
        "wasm/calls_strings.py:_translate_string_repeat", 1,
        _BY_THE_DOMAIN + "the size `string_length(s) * n`, below 2^31",
    ),
    NarrowingSite(
        "wasm/calls_strings.py:_translate_pad", 1,
        _BY_THE_DOMAIN + "the target, read only where the fill is not "
        "empty, and there below 2^31",
    ),
    NarrowingSite(
        "wasm/calls_arrays.py:_translate_array_range", 1,
        _BY_THE_DOMAIN + "the element count, below 2^28",
    ),
    NarrowingSite(
        "codegen/assembly.py:_GC_GROW_TO", 1,
        "a count of pages, below 2^17: the end it grows to is a heap end "
        "below 2^32 (`$heap_ptr` below 2^31 plus a request below 2^31 + 8, "
        "or the growth rule's end clamped to `HEAP_CEILING`) plus the mark "
        "bitmap's room for it, a 64th of it",
    ),
    NarrowingSite(
        "codegen/assembly.py:_ALLOC_N", 1,
        "a request `$alloc_n` has just compared with `ALLOC_REQUEST_LIMIT` "
        "in i64: only one below 2^31 is narrowed, and any other is passed "
        "as the limit itself, which `$alloc` refuses (#1502)",
    ),
    NarrowingSite(
        "codegen/assembly.py:_emit_gc_collect", 1,
        "the mark bitmap's bytes, `$gc_heap_need($heap_ptr) - $heap_ptr`: "
        "a 64th of a heap below 2^31, so below 2^25",
    ),
    NarrowingSite(
        "wasm/calls_strings.py:_clamp_i64_to_range_then_wrap", 1,
        "an index clamped in i64 to [0, max] on the instructions before, "
        "max a string or array length, below 2^31 (#475)",
    ),
    NarrowingSite(
        "wasm/calls_strings.py:_to_string_core", 1,
        "a decimal digit, `n rem_u 10`",
    ),
    NarrowingSite(
        "codegen/functions.py:_exn_boundary_digits", 1,
        "a decimal digit, `n rem_u 10`",
    ),
    NarrowingSite(
        "wasm/calls_math.py:_translate_int_to_byte", 1,
        "a byte: the store runs only on the branch where the value's 0 to "
        "255 range, tested in i64, held",
    ),
    NarrowingSite(
        "codegen/wasi.py:_serve_handle", 1,
        "an HTTP status, which `vera_response` holds to 200 to 599",
    ),
    NarrowingSite(
        "codegen/wasi.py:_op_random_bool", 1,
        "a random word's low bit, masked with `i64.and 1` before",
    ),
    NarrowingSite(
        "codegen/functions.py:_compile_fn", 1,
        "a `@Byte` body read at i64 width, an integer literal, which E149 "
        "holds to 0 to 255",
    ),
    NarrowingSite(
        "codegen/closures.py:_compile_lifted_closure", 1,
        "a `@Byte` closure body's integer literal, which E149 holds to "
        "0 to 255",
    ),
    NarrowingSite(
        "codegen/contracts.py:_compile_decreases_entry", 2,
        "an ADT measure's pointer and its saved baseline: i32 pointers the "
        "measure widened to i64",
    ),
    NarrowingSite(
        "codegen/contracts.py:_dec_self_tail_prefix", 2,
        "an ADT measure's pointer and its saved baseline: i32 pointers the "
        "measure widened to i64",
    ),
    NarrowingSite(
        "wasm/hamt.py:_digit", 1,
        "a hash word shifted right, masked to its 5-bit digit with "
        "`i32.and 31` after",
    ),
    NarrowingSite(
        "wasm/hamt.py:_hash_word", 2,
        "a `String` key's word, which packs the i32 pointer and the i32 "
        "length the module stored: each half is 32 bits wide",
    ),
    NarrowingSite(
        "wasm/hamt.py:_key_equal", 2,
        "a `String` key's word, which packs the i32 pointer and the i32 "
        "length the module stored: each half is 32 bits wide",
    ),
    NarrowingSite(
        "wasm/float_parse.py:_CMP", 1,
        "the low bit of a double's bits, masked with `i32.and 1` after "
        "(ties to even)",
    ),
    NarrowingSite(
        "wasm/float_parse.py:_ENTRY_TAIL", 3,
        "a double's biased exponent (`bits >> 52`, 11 bits), a decimal "
        "exponent the instructions before hold between -324 and 310, and an "
        "`i64.clz` count (0 to 64)",
    ),
    NarrowingSite(
        "wasm/float_print.py:_WRITE", 2,
        "a double's biased exponent (`bits >> 52` of its absolute value, "
        "11 bits) and an `i64.clz` count (0 to 64)",
    ),
)

#: The raw narrowings that reduce a value modulo 2^32 where the language
#: says they must not.  Each names the issue that tracks it; an entry here
#: is a known defect, not a design.
KNOWN_NARROWING_DEFECTS: tuple[NarrowingSite, ...] = ()


#: Natively trapping instructions a user program reaches that trap where
#: the language says they must not.  Each names the issue that tracks it;
#: an entry here is a known defect, not a design.  Each is still recorded as
#: a check by its emitter, as a :data:`NATIVE_TRAP_SITES` entry is: a trap is
#: read against the checks the module's record holds, so a site missing
#: from it would be read as one of the others (`vera test --distrust`).
KNOWN_TRAP_DEFECTS: tuple[NativeSite, ...] = ()

#: Every ``throw`` and ``throw_ref`` code generation emits.  A thrown
#: exception that no ``handle[Exn<T>]`` catches leaves the entry point it was
#: called through, and the engine alone would report only that an exception
#: was thrown; so every export whose effect row declares ``Exn<T>`` is called
#: through the boundary :data:`TRAP_EMITTERS` lists, which names it
#: ``uncaught_exception``.  A new ``throw`` is a failure of the static scan
#: until it is entered here.
THROW_SITES: tuple[NativeSite, ...] = (
    NativeSite(
        "wasm/calls.py:_translate_call", "throw", 1,
        "a bare `throw(...)`: caught by the nearest `handle[Exn<T>]`, or "
        "named by the boundary of the entry point it escapes",
        kind="uncaught_exception", emitter="codegen/functions.py:_exn_boundary",
    ),
    NativeSite(
        "wasm/calls.py:_translate_qualified_call", "throw", 1,
        "a qualified `Exn.throw(...)`: caught by the nearest "
        "`handle[Exn<T>]`, or named by the boundary of the entry point it "
        "escapes",
        kind="uncaught_exception", emitter="codegen/functions.py:_exn_boundary",
    ),
    NativeSite(
        "wasm/calls_handlers.py:_translate_handle_state", "throw_ref", 1,
        "a `handle[State<T>]` throwing on the exception that left its body, "
        "once its cell is popped (#2096): caught by the nearest "
        "`handle[Exn<T>]`, or named by the boundary of the entry point it "
        "escapes; its operand is the reference just caught, never null",
        kind="uncaught_exception", emitter="codegen/functions.py:_exn_boundary",
    ),
)

#: The WASM instructions that trap by themselves on an operand, which the
#: static scan looks for.  Memory accesses and `call_indirect` trap only on
#: a compiler or runtime bug and are out of its scope; a ``throw`` has its
#: own census, :data:`THROW_SITES`.
NATIVE_TRAPPING_INSTRUCTIONS: frozenset[str] = frozenset({
    "i32.div_s", "i32.div_u", "i32.rem_s", "i32.rem_u",
    "i64.div_s", "i64.div_u", "i64.rem_s", "i64.rem_u",
    "i32.trunc_f32_s", "i32.trunc_f32_u", "i32.trunc_f64_s",
    "i32.trunc_f64_u", "i64.trunc_f32_s", "i64.trunc_f32_u",
    "i64.trunc_f64_s", "i64.trunc_f64_u",
})


# =====================================================================
# How each host names a native trap
# =====================================================================

#: wasmtime's trap reason, as a lower-cased substring, to the kind it is —
#: first match wins (wasmtime and the WASI 0.2 host).  "integer overflow" is
#: also what wasmtime says for a truncation past its range or of an
#: infinity, so a host that can read the trapping instruction consults it
#: first (:func:`native_trap_kind`).  An exception leaving an export no
#: exception boundary wraps has two texts: "thrown Wasm exception" is
#: wasmtime 50's whole statement of it, with no trap code, and from 51 a
#: component call says "uncaught exception propagated out of component".
WASMTIME_NATIVE_TRAPS: tuple[tuple[str, str], ...] = (
    ("thrown wasm exception", "uncaught_exception"),
    ("uncaught exception propagated out of component", "uncaught_exception"),
    ("integer divide by zero", "divide_by_zero"),
    ("invalid conversion to integer", "float_conversion"),
    ("out of bounds memory access", "out_of_bounds"),
    ("call stack exhausted", "stack_exhausted"),
    ("unreachable", "unreachable"),
    ("integer overflow", "overflow"),
)

#: wasmtime's structured trap code (the ``wasmtime.TrapCode`` member's name)
#: to the kind it is — read before any text wherever the host has it (the
#: core runtime), so no program text can decide the kind.  Two spellings of
#: the unreachable code cover the wasmtime-py releases in use.
#: ``UNCAUGHT_EXCEPTION`` is ``TrapCode``'s member for an exception nothing
#: caught: wasmtime 50.0.1 gives the trap of a thrown exception no code, but
#: where a code is found no text is read, so a trap carrying this one would
#: be ``unknown`` without the entry.
WASMTIME_TRAP_CODES: dict[str, str] = {
    "UNCAUGHT_EXCEPTION": "uncaught_exception",
    "INTEGER_DIVISION_BY_ZERO": "divide_by_zero",
    "INTEGER_OVERFLOW": "overflow",
    "BAD_CONVERSION_TO_INTEGER": "float_conversion",
    "MEMORY_OUT_OF_BOUNDS": "out_of_bounds",
    "STACK_OVERFLOW": "stack_exhausted",
    "UNREACHABLE": "unreachable",
    "UNREACHABLE_CODE_REACHED": "unreachable",
}

#: V8's ``WebAssembly.RuntimeError`` message to the kind it is (the browser
#: runtime).  A ``RangeError`` from call-stack exhaustion is
#: ``stack_exhausted`` there, whatever its message.  V8 gives every
#: truncation trap its own message, so it needs no instruction.
BROWSER_NATIVE_TRAPS: tuple[tuple[str, str], ...] = (
    ("divide by zero", "divide_by_zero"),
    ("remainder by zero", "divide_by_zero"),
    ("divide result unrepresentable", "overflow"),
    ("float unrepresentable in integer range", "float_conversion"),
    ("memory access out of bounds", "out_of_bounds"),
    ("unreachable", "unreachable"),
)

#: The opcode of every natively trapping instruction (WebAssembly core
#: specification, binary format, numeric instructions), so a host that
#: reports WHERE a trap happened can say which instruction it was: wasmtime
#: gives the trapping frame's offset into the module (core runtime) or the
#: component binary (WASI 0.2 host).
NATIVE_TRAP_OPCODES: dict[int, str] = {
    0x6D: "i32.div_s", 0x6E: "i32.div_u", 0x6F: "i32.rem_s", 0x70: "i32.rem_u",
    0x7F: "i64.div_s", 0x80: "i64.div_u", 0x81: "i64.rem_s", 0x82: "i64.rem_u",
    0xA8: "i32.trunc_f32_s", 0xA9: "i32.trunc_f32_u",
    0xAA: "i32.trunc_f64_s", 0xAB: "i32.trunc_f64_u",
    0xAE: "i64.trunc_f32_s", 0xAF: "i64.trunc_f32_u",
    0xB0: "i64.trunc_f64_s", 0xB1: "i64.trunc_f64_u",
}


def native_trap_kind(
    reason: str,
    instruction: str | None,
    table: tuple[tuple[str, str], ...],
    code: str | None = None,
) -> str | None:
    """The kind of a trap the WASM engine raised itself, from — in order —
    the *instruction* that trapped, where the host can report it; the
    engine's structured trap *code* (a ``WASMTIME_TRAP_CODES`` key), where it
    has one — and then nothing else; and otherwise its *reason*
    (lower-cased, the engine's own words only, matched against *table*,
    first match wins).

    A float-to-integer truncation traps only on a value it cannot convert:
    NaN, an infinity, or a finite value past its target range.  That is a
    ``float_conversion`` whatever the engine calls it, and wasmtime calls the
    last two "integer overflow", the reason it also gives ``INT_MIN / -1``;
    the instruction is what tells them apart.  ``None`` for a reason no row
    matches.
    """
    if instruction is not None and ".trunc_" in instruction:
        return "float_conversion"
    if code is not None:
        # The code is the engine's own statement of what happened; where
        # there is one, no text is read at all.
        return WASMTIME_TRAP_CODES.get(code)
    for needle, kind in table:
        if needle in reason:
            return kind
    return None


@dataclass(frozen=True)
class NativeTrapCondition:
    """One way a natively trapping instruction traps by itself."""

    instruction: str
    condition: str
    """What makes it trap, in words."""

    operands: tuple[str, ...]
    """WAT instructions that push operands making it trap that way."""

    kind: str
    """The trap kind that is."""


_NATIVE_SHAPE = re.compile(r"^(i32|i64)\.(div|rem|trunc)_(?:(f32|f64)_)?([su])$")


def native_trap_conditions(instruction: str) -> tuple[NativeTrapCondition, ...]:
    """Every way *instruction* traps by itself, derived from its name under
    WebAssembly's semantics: integer division and remainder trap on a zero
    divisor, signed division also on the one quotient that overflows
    (``INT_MIN / -1``), and a truncation on NaN, on an infinity and on a
    finite value past its target range.  Raises for an instruction outside
    those families, so a trapping instruction nothing here can derive is a
    failure rather than a silent gap."""
    shape = _NATIVE_SHAPE.match(instruction)
    if shape is None:
        raise ValueError(f"no trap conditions known for {instruction!r}")
    result, op, source, sign = shape.groups()
    bits = 32 if result == "i32" else 64

    def cond(what: str, operands: tuple[str, ...], kind: str,
             ) -> NativeTrapCondition:
        return NativeTrapCondition(instruction, what, operands, kind)

    if op in ("div", "rem"):
        out = [cond("a zero divisor",
                    (f"{result}.const 1", f"{result}.const 0"),
                    "divide_by_zero")]
        if op == "div" and sign == "s":
            out.append(cond("the one quotient that overflows",
                            (f"{result}.const {-(2 ** (bits - 1))}",
                             f"{result}.const -1"), "overflow"))
        return tuple(out)
    past = 2 ** (bits - 1) if sign == "s" else 2 ** bits
    return (
        cond("NaN", (f"{source}.const nan",), "float_conversion"),
        cond("an infinity", (f"{source}.const inf",), "float_conversion"),
        cond("a finite value past its range", (f"{source}.const {past}",),
             "float_conversion"),
    )


def browser_trap_table() -> dict[str, object]:
    """The browser runtime's copy of the kind table, as JSON-ready data.

    ``vera/browser/runtime.mjs`` carries this between its generated-table
    markers; ``tests/test_named_traps_1479.py`` regenerates it and requires
    the file to hold exactly this, so the browser cannot name a trap
    differently from wasmtime and the WASI host.
    """
    return {
        "kinds": {
            name: {
                "code": kind.code,
                "description": kind.description,
                "fix": kind.fix,
                "siteMessage": kind.site_message,
            }
            for name, kind in sorted(TRAP_KINDS.items())
        },
        "native": [list(pair) for pair in BROWSER_NATIVE_TRAPS],
    }


def _validate() -> None:
    """Import-time consistency of the tables above."""
    if set(NATIVE_TRAP_OPCODES.values()) != NATIVE_TRAPPING_INSTRUCTIONS:
        raise ValueError(
            "NATIVE_TRAP_OPCODES and NATIVE_TRAPPING_INSTRUCTIONS disagree")
    for instruction in NATIVE_TRAPPING_INSTRUCTIONS:
        native_trap_conditions(instruction)
    cause_keys = {cause.key for cause in UNREACHABLE_CAUSES}
    for entry in INTERNAL_TRAPS:
        if entry.cause not in cause_keys:
            raise ValueError(
                f"{entry.site}: cause {entry.cause!r} is not one the generic "
                "unreachable paragraph names")
    for site in (*NATIVE_TRAP_SITES, *KNOWN_TRAP_DEFECTS):
        if site.kind not in TRAP_KINDS:
            raise ValueError(f"{site.site}: unknown trap kind {site.kind!r}")
    # Every natively trapping site a program reaches is recorded by its
    # emitter, so the per-module record holds every trap an obligation can
    # describe — a known defect's included.
    for site in (*NATIVE_TRAP_SITES, *KNOWN_TRAP_DEFECTS, *THROW_SITES):
        if site.emitter not in TRAP_EMITTERS:
            raise ValueError(f"{site.site}: unknown emitter {site.emitter!r}")
        if TRAP_EMITTERS[site.emitter].kind != site.kind:
            raise ValueError(
                f"{site.site}: kind {site.kind!r} is not its emitter's")


_validate()


# =====================================================================
# The per-module record
# =====================================================================

@dataclass(frozen=True)
class EmittedCheck:
    """One check a compiled module contains (``CompileResult.emitted_checks``).

    Entered by the emitter as it emits the check, whose instruction carries
    the entry's marker (:data:`CHECK_MARKER_RE`); listed once for every copy
    of the marker the assembled module holds, under the function holding it
    — so a check that never reaches the module is not listed, and one
    spliced twice is listed twice.  A generic body monomorphised N times
    contributes N entries sharing one span, one per clone; the ``function``
    field tells them apart.
    """

    emitter: str
    """The :data:`TRAP_EMITTERS` key of the function that emitted it."""

    kind: str
    """The trap kind a failing check reports (from the emitter's row)."""

    obligations: tuple[str, ...]
    """The verifier obligation kinds it is the runtime half of (from the
    emitter's row)."""

    function: str
    """The emitted WASM function it sits in: a declaration's symbol, a
    monomorphised clone's (``f$Int``), or a lifted closure's
    (``anon_3``)."""

    line: int
    """1-based line of the span start, or 0 when the emitter was handed no
    node (see :attr:`TrapEmitter.span`)."""

    column: int
    end_line: int
    end_column: int

    file: str | None
    """The source file the span lines in: the declaring module's for an
    imported body, the entry file's otherwise.  None inside a prelude or
    built-in function, whose spans point into synthetic source."""

    prelude: bool
    """Whether the check sits inside a prelude / built-in function the user
    did not write."""

    path: tuple[str, ...] = ()
    """Where, inside the value the span's node stands for, the checked
    value sits: empty for that value itself, else one step per level, a
    tuple component as ``"Tuple.<k>"`` and a container element as its
    position's kind (``"array element"``, ``"map value"``, ...).  Set by a
    signature's guards, whose checks all stand at the signature's type: the
    top-level predicate, each component's and each element's are told apart
    by their path."""

    row: int | None = None
    """The obligation table row the check is the runtime half of
    (:class:`vera.obligations.table.Row`, by its id; #1695): code
    generation records a check by its row.  ``None`` for the check of a
    generated helper shared by every rendering of its type (a recursive
    data type's ``$show_<type>`` truncation, #1482), which belongs to no
    one call and carries no span either, and for a record built outside a
    compile."""

    def to_dict(self) -> dict[str, object]:
        """A JSON-compatible form (field names as keys)."""
        return {
            "emitter": self.emitter,
            "kind": self.kind,
            "obligations": list(self.obligations),
            "function": self.function,
            "line": self.line,
            "column": self.column,
            "end_line": self.end_line,
            "end_column": self.end_column,
            "file": self.file,
            "prelude": self.prelude,
            "path": list(self.path),
            "row": self.row,
        }
