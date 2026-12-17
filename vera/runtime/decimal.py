"""Decimal effect host bindings (§9.6).

Extracted from `execute()` in `vera/codegen/api.py` (#421).  Decimal is the one
host family that keeps a value-typed Python store (`decimal_store`, created in
`execute()` so the shared `host_decref_handle` GC hook can close over it);
`register_decimal` registers it in `host_store_refs` and wires the ops.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from typing import TypeVar
from decimal import (
    MAX_EMAX,
    MAX_PREC,
    MIN_EMIN,
    ROUND_HALF_EVEN,
    ROUND_HALF_UP,
    Clamped,
    DecimalException,
    DivisionByZero,
    Inexact,
    InvalidOperation,
    Overflow,
    Rounded,
    Subnormal,
    Underflow,
)
from decimal import Context as PyContext
from decimal import Decimal as PyDecimal

import wasmtime

from vera.runtime import RuntimeInvariantError
from vera.runtime.boundary import HostRefusal
from vera.runtime.heap import (
    _WRAP_KIND_DECIMAL,
    _alloc_option_none,
    _alloc_option_some_i32,
    _alloc_ordering,
    _alloc_string,
    _read_wasm_string,
    _wrap_handle,
)

# The spec §9.7.2 ``decimal_from_string`` grammar (#856 / PR #877):
# ASCII finite decimals only — no special values (NaN / Infinity /
# sNaN), no digit-group underscores, no non-ASCII digits — applied
# after stripping surrounding whitespace, with the exponent token
# bounded to |exp| <= 999999 (the context's Emax/Emin floor; a literal
# beyond it could never participate in any operation without
# overflowing — CR finding 3518083324, where the browser's parseInt
# silently rounded a beyond-MAX_SAFE_INTEGER exponent while this host
# stored it exactly).  Both runtimes pre-validate with this exact
# grammar (the browser runtime's ``DEC_RE`` + ``decExpTokenInRange``
# in ``runtime.mjs`` recognise the same language), so the accepted
# domain is defined by the spec, not by whatever the host decimal
# library happens to parse (DESIGN.md: explicit over implicit).
_DECIMAL_STRING_RE = re.compile(
    r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?"
)
_DECIMAL_EXP_TOKEN_MAX = 999999


def _exp_token_in_range(token: str) -> bool:
    """Whether an exponent token's value is at most 999999 in magnitude,
    read from its digits: a token of any length is bounded without
    converting it to an integer, which Python refuses past 4,300 digits
    (#1502).  The browser's ``decExpTokenInRange`` reads it the same way."""
    digits = token.lstrip("+-").lstrip("0")
    return len(digits) < 7 and int(digits or "0") <= _DECIMAL_EXP_TOKEN_MAX


# The whitespace §9.7.2 says the grammar is applied "after ignoring
# surrounding whitespace", stated explicitly rather than inherited from
# ``str.strip`` (#1303 review).  Bare ``strip()`` takes Python's whole
# Unicode notion — U+001C..U+001F, U+0085, U+00A0, the Unicode space
# separators — while the browser's ``String.prototype.trim`` takes a
# DIFFERENT set that includes U+FEFF and excludes the first two groups,
# so the accepted domain diverged in both directions.  This is the set
# ``string_is_whitespace`` already tests (spec §9.6.22), which is the one the
# language has: tab, LF, VT, FF, CR, space.
_ASCII_WS = "\t\n\v\f\r "

_T = TypeVar("_T")

# Spec §9.7.2 (#1978): addition, subtraction, multiplication, negation and
# absolute value are exact, and division alone rounds, to 28 significant
# digits, a tie away from zero.  A result is held where its adjusted
# exponent (the exponent of its first digit) lies in the library's range,
# ``MIN_EMIN`` to ``MAX_EMAX``; outside it the operation stops with
# ``_range_message``, the browser's message too.
#
# The exact operations run at the library's largest precision, so nothing
# a host can store is rounded; every signal that would alter a result is a
# trap (an exponent past the range, a subnormal, a clamped zero, a rounding),
# and each of them means the result is outside the range: the explicit
# check after the operation states the bound itself, and catches the zero
# the library would have held below ``MIN_EMIN`` without a signal.  Past the
# digits the host can allocate the library raises ``MemoryError``, which is
# ``_digits_message``: where that happens is this host's memory, and the
# browser's is its BigInt limit (the two are not the same; no limit is
# declared).
_DECIMAL_EXACT_CTX = PyContext(
    prec=MAX_PREC, rounding=ROUND_HALF_EVEN, Emax=MAX_EMAX, Emin=MIN_EMIN,
    traps=[Clamped, DivisionByZero, Inexact, InvalidOperation, Overflow,
           Rounded, Subnormal, Underflow],
)

#: Division: 28 significant digits, a tie away from zero (``ROUND_HALF_UP``,
#: the rule ``round`` and ``decimal_round`` take, spec §9.7.2).  A rounding
#: is the rule here, so only the signals that move a result out of the
#: range are traps.  ``divide`` runs it over operands moved to an adjusted
#: exponent of 0, where no bound is near, so none of those signals is
#: raised by a quotient the range holds.
_DECIMAL_DIV_CTX = PyContext(
    prec=28, rounding=ROUND_HALF_UP, Emax=MAX_EMAX, Emin=MIN_EMIN,
    traps=[Clamped, DivisionByZero, InvalidOperation, Overflow, Subnormal,
           Underflow],
)


def _shifted(d: PyDecimal, by: int) -> PyDecimal:
    """*d* times ``10^by``, exactly: the same digits, the exponent moved,
    built in no context."""
    sign, digits, exponent = d.as_tuple()
    # No Decimal is a NaN or an infinity (spec §9.7.2).
    assert isinstance(exponent, int)  # noqa: S101
    return PyDecimal((sign, digits, exponent + by))


def divide(a: PyDecimal, b: PyDecimal) -> PyDecimal:
    """``a / b`` (*b* not zero) to 28 significant digits, written as the
    library writes it, for a quotient of any exponent: rounded first, and
    the rounded quotient's exponent left for ``checked`` to test against the
    range (spec §9.7.2).

    The library's own division tests the range before it rounds: a quotient
    whose exact value is just below ``10^MIN_EMIN`` is subnormal to it, and
    traps, where 28 digits round it up to ``1.000…E-999999999999999999``, a
    value the range holds and the browser returns.  So the operands are
    moved to an adjusted exponent of 0, divided there, and the quotient
    moved back.  Moving both by a power of ten moves the quotient, its
    rounding and its ideal exponent by the difference and changes nothing
    else, so every quotient away from the bounds is what the library gives.
    """
    shift_a, shift_b = a.adjusted(), b.adjusted()
    q = _DECIMAL_DIV_CTX.divide(_shifted(a, -shift_a), _shifted(b, -shift_b))
    return _shifted(q, shift_a - shift_b)


def _range_message(op: str) -> str:
    return (f"{op}: the result's exponent is outside the range a Decimal "
            f"holds (its adjusted exponent must be between {MIN_EMIN} and "
            f"{MAX_EMAX}, spec §9.7.2)")


def _digits_message(op: str) -> str:
    return (f"{op}: the exact result has more digits than this host can "
            "hold (spec §9.7.2)")


def within_memory(op: str, compute: Callable[[], _T]) -> _T:
    """*compute*'s result, or, where the host cannot allocate the digits it
    needs, the operation's named refusal (``_digits_message``, a
    :class:`HostRefusal` that reaches the program as a ``host_error``, and
    that no failure-valued import turns into ``None``), never a bare
    ``MemoryError``.  Every native operation whose work grows with its
    operands' digits runs inside it: construction from text, printing,
    conversion to a float, comparison, and (through ``checked``) every
    operation that returns a Decimal.  ``decimal_from_int`` and
    ``decimal_from_float`` build a value of at most twenty-odd digits, and
    do not."""
    try:
        return compute()
    except MemoryError:
        raise HostRefusal(_digits_message(op)) from None


def checked(op: str, compute: Callable[[], PyDecimal]) -> PyDecimal:
    """*compute*'s result where a Decimal holds it, else the operation's
    named refusal (a :class:`HostRefusal`, which reaches the program as a
    ``host_error`` with this message), never the library's own exception."""
    try:
        d = within_memory(op, compute)
    except DecimalException:
        raise HostRefusal(_range_message(op)) from None
    if not MIN_EMIN <= d.adjusted() <= MAX_EMAX:
        raise HostRefusal(_range_message(op))
    return d


def from_text(s: str) -> PyDecimal | None:
    """``decimal_from_string``'s value of *s* (whitespace already stripped):
    the exact value written, or ``None`` outside the spec §9.7.2 grammar or
    the exponent token's bound.

    The grammar is checked first, so the accepted domain is the browser's
    exactly (the library alone also reads NaN, Infinity, sNaN, ``1_000`` and
    non-ASCII digits).  The exponent token is bounded by its digits, and
    then written as its value (at most six digits) before the library reads
    the text: the library's pure-Python implementation, used where its C
    one is not built, converts the token with ``int()``, which stops at
    4,300 digits, where the C one reads ``1e`` and 5,000 zeros as ``1``."""
    m = _DECIMAL_STRING_RE.fullmatch(s)
    if m is None:
        return None
    exp_tok = m.group(1)
    if exp_tok is not None:
        if not _exp_token_in_range(exp_tok):
            return None
        sign = "-" if exp_tok.startswith("-") else ""
        s = s[:m.start(1)] + sign + (exp_tok.lstrip("+-").lstrip("0") or "0")
    text = s
    try:
        return within_memory("decimal_from_string", lambda: PyDecimal(text))
    except InvalidOperation:
        # Unreachable for grammar-conforming text; kept as a guard.
        return None


#: The significant digits a `decimal_round` result is written with at most
#: when it is rescaled to its places (spec §9.7.2): the context precision.
_ROUND_RESCALE_DIGITS = 28


def _increment(digits: tuple[int, ...]) -> tuple[int, ...]:
    """A coefficient's digits plus one, carrying."""
    out = list(digits)
    i = len(out) - 1
    while i >= 0 and out[i] == 9:
        out[i] = 0
        i -= 1
    if i < 0:
        out.insert(0, 1)
    else:
        out[i] += 1
    return tuple(out)


def round_places(d: PyDecimal, places: int) -> PyDecimal:
    """``decimal_round(d, places)`` (spec §9.7.2, #1978): the multiple of
    ``10^-places`` nearest to *d*, a tie away from zero, for every
    *places*, negative ones included (``15`` to ``-1`` places is ``20``).

    Exact digit arithmetic on the coefficient, in no context: the host's
    default context takes a tie to the even neighbour and limits a
    quantize to 28 digits, neither of which is the rule.  A tie away from
    zero rounds the magnitude up exactly where the first dropped digit is
    5 or more.  The result is then written with ``places`` digits after
    the point (none for a negative *places*) where that takes at most 28
    digits, counted from the first nonzero digit (from the units digit for
    a zero), and otherwise keeps the exponent it has, which is the
    operand's or ``-places`` where it rounded; the value is the same
    either way.  So no *places* an ``Int`` holds makes an exponent a
    Decimal cannot hold.  The browser's ``decRoundPlaces`` is the same
    function over its scaled-BigInt store.
    """
    sign, coefficient, exponent = d.as_tuple()
    # No Decimal is a NaN or an infinity (spec §9.7.2): every one is finite,
    # so its exponent is an integer.
    assert isinstance(exponent, int)  # noqa: S101
    digits = tuple(coefficient)
    target = -places
    if exponent < target:
        drop = target - exponent
        if drop > len(digits):
            # Every digit dropped, and the first dropped one is a zero.
            digits = (0,)
        else:
            kept = digits[:len(digits) - drop]
            up = digits[len(digits) - drop] >= 5
            digits = _increment(kept) if up else (kept or (0,))
        exponent = target
    scale = target if places >= 0 else 0
    if not any(digits):
        # A zero is written from its units digit: ``0`` for a negative
        # *places*, ``0.000`` (``places + 1`` digits) otherwise.  Past 28
        # it keeps its exponent, as every other value does, which is the
        # operand's or the rounding target's and so one a Decimal holds:
        # a scale of ``-places`` for any ``places`` an ``Int`` holds is not
        # (the host raises past ``-1999999999999999997``).
        if 1 + max(places, 0) <= _ROUND_RESCALE_DIGITS:
            return PyDecimal((sign, (0,), scale))
        return PyDecimal((sign, (0,), exponent))
    pad = exponent - scale
    if len(digits) + pad <= _ROUND_RESCALE_DIGITS:
        return PyDecimal((sign, digits + (0,) * pad, scale))
    return PyDecimal((sign, digits, exponent))


def register_decimal(
    linker: wasmtime.Linker,
    ops_used: set[str],
    decimal_store: dict[int, PyDecimal],
    host_store_refs: dict[str, dict[int, object]],
) -> None:
    """Register the requested Decimal host functions on `linker`."""
    _decimal_next_handle = [1]
    # Decimal keeps a value-typed Python store — the only host store
    # remaining after #706 moved Map / Set to bucket-as-truth.
    host_store_refs["decimal"] = decimal_store  # type: ignore[assignment]
    # #695/#706: Decimal is intentionally EXEMPT from the bucket-as-
    # truth migration.  ``PyDecimal`` is value-typed (immutable
    # digit/sign/exponent attributes, no WASM heap pointers inside
    # the stored object), so the silent-UAF window that affects
    # Map<K, T_heap> and Set<T_heap> cannot occur for Decimal.  Its
    # wrapper keeps the #573 tagged-handle layout (initialised by
    # ``_emit_wrap_handle`` / JS ``wrapHandle``) and leaves ``bucket_ptr``
    # 0.

    def _stored(op: str, h: int) -> PyDecimal:
        """The value handle *h* names.  A handle the store does not hold
        is the runtime's own state, never the input: a
        :class:`RuntimeInvariantError`, which stops the program through
        ``decimal_div``'s failure-value boundary rather than becoming its
        ``None`` (#1502)."""
        d = decimal_store.get(h)
        if d is None:
            raise RuntimeInvariantError(
                f"{op}: the Decimal handle {h} names no value in this "
                "host's store (a runtime defect: please report it)")
        return d

    def _decimal_alloc(d: PyDecimal) -> int:
        h = _decimal_next_handle[0]
        _decimal_next_handle[0] = h + 1
        decimal_store[h] = d
        return h

    if "decimal_from_int" in ops_used:
        def host_decimal_from_int(
            _caller: wasmtime.Caller, v: int,
        ) -> int:
            return _decimal_alloc(PyDecimal(v))
        linker.define_func(
            "vera", "decimal_from_int",
            wasmtime.FuncType([wasmtime.ValType.i64()],
                              [wasmtime.ValType.i32()]),
            host_decimal_from_int, access_caller=True,
        )

    if "decimal_from_float" in ops_used:
        def host_decimal_from_float(
            _caller: wasmtime.Caller, v: float,
        ) -> int:
            return _decimal_alloc(PyDecimal(str(v)))
        linker.define_func(
            "vera", "decimal_from_float",
            wasmtime.FuncType([wasmtime.ValType.f64()],
                              [wasmtime.ValType.i32()]),
            host_decimal_from_float, access_caller=True,
        )

    if "decimal_from_string" in ops_used:
        def host_decimal_from_string(
            caller: wasmtime.Caller, ptr: int, length: int,
        ) -> int:
            d = from_text(
                _read_wasm_string(caller, ptr, length).strip(_ASCII_WS))
            if d is None:
                return _alloc_option_none(caller)
            # #573 phase 3: wrap the Decimal handle so the Option<Decimal>'s
            # Some payload is a wrapper pointer (matching what every other
            # Decimal-producing op now returns).
            raw = _decimal_alloc(d)
            wrapped = _wrap_handle(caller, _WRAP_KIND_DECIMAL, raw)
            return _alloc_option_some_i32(caller, wrapped)
        linker.define_func(
            "vera", "decimal_from_string",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_from_string, access_caller=True,
        )

    if "decimal_to_string" in ops_used:
        def host_decimal_to_string(
            caller: wasmtime.Caller, h: int,
        ) -> tuple[int, int]:
            d = _stored("decimal_to_string", h)
            # A zero prints without a sign, its scale kept (spec §9.7.2,
            # #1978): `-0.0` is written `0.0`.  The value keeps its sign.
            if d.is_zero() and d.is_signed():
                d = d.copy_abs()
            return _alloc_string(
                caller, within_memory("decimal_to_string", lambda: str(d)))
        linker.define_func(
            "vera", "decimal_to_string",
            wasmtime.FuncType([wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()]),
            host_decimal_to_string, access_caller=True,
        )

    if "decimal_to_float" in ops_used:
        def host_decimal_to_float(
            _caller: wasmtime.Caller, h: int,
        ) -> float:
            d = _stored("decimal_to_float", h)
            return within_memory("decimal_to_float", lambda: float(d))
        linker.define_func(
            "vera", "decimal_to_float",
            wasmtime.FuncType([wasmtime.ValType.i32()],
                              [wasmtime.ValType.f64()]),
            host_decimal_to_float, access_caller=True,
        )

    if "decimal_add" in ops_used:
        def host_decimal_add(
            _caller: wasmtime.Caller, a: int, b: int,
        ) -> int:
            da, db = _stored("decimal_add", a), _stored("decimal_add", b)
            return _decimal_alloc(checked(
                "decimal_add", lambda: _DECIMAL_EXACT_CTX.add(da, db)))
        linker.define_func(
            "vera", "decimal_add",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_add, access_caller=True,
        )

    if "decimal_sub" in ops_used:
        def host_decimal_sub(
            _caller: wasmtime.Caller, a: int, b: int,
        ) -> int:
            da, db = _stored("decimal_sub", a), _stored("decimal_sub", b)
            return _decimal_alloc(checked(
                "decimal_sub", lambda: _DECIMAL_EXACT_CTX.subtract(da, db)))
        linker.define_func(
            "vera", "decimal_sub",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_sub, access_caller=True,
        )

    if "decimal_mul" in ops_used:
        def host_decimal_mul(
            _caller: wasmtime.Caller, a: int, b: int,
        ) -> int:
            da, db = _stored("decimal_mul", a), _stored("decimal_mul", b)
            return _decimal_alloc(checked(
                "decimal_mul", lambda: _DECIMAL_EXACT_CTX.multiply(da, db)))
        linker.define_func(
            "vera", "decimal_mul",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_mul, access_caller=True,
        )

    if "decimal_div" in ops_used:
        def host_decimal_div(
            caller: wasmtime.Caller, a: int, b: int,
        ) -> int:
            # #573 phase 3: ``a`` and ``b`` are raw handles
            # (the WASM-side translator unwraps wrapper
            # pointers before this call, matching the
            # pattern for every other Decimal binary op).
            # The result handle is wrapped here because the
            # host constructs ``Option<Decimal>`` internally
            # — its Some payload must be a wrapper pointer
            # to match what user code post-match expects.
            dividend, divisor = _stored("decimal_div", a), _stored("decimal_div", b)
            if divisor.is_zero():
                return _alloc_option_none(caller)
            raw = _decimal_alloc(checked(
                "decimal_div",
                lambda: divide(dividend, divisor)))
            wrapped = _wrap_handle(
                caller, _WRAP_KIND_DECIMAL, raw,
            )
            return _alloc_option_some_i32(caller, wrapped)
        linker.define_func(
            "vera", "decimal_div",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_div, access_caller=True,
        )

    if "decimal_neg" in ops_used:
        def host_decimal_neg(
            _caller: wasmtime.Caller, h: int,
        ) -> int:
            # Exact, as addition is (#1978): the unary minus of the default
            # context rounded to 28 digits and refused an exponent past
            # 999999.  A zero comes back without a sign, as it did.
            d = _stored("decimal_neg", h)
            return _decimal_alloc(checked(
                "decimal_neg", lambda: _DECIMAL_EXACT_CTX.minus(d)))
        linker.define_func(
            "vera", "decimal_neg",
            wasmtime.FuncType([wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_neg, access_caller=True,
        )

    if "decimal_compare" in ops_used:
        def host_decimal_compare(
            caller: wasmtime.Caller, a: int, b: int,
        ) -> int:
            da, db = _stored("decimal_compare", a), _stored("decimal_compare", b)
            # 0 Less, 1 Equal, 2 Greater.
            tag = within_memory(
                "decimal_compare",
                lambda: 0 if da < db else (1 if da == db else 2))
            return _alloc_ordering(caller, tag)
        linker.define_func(
            "vera", "decimal_compare",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_compare, access_caller=True,
        )

    if "decimal_eq" in ops_used:
        def host_decimal_eq(
            _caller: wasmtime.Caller, a: int, b: int,
        ) -> int:
            da, db = _stored("decimal_eq", a), _stored("decimal_eq", b)
            return within_memory(
                "decimal_eq", lambda: 1 if da == db else 0)
        linker.define_func(
            "vera", "decimal_eq",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_eq, access_caller=True,
        )

    if "decimal_round" in ops_used:
        def host_decimal_round(
            _caller: wasmtime.Caller, h: int, places: int,
        ) -> int:
            d = _stored("decimal_round", h)
            return _decimal_alloc(checked(
                "decimal_round", lambda: round_places(d, places)))
        linker.define_func(
            "vera", "decimal_round",
            wasmtime.FuncType([wasmtime.ValType.i32(),
                               wasmtime.ValType.i64()],
                              [wasmtime.ValType.i32()]),
            host_decimal_round, access_caller=True,
        )

    if "decimal_abs" in ops_used:
        def host_decimal_abs(
            _caller: wasmtime.Caller, h: int,
        ) -> int:
            d = _stored("decimal_abs", h)
            return _decimal_alloc(checked(
                "decimal_abs", lambda: _DECIMAL_EXACT_CTX.abs(d)))
        linker.define_func(
            "vera", "decimal_abs",
            wasmtime.FuncType([wasmtime.ValType.i32()],
                              [wasmtime.ValType.i32()]),
            host_decimal_abs, access_caller=True,
        )
