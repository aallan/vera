"""WASM memory marshalling for Json ADT.

Provides bidirectional conversion between Python JSON values
(dict, list, str, float, bool, None) and the WASM Json ADT
memory representation.  Used by host function bindings in
vera.codegen.api.

Write direction (Python → WASM):
  write_json(caller, alloc, write_i32, write_f64, alloc_string,
             map_alloc, value) → int (heap pointer)

Read direction (WASM → Python):
  read_json(caller, ptr, read_i32, read_f64, read_string,
            decode_jobject) → Any

Text direction (Python → JSON text):
  dumps_canonical(value) → str
  format_json_number(value) → str

Accept domain (spec §9.7.1, #1306 / #1308):
  first_domain_violation(value) → str | None
  non_finite_parse_message(name) → str
  non_finite_number_message(name) → str
  lone_surrogate_message(code_point) → str

The domain gates sit in front of the write direction rather than inside
it: `vera/runtime/json.py` consults them on the value `json.loads`
returned, before `write_json` marshals anything, and
`vera/browser/runtime.mjs` carries the twin of each.  See the section
comment below for what the domain is and why it is stated rather than
inherited.

The text direction is the last mile of the read direction and lives here
for that reason: ``json_stringify`` is ``read_json`` followed by
``dumps_canonical``.  Its output form is canonical and shared with the
browser runtime — see the section comment above ``format_json_number``.

Json ADT layouts (from prelude injection → registration.py):
  JNull                        tag=0  ()               total=8
  JBool(Bool)                  tag=1  (4, i32)         total=8
  JNumber(Float64)             tag=2  (8, f64)         total=16
  JString(String)              tag=3  (4, i32_pair)    total=16
  JArray(Array<Json>)          tag=4  (4, i32_pair)    total=16
  JObject(Map<String, Json>)   tag=5  (4, i32)         total=8
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import wasmtime

from vera.runtime import RuntimeInvariantError

# Type aliases for host function callbacks
AllocFn = Callable[[wasmtime.Caller, int], int]
WriteI32Fn = Callable[[wasmtime.Caller, int, int], None]
WriteF64Fn = Callable[[wasmtime.Caller, int, float], None]
AllocStringFn = Callable[[wasmtime.Caller, str], tuple[int, int]]
# #1676: map_alloc is ``_alloc_jobject_map``: the ``Map<String, Json>``
# of the keys array and the values array it is handed, built by one call
# of the module's own ``map_from_arrays$ks_vb``.
MapAllocFn = Callable[[wasmtime.Caller, int, int, int], int]
ReadI32Fn = Callable[[wasmtime.Caller, int], int]
ReadF64Fn = Callable[[wasmtime.Caller, int], float]
ReadStringFn = Callable[[wasmtime.Caller, int, int], str]

# Tag constants matching prelude ADT declaration order
_TAG_JNULL = 0
_TAG_JBOOL = 1
_TAG_JNUMBER = 2
_TAG_JSTRING = 3
_TAG_JARRAY = 4
_TAG_JOBJECT = 5

# The three non-finite doubles under the names JavaScript spells them with.
# BOTH sections below read it — the accept domain to name the value it is
# refusing, canonical serialization to name the one it cannot render — so it
# sits above them rather than inside either: a private constant in one section
# consulted from the other is a dependency invisible to a reader working on
# that half, and the accept domain is separately hand-mirrored into
# ``vera/browser/runtime.mjs``.  Keyed on ``repr`` deliberately: a NaN is not
# equal to itself, so a dict keyed on the float VALUE cannot retrieve it.
_NON_FINITE_NAMES = {"nan": "NaN", "inf": "Infinity", "-inf": "-Infinity"}


# ---------------------------------------------------------------------------
# json_parse's accept domain (spec §9.7.1)
# ---------------------------------------------------------------------------
#
# ``json_parse`` accepts exactly RFC 8259-valid text that decodes to
# finite numbers and strings of Unicode scalar values; everything else
# is a handled ``Err``,
# identically on both hosts, at the parse.  The domain is Vera's own — it
# is not inherited from whichever parser a host happens to call, which is
# why each of the two exclusions below needs an explicit gate on at least
# one side:
#
#   * the JavaScript constants ``NaN`` / ``Infinity`` / ``-Infinity``,
#     which RFC 8259 has no literals for.  Python's ``json.loads`` admits
#     them through ``parse_constant``; ``JSON.parse`` refuses them
#     (#1306).
#   * a lone surrogate, which is not a Unicode scalar value and has no
#     UTF-8 encoding, so no Vera string can hold one.  Both host parsers
#     decode the escape happily and the refusal used to fall out of the
#     memory boundary — as a crash on one host and a silent U+FFFD
#     substitution on the other (#1308).
#
# Each refusal has ONE sentence, built here and hand-copied into
# ``vera/browser/runtime.mjs``; ``tests/test_browser.py`` holds the copy
# against this original so the two hosts cannot drift into saying
# different things about the same input.


def non_finite_parse_message(name: str) -> str:
    """The single sentence both runtimes return for a bare ``NaN``.

    ``name`` is the constant as it appears in the text — ``"NaN"``,
    ``"Infinity"`` or ``"-Infinity"`` — which is what Python's
    ``parse_constant`` hook is handed and what the browser's twin scan
    finds.
    """
    return (
        f"json_parse: {name} is not valid JSON — RFC 8259 has no NaN or "
        f"Infinity.  json_parse accepts RFC 8259 text only, not the "
        f"JavaScript constants: quote the value as a string, or write null."
    )


def lone_surrogate_message(code_point: int) -> str:
    """The single sentence both runtimes return for a lone surrogate.

    The code point is rendered in the canonical ``\\uXXXX`` escape form
    with uppercase hex, so the message does not depend on how the input
    spelled its escape.
    """
    return (
        f"json_parse: \\u{code_point:04X} decodes to a lone surrogate, which "
        f"is not a Unicode scalar value — a Vera string is a sequence of "
        f"scalar values, so this text has no representable decoding.  Write "
        f"the character as a matched high-then-low surrogate escape pair, or "
        f"remove the escape."
    )


def _first_lone_surrogate_in_str(text: str) -> int | None:
    """The first surrogate code point in ``text``, or ``None``.

    Every surrogate reaching this function is lone: ``json.loads``
    combines a well-formed ``\\uD83D\\uDE00`` escape pair into the single
    astral code point it denotes, so anything left in D800–DFFF failed to
    pair during decoding.  A plain range test is therefore complete here.

    The browser's twin cannot be this simple.  JS strings are UTF-16, so
    a paired astral character is still *stored* as two surrogate code
    units and the scan there has to consume pairs before judging what is
    lone — same rule ("no code point outside the scalar values"), applied
    to a different representation of the decoded value.
    """
    for ch in text:
        code_point = ord(ch)
        if 0xD800 <= code_point <= 0xDFFF:
            return code_point
    return None


def non_finite_number_message(name: str) -> str:
    """The single sentence both runtimes return for an overflowing number.

    The sibling of :func:`non_finite_parse_message`: the same exclusion
    — no accepted text decodes to a non-finite number — reached by a
    different syntax.  ``1e999`` breaks no RFC 8259 rule, so this one
    cites the permission the refusal rests on rather than a prohibition.
    """
    return (
        f"json_parse: a number in the text overflows to {name}, which JSON "
        f"cannot represent — RFC 8259 §6 lets an implementation set limits "
        f"on the range of numbers it accepts, and Vera's accepted range is "
        f"the finite Float64 values.  Keep the magnitude at or below "
        f"1.7976931348623157e308, or carry the value as a string."
    )


# The smallest magnitude whose nearest double is an infinity.
#
# ``json.loads`` returns a Python ``int`` for a digit string with no
# fraction and no exponent, and an ``int`` of any size is finite — but it
# still has to become an f64 at the WASM boundary, where ``float()``
# raises rather than saturating.  So the integer arm needs its own range
# check, and the check has to be pure integer arithmetic: implementing it
# as ``float(value)`` would BE the overflow it is looking for.
#
# The bound is the double ROUNDING boundary, not ``sys.float_info.max``.
# The largest finite double is ``2**1024 - 2**971``; the next value the
# format could name is ``2**1024``; the midpoint between them is
# ``2**1024 - 2**970``, and ties-to-even sends that midpoint upward to
# the infinity.  Everything strictly below rounds DOWN to the largest
# finite double and is perfectly representable — including integers
# larger than ``sys.float_info.max`` itself, which ``JSON.parse`` accepts
# and a bound of ``int(sys.float_info.max)`` would wrongly refuse here
# alone.  ``TestIntegerOverflowRefusal1306`` pins the derivation against
# ``float()`` as its oracle, and the band between the two candidate
# bounds as a control.
_INT_ROUNDS_TO_INFINITY = 2**1024 - 2**970

#: The most digits an integer literal below ``_INT_ROUNDS_TO_INFINITY`` can
#: have: the bound is about ``1.8e308``, 309 digits.
_INT_DIGITS_BELOW_INFINITY = len(str(_INT_ROUNDS_TO_INFINITY))


def parse_int_literal(token: str) -> int:
    """``json.loads``' ``parse_int``: the integer *token* writes, except one
    too long to be below the rounding bound, which is the bound itself, of
    its sign (#1502).

    Python's ``int()`` refuses a digit string past 4,300 digits with its own
    message, which told a Vera author to call
    ``sys.set_int_max_str_digits()``; a literal that long overflows the
    ``Float64`` a ``JNumber`` holds, so it is the overflow §9.7.1 pins one
    message for, and :func:`first_domain_violation` finds it as it finds any
    other.  RFC 8259 writes no leading zero, so a literal of more digits than
    the bound has is past it.
    """
    digits = token.lstrip("-")
    if len(digits) > _INT_DIGITS_BELOW_INFINITY:
        return -_INT_ROUNDS_TO_INFINITY if token.startswith("-") else _INT_ROUNDS_TO_INFINITY
    return int(token)


def first_domain_violation(value: Any) -> str | None:
    """The ``Err`` message for the first out-of-domain value, or ``None``.

    One walk over the decoded tree for both value-level exclusions of
    spec §9.7.1 — a string holding a lone surrogate, and a number that
    is not finite.  Both are properties of the decoded VALUE rather than
    of the text, so both are found here rather than at the parse gate,
    and finding them in one traversal is what makes "whichever comes
    first names the refusal" the rule, instead of a precedence table the
    two hosts could implement differently.

    Document order means, for an object, each key before its own value.
    Keys are checked as well as values: a key crosses the WASM boundary
    as a string exactly like a value does, and the key position is the
    one #1308's own reproduction used.

    Returning the sentence rather than the offending code point or float
    keeps the violation-to-message mapping in one place — a caller
    cannot pair a found violation with the wrong message — and gives the
    browser's twin the same kind of thing to return.

    Non-finite numbers reach the domain two ways.  ``1e999`` is a
    syntactically valid RFC 8259 number that overflows on decoding, and
    is caught here.  The bare constants ``NaN`` / ``Infinity`` are
    refused earlier, at the parse gate, because there the *text* is not
    RFC 8259 and each host's own parser decides that.  One exclusion,
    two entry routes, two sentences — the one that fires says which
    route the text took.

    Both ``float`` and ``int`` are range-checked, and the ``int`` arm is
    not redundant.  ``json.loads`` yields an ``int`` for a digit string
    with no fraction and no exponent, and it is true that a Python
    ``int`` cannot be infinite however many digits it has — but that is
    not the question.  The value must still become an f64 at the WASM
    boundary, and ``float()`` raises there for a magnitude past the
    rounding boundary, so an int-shaped ``1`` followed by 309 zeros
    reached ``write_json`` and killed the host where the browser — which
    has no int/float split and sees an ``Infinity`` either way — had
    returned the shared sentence all along.  ``bool`` subclasses ``int``
    and is excluded explicitly: a JSON boolean is not a number.

    The walk is a loop over an explicit stack, not a recursion, so a tree
    of any depth and width is walked (#1502): the stack holds what is still
    to be checked, in reverse document order, a key as ``(True, key)`` and
    a value as ``(False, value)``.
    """
    pending: list[tuple[bool, Any]] = [(False, value)]
    while pending:
        is_key, node = pending.pop()
        if is_key:
            code_point = _first_lone_surrogate_in_str(node)
            if code_point is not None:
                return lone_surrogate_message(code_point)
            continue
        if isinstance(node, str):
            code_point = _first_lone_surrogate_in_str(node)
            if code_point is not None:
                return lone_surrogate_message(code_point)
        elif isinstance(node, float):
            if node != node or node in (float("inf"), float("-inf")):
                return non_finite_number_message(_NON_FINITE_NAMES[repr(node)])
        elif isinstance(node, int) and not isinstance(node, bool):
            # ``bool`` subclasses ``int``; a boolean is a JSON boolean and
            # is never range-checked.  The comparisons below stay in
            # integer arithmetic all the way down, so a 400-digit literal
            # is refused rather than raising on its way to being measured.
            if node >= _INT_ROUNDS_TO_INFINITY:
                return non_finite_number_message("Infinity")
            if node <= -_INT_ROUNDS_TO_INFINITY:
                return non_finite_number_message("-Infinity")
        elif isinstance(node, list):
            pending.extend((False, item) for item in reversed(node))
        elif isinstance(node, dict):
            for key, item in reversed(list(node.items())):
                pending.append((False, item))
                if isinstance(key, str):
                    pending.append((True, key))
    return None


def write_json(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    write_f64: WriteF64Fn,
    alloc_string: AllocStringFn,
    map_alloc: MapAllocFn,
    roots: Any,
    value: Any,
) -> int:
    """Write a Python JSON value to WASM memory as a Json ADT.

    Returns the heap pointer to the allocated Json node.

    *roots* is an open ``_HostRoots`` (``vera.runtime.heap``).  Each
    string, array and object roots its intermediates (string body, array
    backing, keys and values arrays, map) in it before any allocation that
    could trigger ``$gc_collect``, and releases them when the node is
    written, so the roots held at any moment are those of the nodes on the
    path from the root to the one being written (#692, #1733).  They live
    in a heap block, not on the shadow stack, so a document of any depth
    and width fits (#1502).

    The walk is a loop over an explicit stack of the open arrays and
    objects, not a recursion, so no depth ends it (#1502).  It allocates in
    the order the recursive walk did: a container's backing arrays before
    its members, each object key before its value, and the container's
    body after its last member.

    The returned pointer is NOT rooted: the caller stores it (in a rooted
    array, or in its own roots) before its next allocation.
    """
    # An open container: [is_object, members, next index, arr or keys
    # pointer, vals pointer, roots mark].
    frames: list[list[Any]] = []
    node: Any = value
    while True:
        ptr = -1
        if isinstance(node, list):
            mark = roots.mark()
            arr_ptr = 0
            if node:
                arr_ptr = roots.push(alloc(caller, len(node) * 4))
            frames.append([False, node, 0, arr_ptr, 0, mark])
        elif isinstance(node, dict):
            # JObject(Map<String, Json>): #1676, the map is the module's
            # own; ``map_alloc`` (``_alloc_jobject_map``) builds it with one
            # call of ``map_from_arrays$ks_vb`` from a keys array of
            # ``(ptr, len)`` cells and a values array of ``Json`` pointers,
            # in the object's order.
            items = list(node.items())
            mark = roots.mark()
            keys_ptr = vals_ptr = 0
            if items:
                keys_ptr = roots.push(alloc(caller, len(items) * 8))
                vals_ptr = roots.push(alloc(caller, len(items) * 4))
            frames.append([True, items, 0, keys_ptr, vals_ptr, mark])
        else:
            ptr = _write_json_leaf(caller, alloc, write_i32, write_f64,
                                   alloc_string, roots, node)
        # Store each finished node in its parent, close each parent whose
        # last member it was, and find the next member to write.
        while True:
            if ptr >= 0:
                if not frames:
                    return ptr
                frame = frames[-1]
                i = frame[2]
                if frame[0]:
                    write_i32(caller, frame[4] + 4 * i, ptr)
                else:
                    write_i32(caller, frame[3] + 4 * i, ptr)
                frame[2] = i + 1
            frame = frames[-1]
            is_object, members, i, first, second, mark = frame
            if i < len(members):
                if is_object:
                    key, node = members[i]
                    k_ptr, k_len = alloc_string(caller, str(key))
                    write_i32(caller, first + 8 * i, k_ptr)
                    write_i32(caller, first + 8 * i + 4, k_len)
                else:
                    node = members[i]
                break
            frames.pop()
            if is_object:
                # JObject — tag=5, i32 at offset 4, total=8.
                map_ptr = roots.push(map_alloc(caller, first, second, len(members)))
                ptr = alloc(caller, 8)
                write_i32(caller, ptr, _TAG_JOBJECT)
                write_i32(caller, ptr + 4, map_ptr)
            else:
                # JArray(Array<Json>) — tag=4, i32_pair at offset 4, total=16.
                ptr = alloc(caller, 16)
                write_i32(caller, ptr, _TAG_JARRAY)
                write_i32(caller, ptr + 4, first)
                write_i32(caller, ptr + 8, len(members))
            roots.release(mark)


def _write_json_leaf(
    caller: wasmtime.Caller,
    alloc: AllocFn,
    write_i32: WriteI32Fn,
    write_f64: WriteF64Fn,
    alloc_string: AllocStringFn,
    roots: Any,
    value: Any,
) -> int:
    """Write a JSON value with no members (null, a boolean, a number, a
    string; anything else as its string) and return its pointer."""
    if value is None:
        # JNull — tag=0, total=8.  Single alloc, no rooting needed.
        ptr = alloc(caller, 8)
        write_i32(caller, ptr, _TAG_JNULL)
        return ptr

    if isinstance(value, bool):
        # JBool(Bool) — tag=1, i32 at offset 4, total=8.
        ptr = alloc(caller, 8)
        write_i32(caller, ptr, _TAG_JBOOL)
        write_i32(caller, ptr + 4, 1 if value else 0)
        return ptr

    if isinstance(value, (int, float)):
        # JNumber(Float64) — tag=2, f64 at offset 8, total=16.
        ptr = alloc(caller, 16)
        write_i32(caller, ptr, _TAG_JNUMBER)
        write_f64(caller, ptr + 8, float(value))
        return ptr

    # JString(String) — tag=3, i32_pair at offset 4, total=16; anything
    # else is written as its string.  The string is allocated FIRST and
    # rooted across the body alloc.
    s_ptr, s_len = alloc_string(caller, value if isinstance(value, str) else str(value))
    mark = roots.mark()
    if s_ptr != 0:
        roots.push(s_ptr)
    ptr = alloc(caller, 16)
    write_i32(caller, ptr, _TAG_JSTRING)
    write_i32(caller, ptr + 4, s_ptr)
    write_i32(caller, ptr + 8, s_len)
    roots.release(mark)
    return ptr


def read_json(
    caller: wasmtime.Caller,
    ptr: int,
    read_i32: ReadI32Fn,
    read_f64: ReadF64Fn,
    read_string: ReadStringFn,
    decode_jobject: "Callable[[wasmtime.Caller, int], dict[Any, Any]]",
) -> Any:
    """Read a Json ADT from WASM memory back to a Python value.

    Returns: None, bool, float, str, list, or dict.

    ``decode_jobject(caller, map_ptr)`` reads a JObject's
    ``Map<String, Json>``, in the map's order, through the module's
    ``map_keys$ks`` and ``map_values$vb`` exports (#1676).

    The walk is a loop over an explicit stack, not a recursion, so no depth
    ends it (#1502).  It visits the nodes in document order, as the
    recursive walk did, and each container is made with its members' places
    in order before any member is read, so an object's keys keep the map's
    order.
    """
    holder: list[Any] = [None]
    # What is still to be read: (pointer, container, index or key).
    pending: list[tuple[int, Any, Any]] = [(ptr, holder, 0)]
    while pending:
        node_ptr, container, place = pending.pop()
        container[place] = _read_json_node(
            caller, node_ptr, read_i32, read_f64, read_string,
            decode_jobject, pending)
    return holder[0]


def _read_json_node(
    caller: wasmtime.Caller,
    ptr: int,
    read_i32: ReadI32Fn,
    read_f64: ReadF64Fn,
    read_string: ReadStringFn,
    decode_jobject: "Callable[[wasmtime.Caller, int], dict[Any, Any]]",
    pending: list[tuple[int, Any, Any]],
) -> Any:
    """The value of the node at *ptr*: a leaf's own value, or a container
    whose members are added to *pending*, last first, to be read in."""
    tag = read_i32(caller, ptr)

    if tag == _TAG_JNULL:
        return None

    if tag == _TAG_JBOOL:
        return read_i32(caller, ptr + 4) != 0

    if tag == _TAG_JNUMBER:
        return read_f64(caller, ptr + 8)

    if tag == _TAG_JSTRING:
        s_ptr = read_i32(caller, ptr + 4)
        s_len = read_i32(caller, ptr + 8)
        return read_string(caller, s_ptr, s_len)

    if tag == _TAG_JARRAY:
        arr_ptr = read_i32(caller, ptr + 4)
        arr_len = read_i32(caller, ptr + 8)
        items: list[Any] = [None] * arr_len
        for i in range(arr_len - 1, -1, -1):
            pending.append((read_i32(caller, arr_ptr + i * 4), items, i))
        return items

    if tag == _TAG_JOBJECT:
        # JObject's i32 field at offset 4 is its ``Map<String, Json>``;
        # the values are i32 Json heap pointers.
        map_ptr = read_i32(caller, ptr + 4)
        raw_map = decode_jobject(caller, map_ptr)
        obj: dict[str, Any] = {str(k): None for k in raw_map}
        for k, v in reversed(list(raw_map.items())):
            pending.append((int(v), obj, str(k)))
        return obj

    import warnings
    warnings.warn(
        f"read_json: unknown tag {tag} at pointer {ptr}; "
        "possible memory corruption or unsupported Json layout",
        RuntimeWarning,
        stacklevel=3,
    )
    return None  # Unknown tag — should not happen


# =====================================================================
# Canonical serialization (#1293)
# =====================================================================
#
# ``json_stringify`` has exactly one output form, stated in spec §9.7.1
# and produced identically by both runtimes (§12.9.3).  It is the
# compact form: ``,`` and ``:`` with no padding, and numbers rendered by
# ECMAScript's Number::toString.
#
# The reference host used to reach for ``json.dumps``, which cannot
# produce that form: its separators are configurable but its float
# rendering is ``repr``, hard-wired inside ``json.encoder``.  ``repr``
# and Number::toString disagree on four independent boundaries — the
# fractional part of an integral value, the threshold for switching to
# exponential notation at each end of the range, and the spelling of the
# exponent itself — so matching the canonical form means rendering
# numbers here rather than delegating.
#
# String escaping is *not* reimplemented: ``json.dumps(s,
# ensure_ascii=False)`` and ``JSON.stringify(s)`` already agree byte for
# byte over the escape table, so the one function that is right is the
# one that gets called.
#
# ``_NON_FINITE_NAMES`` — read by ``format_json_number`` below — is defined
# above the accept-domain section, the other half that reads it.


def _non_finite_message(name: str) -> str:
    """The single sentence both runtimes raise for a non-finite number.

    Kept identical to the string in ``vera/browser/runtime.mjs`` so a
    caller reading either host's failure learns the same thing.
    """
    return (
        f"json_stringify: {name} is not representable in JSON — RFC 8259 "
        f"has no NaN or Infinity.  Guard with float_is_nan / "
        f"float_is_infinite before serialising."
    )


def _shortest_digits(value: float) -> tuple[str, int]:
    """Decompose a positive, finite float into ``(digits, n)`` such that
    ``value == int(digits) * 10 ** (n - len(digits))``.

    ``digits`` carries no leading or trailing zeros, which makes it the
    ``s`` of ECMA-262 §6.1.6.1.20 and ``n`` the position of the decimal
    point relative to its first digit.  ``repr`` already yields the
    shortest decimal that reads back as the same double, so the digits
    are taken from it unchanged and only their *placement* is recomputed.
    """
    mantissa, _, exponent = repr(value).partition("e")
    exp = int(exponent) if exponent else 0
    int_part, _, frac_part = mantissa.partition(".")
    digits = int(int_part + frac_part)
    e10 = exp - len(frac_part)
    while digits >= 10 and digits % 10 == 0:
        digits //= 10
        e10 += 1
    text = str(digits)
    return text, e10 + len(text)


def format_json_number(value: float) -> str:
    """Render a JSON number in the canonical form (spec §9.7.1).

    This is ECMA-262 §6.1.6.1.20 Number::toString with radix 10, which
    is what ``JSON.stringify`` uses for numbers.  Non-finite values have
    no JSON representation and raise instead of being coerced.
    """
    if value != value or value in (float("inf"), float("-inf")):
        raise ValueError(_non_finite_message(
            _NON_FINITE_NAMES[repr(value)],
        ))
    if value == 0.0:
        return "0"  # covers -0.0: ECMAScript renders both zeros as "0"
    if value < 0.0:
        return "-" + format_json_number(-value)

    digits, n = _shortest_digits(value)
    k = len(digits)
    if k <= n <= 21:
        # Integral, and short enough to write out: pad with zeros.
        return digits + "0" * (n - k)
    if 0 < n <= 21:
        # Decimal point falls inside the digits.
        return digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        # Leading zeros, down to but not past 10^-6.
        return "0." + "0" * (-n) + digits
    # Exponential.  The exponent is written with an explicit sign and no
    # zero padding, where ``repr`` writes "1e-07".
    exp = n - 1
    mantissa = digits if k == 1 else digits[0] + "." + digits[1:]
    return f"{mantissa}e{'+' if exp >= 0 else '-'}{abs(exp)}"


def dumps_canonical(value: Any) -> str:
    """Serialize a value read by :func:`read_json` to canonical JSON text.

    The accepted domain is exactly what :func:`read_json` returns —
    ``None``, ``bool``, ``float``, ``str``, ``list``, ``dict`` — and
    anything else raises rather than being coerced, because a value
    outside that set means the ADT walk went wrong and a plausible-looking
    string would hide it.  Object keys keep insertion order, which is
    what both hosts' underlying maps preserve.
    """
    import json as _json

    parts: list[str] = []
    # What is still to be written, last first: a value as ``(False,
    # value)``, punctuation and keys as ``(True, text)``.  A loop over this
    # stack, not a recursion, so no depth ends the walk (#1502).
    pending: list[tuple[bool, Any]] = [(False, value)]
    while pending:
        is_text, node = pending.pop()
        if is_text:
            parts.append(node)
        elif node is None:
            parts.append("null")
        elif node is True:
            parts.append("true")
        elif node is False:
            parts.append("false")
        elif isinstance(node, float):
            parts.append(format_json_number(node))
        elif isinstance(node, str):
            parts.append(_json.dumps(node, ensure_ascii=False))
        elif isinstance(node, list):
            parts.append("[")
            pending.append((True, "]"))
            for i in range(len(node) - 1, -1, -1):
                pending.append((False, node[i]))
                if i:
                    pending.append((True, ","))
        elif isinstance(node, dict):
            parts.append("{")
            pending.append((True, "}"))
            entries = list(node.items())
            for i in range(len(entries) - 1, -1, -1):
                key, item = entries[i]
                pending.append((False, item))
                pending.append((True, _json.dumps(str(key), ensure_ascii=False) + ":"))
                if i:
                    pending.append((True, ","))
        else:
            raise RuntimeInvariantError(
                f"json_stringify: read_json produced {type(node).__name__}, "
                f"which is not a Json value; the ADT walk is wrong"
            )
    return "".join(parts)
