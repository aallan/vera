"""The built-in registry: one record per built-in, read by every phase (#735).

A built-in function is one :class:`BuiltinSpec` in :data:`BUILTINS`:

- its **signature**, the checker's view, which ``TypeEnv`` registers as the
  function's ``FunctionInfo`` (``vera/environment.py``) and ``vera builtins
  --json`` publishes (``vera/introspect.py``).  A built-in the standard
  library declares in Vera (a ``Prelude`` lowering) has no record written
  here: its record is built from its declaration in ``vera/library/*.vera``
  (:func:`vera.prelude.library_builtins`), and only its ``since`` is written
  here (:data:`LIBRARY_SINCE`), since a declaration has no place for it;
- its **since**, the version that first registered it;
- its **lowering**, how code generation lowers a call to it: ``Inline``, by an
  emitter of ``WasmContext`` that writes the computation in place; ``Host``,
  by an emitter that calls one of the host imports in :data:`HOST_IMPORTS`;
  or ``Prelude``, as the Vera body in the library's source
  (``vera/library/*.vera``), compiled like any declaration where the program
  reaches it;
- its **domain**, for a built-in whose translation traps outside a range the
  verifier can state (``vera/builtin_domains.py`` parses it).

An effect operation implemented by the host is one operation in its effect's
``EffectInfo`` (``vera/environment.py``, which ``vera effects --json``
publishes) and one :class:`HostImport` row here.  The row is what the module
declares and what a host binds.

:data:`HOST_IMPORTS` lists every ``(import "vera" ...)`` declaration code
generation can emit, in the order a module declares them: the families in
:data:`HOST_FAMILIES`' order, and the rows of a family in the order they are
listed here.  That order is load-bearing.  The io, md, regex and decimal
rows are listed by name, while the html, http, async, db, random and
math rows keep the order the modules have always declared them in, which is
not sorted.  A per-instance row (a ``State`` cell by its type) is one row,
declared once for each instance a module uses.

What a call's emitter is handed is its record's :class:`Binding`, the
argument convention that emitter takes.

A built-in's trap kind is not restated here: ``vera.trap_registry``'s
``TRAP_EMITTERS`` is keyed by emitter, so the rows for a built-in are the ones
naming its record's emitter.

``tests/test_builtin_registry.py`` holds each record to the phases that read
it: the checker's arity, the emitter and its convention, the imports a call
declares, the hosts that bind them.
"""

from __future__ import annotations

import enum
from collections.abc import Collection, Iterator, Mapping, MutableMapping
from dataclasses import dataclass

from vera.heap_layout import ALLOC_REQUEST_LIMIT, element_bytes, length_limit
from vera.trap_registry import (
    CONTRACT_SIGNAL,
    DOMAIN_CHECK_EMITTERS,
    TRAP_EMITTERS,
    TRAP_IMPORT_WAT,
    TRAP_SIGNAL,
    TrapEmitter,
)
from vera.types import (
    BOOL,
    BYTE,
    FLOAT64,
    INT,
    NAT,
    STRING,
    AdtType,
    ConcreteEffectRow,
    EffectInstance,
    EffectRowType,
    FunctionType,
    PureEffectRow,
    Type,
    TypeVar,
)

# =====================================================================
# Records
# =====================================================================


class Binding(enum.Enum):
    """The arguments the dispatch hands a call's emitter, in its order."""

    ARGS = "args"
    """``emitter(*call.args, env)``."""
    ARGS_AT = "args_at"
    """``emitter(*call.args, env, at=call)``: the call is the check's site."""
    ARGS_CALL = "args_call"
    """``emitter(*call.args, env, call)``."""
    CALL = "call"
    """``emitter(call, env)``."""
    CALL_EXTRA = "call_extra"
    """``emitter(call, env, *extra)``."""
    NONE = "none"
    """``emitter()``."""
    NAMED = "named"
    """``emitter(name, *call.args, env)``: one emitter for several names."""


@dataclass(frozen=True)
class Signature:
    """A built-in's type, as the checker registers it."""

    params: tuple[Type, ...]
    ret: Type
    #: The type variables, unrenamed: ``TypeEnv`` namespaces them (#970).
    forall: tuple[str, ...] | None = None
    effect: EffectRowType = PureEffectRow()
    #: ``(ability, type variable)`` pairs, e.g. ``("Eq", "K")``.
    constraints: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class Inline:
    """Lowered in place by an emitter of ``WasmContext``."""

    emitter: str
    binding: Binding = Binding.ARGS
    extra: tuple[str, ...] = ()
    #: The type variables a value of which the emitter holds in a local, as
    #: a generic's body reads `@T.n` (#1870): instantiated at a zero-size
    #: type, which has no local, the call is refused (E206).
    reads: tuple[str, ...] = ()


@dataclass(frozen=True)
class Host:
    """Lowered by an emitter to a call of a host import of *family*."""

    emitter: str
    family: str
    binding: Binding = Binding.ARGS
    extra: tuple[str, ...] = ()


@dataclass(frozen=True)
class Prelude:
    """Lowered as the Vera body in the standard library's source,
    ``vera/library/*.vera``, which ``vera/prelude.py`` injects.

    A record with this lowering is not written in this module: it is built
    from the function's declaration in the library
    (:func:`vera.prelude.library_builtins`), which is where its name,
    signature and contract are written.  A program may not declare a
    function of the same name: E151 refuses it, as it refuses every other
    built-in's (spec §9.1.2).
    """

    #: The library file the record was built from: its name in
    #: :data:`vera.prelude.LIBRARY_FILES` (``"json"`` for
    #: ``vera/library/json.vera``).
    file: str


Lowering = Inline | Host | Prelude


@dataclass(frozen=True)
class Domain:
    """A built-in's precondition, as a Vera ``requires`` (#1480).

    The clause is the one place the domain is written: the verifier proves
    it at each call with the call's arguments for the parameters, and code
    generation compiles the same clause, over the same arguments, into the
    check that runs at the call (``WasmContext._lower_domain_call``).  So
    the clause is written in the part of the language whose compiled reading
    is its mathematical one: no operation in it divides, indexes, or leaves
    `Int`'s range for any arguments of the parameters' types (a short-
    circuited operand counts only where it runs), which
    ``tests/test_builtin_domain_differential.py`` holds.
    """

    #: The body of the ``requires``, over the built-in's parameters.
    requires: str
    #: The trap kind a call whose clause is false reports
    #: (`vera.trap_registry.TRAP_KINDS`).
    kind: str = "contract_violation"


@dataclass(frozen=True)
class BuiltinSpec:
    """One built-in function."""

    name: str
    signature: Signature
    since: str
    lowering: Lowering
    domain: Domain | None = None

    @property
    def arity(self) -> int:
        return len(self.signature.params)


@dataclass(frozen=True)
class AbilityIntrinsic:
    """An ability operation code generation lowers by name, as a built-in.

    Its signature is the ability's (``TypeEnv.abilities``); it is not a
    function, so ``vera builtins`` does not list it and E151 does not refuse
    a declaration of its name.
    """

    name: str
    ability: str
    arity: int
    lowering: Inline


@dataclass(frozen=True)
class Intrinsic:
    """A name the dispatch lowers in place of a call: what it reads."""

    name: str
    arity: int
    lowering: Inline | Host


# =====================================================================
# Built-in functions
# =====================================================================

T, U, A, B, K, V = (TypeVar(n) for n in ("T", "U", "A", "B", "K", "V"))

_HTML = AdtType("HtmlNode", ())
_MD = AdtType("MdBlock", ())
_DECIMAL = AdtType("Decimal", ())
_ORDERING = AdtType("Ordering", ())
_URL_PARTS = AdtType("UrlParts", ())
_ASYNC = ConcreteEffectRow(frozenset({EffectInstance("Async", ())}), row_var=None)


def _array(t: Type) -> AdtType:
    return AdtType("Array", (t,))


def _option(t: Type) -> AdtType:
    return AdtType("Option", (t,))


def _result(t: Type, e: Type) -> AdtType:
    return AdtType("Result", (t, e))


def _map(k: Type, v: Type) -> AdtType:
    return AdtType("Map", (k, v))


def _set(t: Type) -> AdtType:
    return AdtType("Set", (t,))


def _future(t: Type) -> AdtType:
    return AdtType("Future", (t,))


def _pure_fn(params: tuple[Type, ...], ret: Type) -> FunctionType:
    return FunctionType(params=params, return_type=ret, effect=PureEffectRow())


def _fn(
    name: str, params: tuple[Type, ...], ret: Type, *,
    since: str, lowering: Lowering,
    forall: tuple[str, ...] | None = None,
    effect: EffectRowType = PureEffectRow(),
    constraints: tuple[tuple[str, str], ...] = (),
    domain: Domain | None = None,
) -> BuiltinSpec:
    return BuiltinSpec(
        name, Signature(params, ret, forall, effect, constraints),
        since, lowering, domain,
    )


_MAP_K = (("Eq", "K"), ("Hash", "K"))
_SET_T = (("Eq", "T"), ("Hash", "T"))

# `string_char_code(s, i)` reads the byte at `i`: the index is in the string.
# A violation reports the index kind its sites always have.
_CHAR_CODE_DOMAIN = Domain(
    requires="@Int.0 >= 0 && @Int.0 < string_length(@String.0)",
    kind="string_index_out_of_bounds",
)

# A `String` is UTF-8 (spec §2.2, #509).  A built-in that takes a position
# requires it to be on a character boundary, as the library's
# `string_is_char_boundary` defines one (spec §9.6.13): the one definition,
# which this clause calls and `string_chars` cuts at.  A parameter a clause
# hands that function as its offset is a position, and the clause is the
# one place a built-in says so.
_SLICE_DOMAIN = Domain(
    requires=("string_is_char_boundary(@String.0, @Nat.1)"
              " && string_is_char_boundary(@String.0, @Nat.0)"),
)
# `string_from_char_code(n)` is the one-byte string of an ASCII code point:
# no other code is a character of one byte.
_FROM_CHAR_CODE_DOMAIN = Domain(requires="@Nat.0 < 128")

# The two clamps' interval (#1978): `lo <= hi`, the IEEE `<=` for
# `float_clamp`, so a NaN bound is outside it.
_CLAMP_DOMAIN = Domain(requires="@Int.1 <= @Int.0")
_FLOAT_CLAMP_DOMAIN = Domain(requires="@Float64.1 <= @Float64.0")
# A `Decimal` is finite (#1978): the clause is checked before the host is
# called, so neither host is handed a NaN or an infinity.
_DECIMAL_FROM_FLOAT_DOMAIN = Domain(
    requires="!float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0)",
)


# A result whose byte size the arguments decide (#1502): the size is the
# `$alloc` request, and a request of `ALLOC_REQUEST_LIMIT` (2^31) bytes or
# more is one no heap holds (spec §12.5.2, `vera.heap_layout`), so each
# domain keeps the request below it.  The numbers are written into the
# clauses from that definition: the clause language could state
# `2147483648 / 8`, but a division is an operation with a check of its own,
# which a built-in's clause does not carry (`Domain`).  Running out of
# memory below the limit is the machine's, and stays `heap_exhausted`.
_REQUEST = ALLOC_REQUEST_LIMIT
#
# `string_repeat(s, n)` asks for `string_length(s) * n` bytes, 0 for an
# empty `s` whatever `n` is.  The product is formed only where `n` is below
# the limit, and a string's length is below 2^32, so it stays inside `Int`;
# for a nonempty `s` the clause is `string_length(s) * n < 2^31`.
_STRING_REPEAT_DOMAIN = Domain(
    requires=(
        f"string_length(@String.0) == 0 || @Nat.0 < {_REQUEST} "
        f"&& string_length(@String.0) * @Nat.0 < {_REQUEST}"
    ),
)
# `string_pad_start(s, n, fill)` and `string_pad_end` pad by one ASCII
# character (#509): `string_length` counts bytes, and a `String` of one
# byte is one ASCII character (spec section 2.2), so no pad ends inside a
# character.  A pad asks for `n` bytes, and for `string_length(s)` bytes
# when it does not pad; an `n` no longer than `s` is below 2^31, since no
# string is that long, so the text need not be named, and a call whose text
# the verifier cannot state (a number rendered as text, padded to a literal
# width) is still decided.
_STRING_PAD_DOMAIN = Domain(
    requires=f"string_length(@String.0) == 1 && @Nat.0 < {_REQUEST}",
)
# `array_range(start, end)` asks for `element_bytes("Int")` (8) bytes for
# each of its `max(0, end - start)` elements: `8 * (end - start) < 2^31` is
# `end - start < 2^28`, which an empty range meets.  The difference is
# formed only where it stays inside `Int` (`start` not negative and `end`
# past it), and `start + 2^28` where `start` is negative.  The count is
# `length_limit`'s, the length the verifier states no `Array<Int>` reaches,
# so a range as long as an `Array<Int>` the caller holds is in the domain.
_RANGE_COUNT = length_limit(element_bytes("Int", pair=False))
_ARRAY_RANGE_DOMAIN = Domain(
    requires=(
        f"@Int.0 <= @Int.1 || @Int.1 < 0 && @Int.0 < @Int.1 + {_RANGE_COUNT} "
        f"|| @Int.1 >= 0 && @Int.0 - @Int.1 < {_RANGE_COUNT}"
    ),
)


def _table(*specs: BuiltinSpec) -> dict[str, BuiltinSpec]:
    out: dict[str, BuiltinSpec] = {}
    for spec in specs:
        if spec.name in out:  # pragma: no cover — table typo
            raise ValueError(f"built-in {spec.name!r} declared twice")
        out[spec.name] = spec
    return out


#: Every built-in function this module writes: every one but the library's
#: (:data:`BUILTINS` adds those), in the order ``TypeEnv`` registers them.
_WRITTEN: Mapping[str, BuiltinSpec] = _table(
    # --- Arrays: iterative WASM, the combinators over `call_indirect`
    # (#480, #466 phase 1) ---------------------------------------------
    _fn("array_length", (_array(T),), INT,
        forall=("T",), since="0.0.78", lowering=Inline("_translate_array_length")),
    _fn("array_append", (_array(T), T), _array(T),
        forall=("T",), since="0.0.78", lowering=Inline("_translate_array_append")),
    _fn("array_range", (INT, INT), _array(INT),
        since="0.0.78",
        lowering=Inline("_translate_array_range"),
        domain=_ARRAY_RANGE_DOMAIN),
    _fn("array_concat", (_array(T), _array(T)), _array(T),
        forall=("T",), since="0.0.78", lowering=Inline("_translate_array_concat")),
    _fn("array_slice", (_array(T), INT, INT), _array(T),
        forall=("T",), since="0.0.91", lowering=Inline("_translate_array_slice")),
    _fn("array_map", (_array(A), _pure_fn((A,), B)), _array(B),
        forall=("A", "B"), since="0.0.91", lowering=Inline("_translate_array_map")),
    _fn("array_filter", (_array(T), _pure_fn((T,), BOOL)), _array(T),
        forall=("T",), since="0.0.91", lowering=Inline("_translate_array_filter")),
    _fn("array_fold", (_array(T), U, _pure_fn((U, T), U)), U,
        forall=("T", "U"), since="0.0.91",
        lowering=Inline("_translate_array_fold", reads=("U",))),
    _fn("array_mapi", (_array(A), _pure_fn((A, NAT), B)), _array(B),
        forall=("A", "B"), since="0.0.117", lowering=Inline("_translate_array_mapi")),
    _fn("array_reverse", (_array(T),), _array(T),
        forall=("T",), since="0.0.117", lowering=Inline("_translate_array_reverse")),
    _fn("array_find", (_array(T), _pure_fn((T,), BOOL)), _option(T),
        forall=("T",), since="0.0.117", lowering=Inline("_translate_array_find")),
    _fn("array_any", (_array(T), _pure_fn((T,), BOOL)), BOOL,
        forall=("T",), since="0.0.117", lowering=Inline("_translate_array_any")),
    _fn("array_all", (_array(T), _pure_fn((T,), BOOL)), BOOL,
        forall=("T",), since="0.0.117", lowering=Inline("_translate_array_all")),
    _fn("array_flatten", (_array(_array(T)),), _array(T),
        forall=("T",), since="0.0.117", lowering=Inline("_translate_array_flatten")),
    _fn("array_sort_by", (_array(T), _pure_fn((T, T), _ORDERING)), _array(T),
        forall=("T",), since="0.0.117", lowering=Inline("_translate_array_sort_by")),
    # --- Map<K, V>: functions of the module, one per key and value
    # representation (`vera.wasm.hamt`, #1676); `Eq<K>` and `Hash<K>` ------
    _fn("map_new", (), _map(K, V),
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_new", Binding.CALL)),
    _fn("map_insert", (_map(K, V), K, V), _map(K, V),
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_insert", Binding.CALL)),
    _fn("map_get", (_map(K, V), K), _option(V),
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_get", Binding.CALL)),
    _fn("map_contains", (_map(K, V), K), BOOL,
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_contains", Binding.CALL)),
    _fn("map_remove", (_map(K, V), K), _map(K, V),
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_remove", Binding.CALL)),
    _fn("map_size", (_map(K, V),), INT,
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_size")),
    _fn("map_keys", (_map(K, V),), _array(K),
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_keys", Binding.CALL)),
    _fn("map_values", (_map(K, V),), _array(V),
        forall=("K", "V"), constraints=_MAP_K, since="0.0.94",
        lowering=Inline("_translate_map_values", Binding.CALL)),
    # --- Set<T>: functions of the module, one per element
    # representation (`vera.wasm.hamt`, #1676); `Eq<T>` and `Hash<T>` --
    _fn("set_new", (), _set(T),
        forall=("T",), constraints=_SET_T, since="0.0.95",
        lowering=Inline("_translate_set_new", Binding.CALL)),
    _fn("set_add", (_set(T), T), _set(T),
        forall=("T",), constraints=_SET_T, since="0.0.95",
        lowering=Inline("_translate_set_add", Binding.CALL)),
    _fn("set_contains", (_set(T), T), BOOL,
        forall=("T",), constraints=_SET_T, since="0.0.95",
        lowering=Inline("_translate_set_contains", Binding.CALL)),
    _fn("set_remove", (_set(T), T), _set(T),
        forall=("T",), constraints=_SET_T, since="0.0.95",
        lowering=Inline("_translate_set_remove", Binding.CALL)),
    _fn("set_size", (_set(T),), INT,
        forall=("T",), constraints=_SET_T, since="0.0.95",
        lowering=Inline("_translate_set_size")),
    _fn("set_to_array", (_set(T),), _array(T),
        forall=("T",), constraints=_SET_T, since="0.0.95",
        lowering=Inline("_translate_set_to_array", Binding.CALL)),
    # --- Decimal: construction, conversion, arithmetic, comparison,
    # rounding.  A unary operation's literals are its import's parameter
    # and result types, which its emitter reads to wrap and unwrap -------
    _fn("decimal_from_int", (INT,), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_unary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_from_int", "i64", "i32"))),
    _fn("decimal_from_float", (FLOAT64,), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_from_float", "decimal",
                      Binding.CALL),
        domain=_DECIMAL_FROM_FLOAT_DOMAIN),
    _fn("decimal_from_string", (STRING,), _option(_DECIMAL), since="0.0.97",
        lowering=Host("_translate_decimal_from_string", "decimal", Binding.CALL)),
    _fn("decimal_to_string", (_DECIMAL,), STRING, since="0.0.97",
        lowering=Host("_translate_decimal_to_string", "decimal", Binding.CALL)),
    _fn("decimal_to_float", (_DECIMAL,), FLOAT64, since="0.0.97",
        lowering=Host("_translate_decimal_unary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_to_float", "i32", "f64"))),
    _fn("decimal_add", (_DECIMAL, _DECIMAL), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_binary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_add",))),
    _fn("decimal_sub", (_DECIMAL, _DECIMAL), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_binary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_sub",))),
    _fn("decimal_mul", (_DECIMAL, _DECIMAL), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_binary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_mul",))),
    _fn("decimal_div", (_DECIMAL, _DECIMAL), _option(_DECIMAL), since="0.0.97",
        lowering=Host("_translate_decimal_div", "decimal", Binding.CALL)),
    _fn("decimal_neg", (_DECIMAL,), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_unary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_neg", "i32", "i32"))),
    _fn("decimal_compare", (_DECIMAL, _DECIMAL), _ORDERING, since="0.0.97",
        lowering=Host("_translate_decimal_compare", "decimal", Binding.CALL)),
    _fn("decimal_eq", (_DECIMAL, _DECIMAL), BOOL, since="0.0.97",
        lowering=Host("_translate_decimal_eq", "decimal", Binding.CALL)),
    _fn("decimal_round", (_DECIMAL, INT), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_round", "decimal", Binding.CALL)),
    _fn("decimal_abs", (_DECIMAL,), _DECIMAL, since="0.0.97",
        lowering=Host("_translate_decimal_unary", "decimal", Binding.CALL_EXTRA,
                      ("decimal_abs", "i32", "i32"))),
    # --- Strings ----------------------------------------------------------
    _fn("string_length", (STRING,), NAT,
        since="0.0.50", lowering=Inline("_translate_string_length")),
    _fn("string_concat", (STRING, STRING), STRING,
        since="0.0.50", lowering=Inline("_translate_string_concat")),
    _fn("string_slice", (STRING, NAT, NAT), STRING,
        since="0.0.50", lowering=Inline("_translate_string_slice"),
        domain=_SLICE_DOMAIN),
    _fn("string_char_code", (STRING, INT), NAT,
        since="0.0.50", lowering=Inline("_translate_char_code"),
        domain=_CHAR_CODE_DOMAIN),
    _fn("string_from_char_code", (NAT,), STRING,
        since="0.0.74", lowering=Inline("_translate_from_char_code"),
        domain=_FROM_CHAR_CODE_DOMAIN),
    _fn("string_repeat", (STRING, NAT), STRING,
        since="0.0.75",
        lowering=Inline("_translate_string_repeat"),
        domain=_STRING_REPEAT_DOMAIN),
    # --- Parsing and encoding ---------------------------------------------
    _fn("parse_nat", (STRING,), _result(NAT, STRING),
        since="0.0.50", lowering=Inline("_translate_parse_nat")),
    _fn("parse_int", (STRING,), _result(INT, STRING),
        since="0.0.77", lowering=Inline("_translate_parse_int")),
    _fn("parse_float64", (STRING,), _result(FLOAT64, STRING),
        since="0.0.50", lowering=Inline("_translate_parse_float64")),
    _fn("parse_bool", (STRING,), _result(BOOL, STRING),
        since="0.0.77", lowering=Inline("_translate_parse_bool")),
    _fn("base64_encode", (STRING,), STRING,
        since="0.0.79", lowering=Inline("_translate_base64_encode")),
    # A `String` and an `Array<Byte>` are both a (ptr, len) pair over
    # one-byte cells, so the string's encoder encodes bytes (#1711);
    # `base64_decode` is the library's, the bytes held to `bytes_to_string`
    # (#509).
    _fn("base64_encode_bytes", (_array(BYTE),), STRING,
        since="0.2.4", lowering=Inline("_translate_base64_encode")),
    _fn("base64_decode_bytes", (STRING,), _result(_array(BYTE), STRING),
        since="0.2.4", lowering=Inline("_translate_base64_decode")),
    # --- UTF-8 between `String` and `Array<Byte>` (#1711) ------------------
    _fn("string_to_bytes", (STRING,), _array(BYTE),
        since="0.2.4", lowering=Inline("_translate_string_to_bytes")),
    _fn("bytes_to_string", (_array(BYTE),), _result(STRING, STRING),
        since="0.2.4", lowering=Inline("_translate_bytes_to_string")),
    _fn("url_encode", (STRING,), STRING,
        since="0.0.80", lowering=Inline("_translate_url_encode")),
    _fn("url_decode", (STRING,), _result(STRING, STRING),
        since="0.0.80", lowering=Inline("_translate_url_decode")),
    _fn("url_parse", (STRING,), _result(_URL_PARTS, STRING),
        since="0.0.81", lowering=Inline("_translate_url_parse")),
    _fn("url_join", (_URL_PARTS,), STRING,
        since="0.0.81", lowering=Inline("_translate_url_join")),
    # --- Markdown (§9.7.3): host imports -----------------------------------
    _fn("md_parse", (STRING,), _result(_MD, STRING),
        since="0.0.84", lowering=Host("_translate_md_parse", "md")),
    _fn("md_render", (_MD,), STRING,
        since="0.0.84", lowering=Host("_translate_md_render", "md")),
    _fn("md_has_heading", (_MD, NAT), BOOL,
        since="0.0.84", lowering=Host("_translate_md_has_heading", "md")),
    _fn("md_has_code_block", (_MD, STRING), BOOL,
        since="0.0.84", lowering=Host("_translate_md_has_code_block", "md")),
    _fn("md_extract_code_blocks", (_MD, STRING), _array(STRING),
        since="0.0.84", lowering=Host("_translate_md_extract_code_blocks", "md")),
    # --- Html (§9.7.4): host imports; `html_attr` is the library's ------
    _fn("html_parse", (STRING,), _result(_HTML, STRING),
        since="0.0.100", lowering=Host("_translate_html_parse", "html")),
    _fn("html_to_string", (_HTML,), STRING,
        since="0.0.100", lowering=Host("_translate_html_to_string", "html")),
    _fn("html_query", (_HTML, STRING), _array(_HTML),
        since="0.0.100", lowering=Host("_translate_html_query", "html")),
    _fn("html_text", (_HTML,), STRING,
        since="0.0.100", lowering=Host("_translate_html_text", "html")),
    # --- Regex (§9.6.15): host imports ------------------------------------
    _fn("regex_match", (STRING, STRING), _result(BOOL, STRING),
        since="0.0.86", lowering=Host("_translate_regex_match", "regex")),
    _fn("regex_find", (STRING, STRING), _result(_option(STRING), STRING),
        since="0.0.86", lowering=Host("_translate_regex_find", "regex")),
    _fn("regex_find_all", (STRING, STRING), _result(_array(STRING), STRING),
        since="0.0.86", lowering=Host("_translate_regex_find_all", "regex")),
    _fn("regex_replace", (STRING, STRING, STRING), _result(STRING, STRING),
        since="0.0.86", lowering=Host("_translate_regex_replace", "regex")),
    # --- Async: `effects(<Async>)`; a fused `async(Http.get/post)` and its
    # `await` call the async rows below (#841) ---------------------------
    _fn("async", (T,), _future(T),
        forall=("T",), effect=_ASYNC, since="0.0.82",
        lowering=Inline("_translate_async")),
    _fn("await", (_future(T),), T,
        forall=("T",), effect=_ASYNC, since="0.0.82",
        lowering=Inline("_translate_await")),
    # --- Conversions to String --------------------------------------------
    _fn("int_to_string", (INT,), STRING,
        since="0.0.64", lowering=Inline("_translate_to_string")),
    _fn("bool_to_string", (BOOL,), STRING,
        since="0.0.64", lowering=Inline("_translate_bool_to_string")),
    _fn("nat_to_string", (NAT,), STRING,
        since="0.0.64", lowering=Inline("_translate_nat_to_string")),
    _fn("byte_to_string", (BYTE,), STRING,
        since="0.0.64", lowering=Inline("_translate_byte_to_string")),
    _fn("float_to_string", (FLOAT64,), STRING,
        since="0.0.64", lowering=Inline("_translate_float_to_string")),
    _fn("string_strip", (STRING,), STRING,
        since="0.0.50", lowering=Inline("_translate_strip")),
    # --- String search and transformation ----------------------------------
    _fn("string_contains", (STRING, STRING), BOOL,
        since="0.0.73", lowering=Inline("_translate_string_contains")),
    _fn("string_starts_with", (STRING, STRING), BOOL,
        since="0.0.73", lowering=Inline("_translate_starts_with")),
    _fn("string_ends_with", (STRING, STRING), BOOL,
        since="0.0.73", lowering=Inline("_translate_ends_with")),
    _fn("string_index_of", (STRING, STRING), _option(NAT),
        since="0.0.73", lowering=Inline("_translate_index_of")),
    _fn("string_upper", (STRING,), STRING,
        since="0.0.73", lowering=Inline("_translate_to_upper")),
    _fn("string_lower", (STRING,), STRING,
        since="0.0.73", lowering=Inline("_translate_to_lower")),
    _fn("string_replace", (STRING, STRING, STRING), STRING,
        since="0.0.73", lowering=Inline("_translate_replace")),
    _fn("string_split", (STRING, STRING), _array(STRING),
        since="0.0.73", lowering=Inline("_translate_split")),
    _fn("string_join", (_array(STRING), STRING), STRING,
        since="0.0.73", lowering=Inline("_translate_join")),
    # --- String utilities (#470): `string_chars`, and the structural
    # splits `string_split` cannot express with one delimiter ----------
    _fn("string_lines", (STRING,), _array(STRING),
        since="0.0.118", lowering=Inline("_translate_string_lines")),
    _fn("string_words", (STRING,), _array(STRING),
        since="0.0.118", lowering=Inline("_translate_string_words")),
    _fn("string_pad_start", (STRING, NAT, STRING), STRING,
        since="0.0.118",
        lowering=Inline("_translate_string_pad_start"),
        domain=_STRING_PAD_DOMAIN),
    _fn("string_pad_end", (STRING, NAT, STRING), STRING,
        since="0.0.118",
        lowering=Inline("_translate_string_pad_end"),
        domain=_STRING_PAD_DOMAIN),
    _fn("string_trim_start", (STRING,), STRING,
        since="0.0.118", lowering=Inline("_translate_string_trim_start")),
    _fn("string_trim_end", (STRING,), STRING,
        since="0.0.118", lowering=Inline("_translate_string_trim_end")),
    # --- Numeric ------------------------------------------------------------
    _fn("abs", (INT,), NAT,
        since="0.0.70", lowering=Inline("_translate_abs", Binding.ARGS_AT)),
    _fn("min", (INT, INT), INT,
        since="0.0.70", lowering=Inline("_translate_min")),
    _fn("max", (INT, INT), INT,
        since="0.0.70", lowering=Inline("_translate_max")),
    _fn("floor", (FLOAT64,), INT,
        since="0.0.70", lowering=Inline("_translate_floor", Binding.ARGS_AT)),
    _fn("ceil", (FLOAT64,), INT,
        since="0.0.70", lowering=Inline("_translate_ceil", Binding.ARGS_AT)),
    _fn("round", (FLOAT64,), INT,
        since="0.0.70", lowering=Inline("_translate_round", Binding.ARGS_AT)),
    _fn("sqrt", (FLOAT64,), FLOAT64,
        since="0.0.70", lowering=Inline("_translate_sqrt")),
    _fn("pow", (FLOAT64, INT), FLOAT64,
        since="0.0.70", lowering=Inline("_translate_pow")),
    # --- Logarithms and trigonometry (#467): host imports, since WASM has
    # no instruction for them.  Both hosts return NaN outside the domain
    # and -Infinity at a logarithm's pole (#790) ---------------------------
    _fn("log", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("log2", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("log10", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("sin", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("cos", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("tan", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("asin", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("acos", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("atan", (FLOAT64,), FLOAT64,
        since="0.0.116", lowering=Host("_translate_math_unary_host", "math", Binding.NAMED)),
    _fn("atan2", (FLOAT64, FLOAT64), FLOAT64,
        since="0.0.116", lowering=Host("_translate_atan2", "math")),
    # --- Constants and numeric utilities (#467), written in WAT.  Both
    # clamps compute `min(max(v, lo), hi)` under their `lo <= hi` domain,
    # which the call checks first (#1978) --------------------------------
    _fn("pi", (), FLOAT64,
        since="0.0.116", lowering=Inline("_translate_pi", Binding.NONE)),
    _fn("e", (), FLOAT64,
        since="0.0.116", lowering=Inline("_translate_e", Binding.NONE)),
    _fn("sign", (INT,), INT,
        since="0.0.116", lowering=Inline("_translate_sign")),
    _fn("clamp", (INT, INT, INT), INT,
        since="0.0.116", lowering=Inline("_translate_clamp"),
        domain=_CLAMP_DOMAIN),
    _fn("float_clamp", (FLOAT64, FLOAT64, FLOAT64), FLOAT64,
        since="0.0.116",
        lowering=Inline("_translate_float_clamp"),
        domain=_FLOAT_CLAMP_DOMAIN),
    # --- Numeric conversions ------------------------------------------------
    _fn("int_to_float", (INT,), FLOAT64,
        since="0.0.71", lowering=Inline("_translate_to_float")),
    _fn("float_to_int", (FLOAT64,), INT,
        since="0.0.71", lowering=Inline("_translate_float_to_int", Binding.ARGS_AT)),
    _fn("nat_to_int", (NAT,), INT,
        since="0.0.71", lowering=Inline("_translate_nat_to_int")),
    _fn("int_to_nat", (INT,), _option(NAT),
        since="0.0.71", lowering=Inline("_translate_int_to_nat")),
    _fn("byte_to_int", (BYTE,), INT,
        since="0.0.71", lowering=Inline("_translate_byte_to_int")),
    _fn("int_to_byte", (INT,), _option(BYTE),
        since="0.0.71", lowering=Inline("_translate_int_to_byte")),
    # --- Float64 predicates and special values --------------------------
    _fn("float_is_nan", (FLOAT64,), BOOL,
        since="0.0.72", lowering=Inline("_translate_is_nan")),
    _fn("float_is_infinite", (FLOAT64,), BOOL,
        since="0.0.72", lowering=Inline("_translate_is_infinite")),
    _fn("nan", (), FLOAT64,
        since="0.0.72", lowering=Inline("_translate_nan", Binding.NONE)),
    _fn("infinity", (), FLOAT64,
        since="0.0.72", lowering=Inline("_translate_infinity", Binding.NONE)),
)

#: The version that first registered each function the standard library
#: declares in Vera: the one fact of a library function's record its
#: declaration has no place for.  Every other part of the record is built
#: from the declaration (:func:`vera.prelude.library_builtins`), which
#: refuses to build when these keys are not exactly the library's
#: functions, so a function added to the library is added here too.
LIBRARY_SINCE: Mapping[str, str] = {
    # --- Option / Result combinators (`option.vera`, `result.vera`) -------
    "option_unwrap_or": "0.0.89",
    "option_map": "0.0.89",
    "option_and_then": "0.0.89",
    "result_unwrap_or": "0.0.89",
    "result_map": "0.0.89",
    # --- Json: parse, stringify, the utilities and the typed accessors
    # (`json.vera`, #366, #1731) ----------------------------------------
    "json_parse": "0.0.98",
    "json_stringify": "0.0.98",
    "json_get": "0.0.98",
    "json_array_get": "0.0.98",
    "json_array_length": "0.0.98",
    "json_keys": "0.0.98",
    "json_has_field": "0.0.98",
    "json_type": "0.0.98",
    "json_as_string": "0.0.119",
    "json_as_number": "0.0.119",
    "json_as_bool": "0.0.119",
    "json_as_int": "0.0.119",
    "json_as_array": "0.0.119",
    "json_as_object": "0.0.119",
    "json_get_string": "0.0.119",
    "json_get_number": "0.0.119",
    "json_get_bool": "0.0.119",
    "json_get_int": "0.0.119",
    "json_get_array": "0.0.119",
    # --- Html (`html.vera`) ----------------------------------------------
    "html_attr": "0.0.100",
    # --- The character boundary, the functions by character, base64_decode
    # (`string.vera`, #509) ---------------------------------------------
    "string_is_char_boundary": "0.2.12",
    "string_chars": "0.0.118",
    "string_reverse": "0.0.118",
    "base64_decode": "0.0.79",
    # --- String classifiers and capitalization (`string.vera`, #509) -----
    "string_is_digit": "0.2.12",
    "string_is_alpha": "0.2.12",
    "string_is_alphanumeric": "0.2.12",
    "string_is_whitespace": "0.2.12",
    "string_is_upper": "0.2.12",
    "string_is_lower": "0.2.12",
    "string_capitalize": "0.2.12",
}


class _Registry(MutableMapping[str, BuiltinSpec]):
    """:data:`BUILTINS`: the records this module writes, then the
    library's, built from their declarations the first time the registry
    is read (:func:`vera.prelude.library_builtins`), not when this module
    is imported: building them parses the library, and this module's own
    tables (:data:`INTRINSICS`, the import-time validation) read only the
    written records (``_WRITTEN``).  No module reads it as it is imported,
    so a command that reads no program (``vera version``) parses no
    library.  A name both sides hold is refused.

    A dict once built, as the registry was before the library's records
    were built here: a test replaces a record with ``monkeypatch.setitem``
    to watch a reader follow it.
    """

    def __init__(self, written: Mapping[str, BuiltinSpec]) -> None:
        self._written = written
        self._rows: dict[str, BuiltinSpec] | None = None

    def _all(self) -> dict[str, BuiltinSpec]:
        if self._rows is None:
            from vera.prelude import library_builtins

            rows = dict(self._written)
            for spec in library_builtins():
                if spec.name in rows:  # pragma: no cover — table typo
                    raise ValueError(
                        f"built-in {spec.name!r} is written in vera/builtins.py"
                        " and declared in the library")
                rows[spec.name] = spec
            self._rows = rows
        return self._rows

    def __getitem__(self, name: str) -> BuiltinSpec:
        return self._all()[name]

    def __setitem__(self, name: str, spec: BuiltinSpec) -> None:
        self._all()[name] = spec

    def __delitem__(self, name: str) -> None:
        del self._all()[name]

    def __iter__(self) -> Iterator[str]:
        return iter(self._all())

    def __len__(self) -> int:
        return len(self._all())


#: Every built-in function, in the order ``TypeEnv`` registers them: the
#: ones this module writes, then the library's, in its files' order.
BUILTINS: Mapping[str, BuiltinSpec] = _Registry(_WRITTEN)


def listed_builtins() -> list[str]:
    """The built-ins a program calls by name, in the registry's order: every
    record but one in the library's reserved namespace
    (:func:`vera.prelude.in_library_namespace`, #1731), an inline lowering
    only the library's bodies call, which a program cannot name.  What
    ``vera builtins`` lists, the site counts and the rendered tables read.
    """
    from vera.prelude import in_library_namespace

    return [name for name in BUILTINS if not in_library_namespace(name)]

#: The ability operations code generation lowers by name (§9.8).
ABILITY_INTRINSICS: Mapping[str, AbilityIntrinsic] = {
    i.name: i for i in (
        AbilityIntrinsic("show", "Show", 1,
                         Inline("_translate_show", Binding.ARGS_CALL)),
        AbilityIntrinsic("hash", "Hash", 1, Inline("_translate_hash")),
    )
}


def _intrinsics() -> dict[str, Intrinsic]:
    out: dict[str, Intrinsic] = {}
    # The records written here: every built-in with an emitter.  A library
    # function's record is the library's, and its body is compiled.
    for spec in _WRITTEN.values():
        if not isinstance(spec.lowering, Prelude):
            out[spec.name] = Intrinsic(spec.name, spec.arity, spec.lowering)
    for name, ability_op in ABILITY_INTRINSICS.items():
        if name in out:  # pragma: no cover — table typo
            raise ValueError(f"ability intrinsic {name!r} is also a built-in")
        out[name] = Intrinsic(name, ability_op.arity, ability_op.lowering)
    return out


#: What ``_translate_call`` lowers in place of a call, by name: every
#: built-in with an emitter and every ability intrinsic, at its arity.
INTRINSICS: Mapping[str, Intrinsic] = _intrinsics()


def trap_rows(name: str) -> list[TrapEmitter]:
    """The ``TRAP_EMITTERS`` rows of intrinsic *name*'s emitter: the checks
    its translation can trap at, each with its kind."""
    intrinsic = INTRINSICS.get(name)
    if intrinsic is None:
        return []
    suffix = ":" + intrinsic.lowering.emitter
    rows = [row for key, row in TRAP_EMITTERS.items() if key.endswith(suffix)]
    spec = BUILTINS.get(name)
    if spec is not None and spec.domain is not None:
        # The domain is checked at the call, by the one domain emitter.
        rows.append(TRAP_EMITTERS[DOMAIN_CHECK_EMITTERS[spec.domain.kind]])
    return rows


# =====================================================================
# Host imports
# =====================================================================


class Style(enum.Enum):
    """How an import's ``(func ...)`` writes its types."""

    GROUPED = "grouped"
    """``(param i32 i32) (result i32)``."""
    SEPARATE = "separate"
    """``(param i32) (param i32) (result i32)``."""


class Gate(enum.Enum):
    """What decides that a family's import is declared."""

    NAMES = "names"
    """The module used it: code generation recorded its name."""
    FLAG = "flag"
    """A flag of code generation holds: every row of the family."""
    CELL = "cell"
    """Once for each ``State`` cell the module uses."""


@dataclass(frozen=True)
class HostFamily:
    name: str
    style: Style
    gate: Gate


@dataclass(frozen=True)
class HostImport:
    """One ``(import "vera" ...)`` declaration code generation can emit."""

    name: str
    family: str
    #: WAT value types.  In a ``State`` row, ``"C"`` stands for the cell's
    #: type.
    params: tuple[str, ...] = ()
    results: tuple[str, ...] = ()
    #: ``"cell"`` for a ``State`` row, declared once per cell under the
    #: cell's family (``state_get_Int``), or ``""``.
    instance: str = ""
    #: The built-in or effect operation the import implements; empty for
    #: the runtime's own imports.
    serves: str = ""
    #: The declaration as its owner writes it, for an import whose WAT
    #: another module states (the trap signal's, ``vera.trap_registry``).
    line: str = ""
    needs_alloc: bool = False
    needs_memory: bool = False
    needs_wrap_table: bool = False
    #: The WASI worlds whose component implements the import
    #: (``vera/codegen/wasi.py``): ``WASI_CLI``, ``WASI_SERVER``, both, or
    #: neither, and a module that declares it for another world is refused.
    wasi: tuple[str, ...] = ()
    #: The import returns a byte or an error as one ``i32`` (``0..255`` the
    #: byte, ``-1`` the end of input, any other value the address of an
    #: ``Err`` the host allocated), which the module's
    #: :data:`HOST_BYTE_RESULT` makes the operation's ``Result<Byte,
    #: String>`` from (#1731).
    byte_result: bool = False


#: The module function every call of a :attr:`HostImport.byte_result`
#: import is followed by: the one place the number such an import returns
#: becomes a ``Result<Byte, String>`` (``vera/codegen/assembly.py``).
HOST_BYTE_RESULT = "host_byte_result"

#: What :data:`HOST_BYTE_RESULT` puts before the sentence of a failure a
#: host returns, so that no failure is ever ``Err("EOF")``, the end of
#: input, whatever its host's own words (spec §9.5.1).  Both byte-result
#: imports read standard input.
HOST_BYTE_FAILURE = "stdin: "


#: The two worlds of ``--target wasi-p2``: the command and the HTTP server.
WASI_CLI = "cli"
WASI_SERVER = "server"
_BOTH = (WASI_CLI, WASI_SERVER)

#: The families, in the order a module declares their imports.
HOST_FAMILIES: tuple[HostFamily, ...] = (
    HostFamily("io", Style.GROUPED, Gate.NAMES),
    HostFamily("md", Style.GROUPED, Gate.NAMES),
    HostFamily("regex", Style.GROUPED, Gate.NAMES),
    HostFamily("decimal", Style.SEPARATE, Gate.NAMES),
    HostFamily("wrap", Style.SEPARATE, Gate.FLAG),
    HostFamily("html", Style.GROUPED, Gate.NAMES),
    HostFamily("http", Style.GROUPED, Gate.NAMES),
    HostFamily("async", Style.GROUPED, Gate.NAMES),
    HostFamily("inference", Style.GROUPED, Gate.NAMES),
    HostFamily("db", Style.GROUPED, Gate.NAMES),
    HostFamily("random", Style.GROUPED, Gate.NAMES),
    HostFamily("math", Style.GROUPED, Gate.NAMES),
    HostFamily("hash", Style.GROUPED, Gate.NAMES),
    HostFamily("contract", Style.GROUPED, Gate.FLAG),
    HostFamily("trap", Style.GROUPED, Gate.FLAG),
    HostFamily("state", Style.GROUPED, Gate.CELL),
)


def _io(name: str, params: tuple[str, ...], results: tuple[str, ...],
        *, alloc: bool = False, server: bool = False,
        byte_result: bool = False) -> HostImport:
    """An IO operation: the cli world's adapter implements every one, and
    the server world's the four a request handler can use."""
    return HostImport(name, "io", params, results, serves=f"IO.{name}",
                      needs_alloc=alloc,
                      wasi=_BOTH if server else (WASI_CLI,),
                      byte_result=byte_result)


def _md(name: str, params: tuple[str, ...], results: tuple[str, ...]) -> HostImport:
    return HostImport(name, "md", params, results, serves=name, needs_alloc=True)


def _regex(name: str, params: tuple[str, ...]) -> HostImport:
    return HostImport(name, "regex", params, ("i32",), serves=name,
                      needs_alloc=True)


def _handle(family: str, name: str, params: tuple[str, ...],
            results: tuple[str, ...]) -> HostImport:
    """A Decimal import: its value lives on the GC heap behind a wrapper
    the wrap table reclaims (#573)."""
    return HostImport(name, family, params, results, serves=name,
                      needs_alloc=True, needs_memory=True, needs_wrap_table=True)


def _heap(family: str, name: str, params: tuple[str, ...],
          results: tuple[str, ...], serves: str = "", *,
          wrap: bool = False) -> HostImport:
    """An import whose result the host allocates in the module's memory."""
    return HostImport(name, family, params, results, serves=serves or name,
                      needs_alloc=True, needs_memory=True, needs_wrap_table=wrap)


def _scalar(family: str, name: str, params: tuple[str, ...],
            results: tuple[str, ...], serves: str = "",
            *, wasi: tuple[str, ...] = ()) -> HostImport:
    return HostImport(name, family, params, results, serves=serves or name,
                      wasi=wasi)


_I32_PAIR = ("i32", "i32")

#: Every host import, in the order a module declares them.
HOST_IMPORTS: tuple[HostImport, ...] = (
    # --- IO effect operations (#463, #618) ------------------------------
    _io("args", (), _I32_PAIR, alloc=True),
    _io("exit", ("i64",), ()),
    _io("get_env", _I32_PAIR, ("i32",), alloc=True),
    _io("print", _I32_PAIR, (), server=True),
    _io("read_bytes", _I32_PAIR, ("i32",), alloc=True),
    # #1731: one byte of standard input each; the library defines
    # `IO.read_line` and `IO.read_char` over them.
    _io("read_key_byte", (), ("i32",), alloc=True, byte_result=True),
    _io("read_stdin_byte", (), ("i32",), alloc=True, byte_result=True),
    _io("sleep", ("i64",), (), server=True),
    _io("stderr", _I32_PAIR, (), server=True),
    _io("time", (), ("i64",), server=True),
    _io("write_bytes", ("i32", "i32", "i32", "i32"), ("i32",), alloc=True),
    # --- Markdown (§9.7.3) --------------------------------------------------
    _md("md_extract_code_blocks", ("i32", "i32", "i32"), _I32_PAIR),
    _md("md_has_code_block", ("i32", "i32", "i32"), ("i32",)),
    _md("md_has_heading", ("i32", "i64"), ("i32",)),
    _md("md_parse", _I32_PAIR, ("i32",)),
    _md("md_render", ("i32",), _I32_PAIR),
    # --- Regex (§9.6.15) ------------------------------------------------------
    _regex("regex_find", ("i32", "i32", "i32", "i32")),
    _regex("regex_find_all", ("i32", "i32", "i32", "i32")),
    _regex("regex_match", ("i32", "i32", "i32", "i32")),
    _regex("regex_replace", ("i32", "i32", "i32", "i32", "i32", "i32")),
    # --- Decimal: a handle into the host's store (#573 phase 3) -------------
    _handle("decimal", "decimal_abs", ("i32",), ("i32",)),
    _handle("decimal", "decimal_add", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_compare", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_div", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_eq", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_from_float", ("f64",), ("i32",)),
    _handle("decimal", "decimal_from_int", ("i64",), ("i32",)),
    _handle("decimal", "decimal_from_string", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_mul", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_neg", ("i32",), ("i32",)),
    _handle("decimal", "decimal_round", ("i32", "i64"), ("i32",)),
    _handle("decimal", "decimal_sub", _I32_PAIR, ("i32",)),
    _handle("decimal", "decimal_to_float", ("i32",), ("f64",)),
    _handle("decimal", "decimal_to_string", ("i32",), _I32_PAIR),
    # --- The wrap table's destructor (#573): declared when any wrapper
    # is, and called by `$gc_collect`'s phase 2c ----------------------------
    HostImport("host_decref_handle", "wrap", ("i32", "i32")),
    # --- Html: the parser builds an `HtmlElement`'s `Map` through the
    # module's own functions (#1676) ----------------------------------------
    _heap("html", "html_parse", _I32_PAIR, ("i32",)),
    _heap("html", "html_to_string", ("i32",), _I32_PAIR),
    _heap("html", "html_query", ("i32", "i32", "i32"), _I32_PAIR),
    _heap("html", "html_text", ("i32",), _I32_PAIR),
    # --- Http effect operations --------------------------------------------
    _heap("http", "http_get", _I32_PAIR, ("i32",), "Http.get"),
    _heap("http", "http_post", ("i32", "i32", "i32", "i32"), ("i32",), "Http.post"),
    # --- Fused async (#841): `async(Http.get/post)` returns a future the
    # wrap table reclaims, and `await` of one blocks on `async_await` ------
    _heap("async", "async_http_get", _I32_PAIR, ("i32",), "Http.get", wrap=True),
    _heap("async", "async_http_post", ("i32", "i32", "i32", "i32"), ("i32",),
          "Http.post", wrap=True),
    _heap("async", "async_await", ("i32",), ("i32",), "await"),
    # --- Inference and DB effect operations (#229) --------------------------
    _heap("inference", "inference_complete", _I32_PAIR, ("i32",),
          "Inference.complete"),
    _heap("db", "db_query", ("i32", "i32", "i32", "i32"), ("i32",), "DB.query"),
    _heap("db", "db_execute", ("i32", "i32", "i32", "i32"), ("i32",), "DB.execute"),
    # --- Random effect operations (#465): scalars, nothing allocated --------
    _scalar("random", "random_int", ("i64", "i64"), ("i64",), "Random.random_int", wasi=_BOTH),
    _scalar("random", "random_float", (), ("f64",), "Random.random_float", wasi=_BOTH),
    _scalar("random", "random_bool", (), ("i32",), "Random.random_bool", wasi=_BOTH),
    # --- Math (#467) ---------------------------------------------------------
    _scalar("math", "log", ("f64",), ("f64",)),
    _scalar("math", "log2", ("f64",), ("f64",)),
    _scalar("math", "log10", ("f64",), ("f64",)),
    _scalar("math", "sin", ("f64",), ("f64",)),
    _scalar("math", "cos", ("f64",), ("f64",)),
    _scalar("math", "tan", ("f64",), ("f64",)),
    _scalar("math", "asin", ("f64",), ("f64",)),
    _scalar("math", "acos", ("f64",), ("f64",)),
    _scalar("math", "atan", ("f64",), ("f64",)),
    _scalar("math", "atan2", ("f64", "f64"), ("f64",)),
    # --- The key a `Map`'s or `Set`'s `String` hash draws, one 64-bit word
    # a call, twice per instantiation (#1736) ----------------------------------
    HostImport("hash_key", "hash", (), ("i64",), wasi=_BOTH),
    # --- The two signals a failing check calls before it traps (#1479) -----
    HostImport(CONTRACT_SIGNAL, "contract", ("i32", "i32"), wasi=_BOTH),
    HostImport(TRAP_SIGNAL, "trap", line=TRAP_IMPORT_WAT, wasi=_BOTH),
    # --- State<T>: four imports per cell, its family mangled (#914) ---------
    HostImport("state_get", "state", (), ("C",), "cell", serves="State.get"),
    HostImport("state_put", "state", ("C",), (), "cell", serves="State.put"),
    HostImport("state_push", "state", (), (), "cell"),
    HostImport("state_pop", "state", (), (), "cell"),
)

#: The rows by name.
HOST_IMPORT_BY_NAME: Mapping[str, HostImport] = {row.name: row for row in HOST_IMPORTS}

_STYLE: Mapping[str, Style] = {f.name: f.style for f in HOST_FAMILIES}

def family_rows(family: str) -> Iterator[HostImport]:
    """A family's rows, in the order a module declares them."""
    return (row for row in HOST_IMPORTS if row.family == family)


#: The ``instance`` of a ``State`` row: named by :func:`cell_lines`.
CELL = "cell"

_CELL_ROWS = tuple(row for row in HOST_IMPORTS if row.instance == CELL)


def host_import(name: str) -> HostImport | None:
    """The row a declared import *name* is an instance of, or None: the
    row's own name, or a ``State`` cell's, the row's name and the cell's
    family (``state_get_Int``)."""
    row = HOST_IMPORT_BY_NAME.get(name)
    if row is not None:
        return row
    return next((r for r in _CELL_ROWS if name.startswith(r.name + "_")), None)


class Failure(enum.Enum):
    """The failure value of a host-backed built-in's result type (#1502)."""

    ERR = "Err"
    """``Result<T, String>``: ``Err`` with a message."""
    NONE = "None"
    """``Option<T>``: ``None``."""


def host_failure(row: HostImport) -> Failure | None:
    """The failure value of the built-in *row* serves, or None.

    A host import that serves a built-in whose result type has a failure
    value returns it for any exception its host raises on an input the
    signature accepts (spec §12.7.4): the wrapper the Python host binds it
    under (``vera.runtime.boundary``) and the browser runtime's
    ``FAILURE_VALUED`` read this.  Derived from the signature, so a new
    host built-in returning a ``Result`` or an ``Option`` joins without an
    edit.  Effect operations are not built-ins and are not covered.
    """
    spec = _WRITTEN.get(row.serves)  # a `Host` record is a written one
    if spec is None or not isinstance(spec.lowering, Host):
        return None
    ret = spec.signature.ret
    if isinstance(ret, AdtType) and ret.name == "Result":
        return Failure.ERR
    if isinstance(ret, AdtType) and ret.name == "Option":
        return Failure.NONE
    return None


def wasi_refused(world: str) -> tuple[str, ...]:
    """The families a module calls by name whose rows *world*'s component
    implements none of, in :data:`HOST_FAMILIES`' order: a module that
    declares one of their imports is refused for that world."""
    return tuple(
        f.name for f in HOST_FAMILIES
        if f.gate is Gate.NAMES
        and not any(world in row.wasi for row in family_rows(f.name)))


def _func(name: str, params: tuple[str, ...], results: tuple[str, ...],
          style: Style) -> str:
    if style is Style.GROUPED:
        pieces = ([f"(param {' '.join(params)})"] if params else []) + (
            [f"(result {' '.join(results)})"] if results else [])
    else:
        pieces = [f"(param {p})" for p in params] + [f"(result {r})" for r in results]
    return f"(func $vera.{name}" + "".join(" " + piece for piece in pieces) + ")"


def import_line(name: str) -> str:
    """The declaration of import *name*, a row's name."""
    row = HOST_IMPORT_BY_NAME.get(name)
    if row is None or row.instance == CELL:
        raise KeyError(f"no host import declares {name!r}")
    if row.line:
        return row.line
    sig = _func(name, row.params, row.results, _STYLE[row.family])
    return f'  (import "vera" "{name}" {sig})'


def declaration_lines(family: str, names: Collection[str]) -> list[str]:
    """The declarations of *family*'s imports among *names*, in the
    family's row order."""
    return [import_line(row.name) for row in family_rows(family) if row.name in names]


def cell_lines(family_symbol: str, wasm_type: str) -> list[str]:
    """The four declarations of a ``State`` cell, its family mangled."""
    lines: list[str] = []
    for row in family_rows("state"):
        name = f"{row.name}_{family_symbol}"
        params = tuple(wasm_type if p == "C" else p for p in row.params)
        results = tuple(wasm_type if r == "C" else r for r in row.results)
        lines.append(
            f'  (import "vera" "{name}" '
            f"{_func(name, params, results, _STYLE[row.family])})")
    return lines


def _validate() -> None:
    """The tables' own consistency, checked when the module loads."""
    families = [f.name for f in HOST_FAMILIES]
    seen: list[str] = []
    for row in HOST_IMPORTS:
        if row.family not in families:  # pragma: no cover — table typo
            raise ValueError(f"host import {row.name}: unknown family {row.family!r}")
        if seen and seen[-1] != row.family and row.family in seen:  # pragma: no cover
            raise ValueError(f"host import {row.name}: family {row.family!r} is split")
        if not seen or seen[-1] != row.family:
            seen.append(row.family)
    if [f for f in families if f in seen] != seen:  # pragma: no cover — table typo
        raise ValueError("host imports are not in HOST_FAMILIES' order")
    if len(HOST_IMPORT_BY_NAME) != len(HOST_IMPORTS):  # pragma: no cover
        raise ValueError("a host import is declared twice")
    for row in HOST_IMPORTS:
        if not set(row.wasi) <= set(_BOTH):  # pragma: no cover — table typo
            raise ValueError(f"host import {row.name}: unknown WASI world in {row.wasi}")
    for row in HOST_IMPORTS:
        slots = {t for t in (*row.params, *row.results) if t.isupper()}
        if slots - ({"C"} if row.instance == CELL else set()):  # pragma: no cover
            raise ValueError(
                f"host import {row.name}: placeholders {sorted(slots)} outside"
                f" a State cell's row")
    # The written records: a library function's lowering is never `Host`.
    for spec in _WRITTEN.values():
        low = spec.lowering
        if isinstance(low, Host):
            served = [r for r in HOST_IMPORTS if r.serves == spec.name]
            if low.family not in families or not served or any(
                    r.family != low.family for r in served):  # pragma: no cover
                raise ValueError(
                    f"built-in {spec.name}: no {low.family!r} host import serves it")
    for row in HOST_IMPORTS:
        builtin = _WRITTEN.get(row.serves)
        ret = builtin.signature.ret if builtin is not None else None
        if (host_failure(row) is Failure.ERR and isinstance(ret, AdtType)
                and ret.type_args[1] != STRING):  # pragma: no cover — table typo
            raise ValueError(
                f"host import {row.name}: a Result whose error is not a String"
                " has no failure value the host can build")


_validate()
