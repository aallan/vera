"""#1502: a 64-bit size is never reduced modulo 2^32.

The class: a built-in's translation took a `@Nat` or `@Int` size, count or
bound as an `i64`, narrowed it to `i32` with `i32.wrap_i64`, and only then
computed or checked a size, so `string_repeat("a", 4294967297)` was `"a"`,
`string_pad_start("a", 4294967298, "x")` was two bytes long and
`array_range(0, 4294967297)` held one element, each with `vera verify`
clean.  The rule (spec §9.6.3, §9.6.14, §9.6.22): a size that depends only
on the arguments and that no heap can hold (a `$alloc` request of 2^31
bytes or more, spec §12.5.2) is the built-in's declared `requires`,
obligated at each call (proved, E501, or E532 and checked at run time), and
the check compares it in 64 bits before anything is narrowed.  Running out
of memory below that bound stays the `heap_exhausted` trap.

The instrument is a matrix over every built-in that takes a size, count,
length, index or bound (enumerated from the registry by signature, so a new
one reddens `test_every_int_parameter_has_a_role`), crossed with the
magnitudes around 2^31, 2^32 and 2^63, against an oracle written here from
the definitions, never from the translation:

- literal arguments: `vera verify` proves the call exactly where the domain
  holds and refuses it (E501) exactly where it does not, and the run agrees;
- arguments the verifier cannot see (a function's parameters), natively and
  in the browser runtime, under ordinary and under eager collection: the
  exact value where the domain holds (operands whose true result is small),
  the contract violation where it does not, and `heap_exhausted` only for a
  result the domain admits and the heap cannot hold.

No cell allocates more than a few bytes: every true result is tiny or past
2^31 bytes, which `$alloc` refuses before it grows memory.
"""

from __future__ import annotations

import functools
import json
import os
import subprocess
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import harness_command, needs_node as _needs_node
from vera.builtin_domains import clause_calls
from vera.builtins import BUILTINS, Prelude
from vera.types import PrimitiveType

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/builtin_domains.py",
    "vera/wasm/calls.py",
    "vera/wasm/calls_strings.py",
    "vera/wasm/calls_arrays.py",
])


#: A `$alloc` request of this many bytes or more is one no heap holds.
LIMIT = 2 ** 31
INT_MAX = 2 ** 63 - 1

#: The magnitudes the brief names: either side of 2^31 and 2^32, a value
#: that wraps to 2^31 + 1, one that wraps to 2, and the largest `Int`.
MAGNITUDES: tuple[int, ...] = (
    2 ** 31 - 1, 2 ** 31, 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 1,
    2 ** 32 + 2 ** 31 + 1, 2 ** 33 + 2, INT_MAX)


def _pre(name: str) -> str:
    """The built-in's declared clause, as its record writes it."""
    domain = BUILTINS[name].domain
    assert domain is not None, name
    return domain.requires


REPEAT_PRE = _pre("string_repeat")
PAD_PRE = _pre("string_pad_start")
RANGE_PRE = _pre("array_range")
CHAR_PRE = _pre("string_char_code")
SLICE_PRE = _pre("string_slice")


def _never_decided(name: str) -> bool:
    """Whether *name*'s clause calls a function the library declares in
    Vera, which the verifier reads through its contract: a literal call is
    then a runtime check (`E532`), never a proof or a refutation."""
    return any(isinstance(BUILTINS[c].lowering, Prelude)
               for c in clause_calls(name) if c in BUILTINS)


# ---------------------------------------------------------------------------
# Which built-ins take a size: every `Int` or `Nat` parameter, by role
# ---------------------------------------------------------------------------

#: Every built-in with an `Int` or `Nat` parameter, and what each such
#: parameter is.  The matrix covers the roles that size something: a
#: count, a length, an index or a bound.  The others are values the
#: translation computes with in 64 bits or hands the host whole.
ROLES: dict[str, tuple[str, ...]] = {
    "array_range": ("bound", "bound"),
    "array_slice": ("index", "index"),
    "string_slice": ("index", "index"),
    "string_char_code": ("index",),
    # A position the library function compares with the text's length in
    # 64 bits; it reads a byte only at a position inside the text (#509).
    "string_is_char_boundary": ("position",),
    "string_repeat": ("count",),
    "string_pad_start": ("length",),
    "string_pad_end": ("length",),
    "json_array_get": ("index",),
    # A code point, stored as one byte: not a size.  Its domain, a code
    # below 128, is #509's.
    "string_from_char_code": ("code",),
    # A heading level compared with the tree's, as an i64 natively and a
    # Number in the browser: never narrowed to 32 bits.
    "md_has_heading": ("value",),
    # The host reads the places as a whole integer (a Python int, a BigInt).
    "decimal_round": ("value",),
    "decimal_from_int": ("value",),
    "int_to_string": ("value",),
    "nat_to_string": ("value",),
    "abs": ("value",),
    "min": ("value", "value"),
    "max": ("value", "value"),
    "pow": ("value",),
    "sign": ("value",),
    "clamp": ("value", "value", "value"),
    "int_to_float": ("value",),
    "nat_to_int": ("value",),
    "int_to_nat": ("value",),
    "int_to_byte": ("value",),
    # The maths library's own functions (#1731): each `Int` is an exponent,
    # a word of a double, a quadrant, or a position in an array of words
    # the library sized itself, none a size a program hands it.
    "vera_float64_from_bits": ("library",),
    "vera_from_words": ("library", "library"),
    "vera_k_sin": ("library",),
    "vera_k_tan": ("library",),
    "vera_krp": ("library",),
    "vera_krp_chop_zero": ("library", "library", "library", "library"),
    "vera_krp_complement": ("library", "library", "library"),
    "vera_krp_convert": ("library", "library", "library", "library"),
    "vera_krp_distill": ("library", "library"),
    "vera_krp_fq": ("library",),
    "vera_krp_fq_sum": ("library", "library", "library"),
    "vera_krp_get": ("library",),
    "vera_krp_iget": ("library",),
    "vera_krp_needed": ("library", "library"),
    "vera_krp_q": ("library",),
    "vera_krp_qs": ("library",),
    "vera_krp_round": ("library", "library", "library", "library"),
    "vera_krp_set_last": ("library",),
    "vera_krp_sum_down": ("library",),
    "vera_krp_sum_up": ("library", "library"),
    "vera_krp_zero_above": ("library",),
    "vera_rem_pio2": ("library",),
    "vera_scalbn": ("library",),
    "vera_trig_finish": ("library", "library"),
}
SIZING = frozenset({"count", "length", "index", "bound"})


def _int_params(name: str) -> int:
    return sum(
        1 for t in BUILTINS[name].signature.params
        if isinstance(t, PrimitiveType) and t.name in ("Int", "Nat"))


def test_every_int_parameter_has_a_role() -> None:
    """The role table is the registry's set of built-ins with an `Int` or
    `Nat` parameter, one role per such parameter, both ways."""
    registry = {name for name in BUILTINS if _int_params(name)}
    assert set(ROLES) == registry, (
        f"unclassified: {sorted(registry - set(ROLES))}; "
        f"stale: {sorted(set(ROLES) - registry)}")
    for name, roles in ROLES.items():
        assert len(roles) == _int_params(name), name


# ---------------------------------------------------------------------------
# The shapes, and the oracle
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Outcome:
    """What a call must do: ``value`` returns *n*; ``refused`` stops at the
    built-in's domain check; ``heap`` is a result the domain admits and no
    heap holds (`heap_exhausted`)."""

    kind: str
    n: int = 0


def _sized(size: int, small: int) -> Outcome:
    """A call whose result is *size* bytes, and returns *small* when it
    fits: refused at 2^31 bytes or more, and otherwise more than any cell
    may allocate, which only the largest in-domain magnitude reaches."""
    if size >= LIMIT:
        return Outcome("refused")
    if size > 64:
        return Outcome("heap")
    return Outcome("value", small)


@dataclass(frozen=True)
class Shape:
    """One call over a magnitude ``m``."""

    name: str
    builtin: str
    #: The domain's `requires`, or None for a built-in with no domain.
    pre: str | None
    #: The literal call's value expression over ``{m}`` (and ``{m3}``,
    #: ``m - 3``, and ``{neg}``, ``0 - m``), and its type.
    literal: str
    ret: str
    #: The parameter function this shape's run route calls, and its
    #: arguments for ``m``.
    fn: str
    args: Callable[[int], list[int]]
    oracle: Callable[[int], Outcome]
    #: The trap kind of a refused call.
    refused_kind: str = "contract_violation"


#: The parameter functions: each the shape's call over its parameters, so
#: the verifier sees nothing of the value.
_PARAM_SRC = """\
public fn rep_empty(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_repeat("", @Nat.0))
}

public fn rep_a(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_repeat("a", @Nat.0))
}

public fn rep_ab(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_repeat("ab", @Nat.0))
}

public fn pad_start_empty(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_pad_start("abc", @Nat.0, ""))
}

public fn pad_start_x(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_pad_start("abc", @Nat.0, "x"))
}

public fn pad_end_empty(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_pad_end("abc", @Nat.0, ""))
}

public fn pad_end_x(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_pad_end("abc", @Nat.0, "x"))
}

public fn range(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  array_length(array_range(@Int.1, @Int.0))
}

public fn str_slice(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_length(string_slice("abc", @Nat.1, @Nat.0))
}

public fn arr_slice(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  array_length(array_slice([1, 2, 3], @Int.1, @Int.0))
}

public fn char_code(@Int -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  string_char_code("abc", @Int.0)
}

public fn json_at(@Int -> @Nat)
  requires(true) ensures(true) effects(pure)
{
  match json_array_get(JArray([JNumber(1.0), JNumber(2.0)]), @Int.0) {
    Some(@Json) -> 1,
    None -> 0
  }
}
"""

SHAPES: tuple[Shape, ...] = (
    Shape("repeat_empty", "string_repeat", REPEAT_PRE,
          'string_length(string_repeat("", {m}))', "Nat",
          "rep_empty", lambda m: [m], lambda m: _sized(0 * m, 0)),
    Shape("repeat_a", "string_repeat", REPEAT_PRE,
          'string_length(string_repeat("a", {m}))', "Nat",
          "rep_a", lambda m: [m], lambda m: _sized(1 * m, m)),
    Shape("repeat_ab", "string_repeat", REPEAT_PRE,
          'string_length(string_repeat("ab", {m}))', "Nat",
          "rep_ab", lambda m: [m], lambda m: _sized(2 * m, 2 * m)),
    # An empty fill is refused, whatever the target: the fill is one ASCII
    # character (#509).  At 0282b860 a pad of an empty fill was the text.
    Shape("pad_start_empty", "string_pad_start", PAD_PRE,
          'string_length(string_pad_start("abc", {m}, ""))', "Nat",
          "pad_start_empty", lambda m: [m], lambda m: Outcome("refused")),
    Shape("pad_start_x", "string_pad_start", PAD_PRE,
          'string_length(string_pad_start("abc", {m}, "x"))', "Nat",
          "pad_start_x", lambda m: [m],
          lambda m: _sized(max(m, 3), max(m, 3))),
    Shape("pad_end_empty", "string_pad_end", PAD_PRE,
          'string_length(string_pad_end("abc", {m}, ""))', "Nat",
          "pad_end_empty", lambda m: [m], lambda m: Outcome("refused")),
    Shape("pad_end_x", "string_pad_end", PAD_PRE,
          'string_length(string_pad_end("abc", {m}, "x"))', "Nat",
          "pad_end_x", lambda m: [m],
          lambda m: _sized(max(m, 3), max(m, 3))),
    # Eight bytes an element; an empty range, and one of three elements
    # ending at the magnitude.
    Shape("range_to", "array_range", RANGE_PRE,
          "array_length(array_range(0, {m}))", "Int",
          "range", lambda m: [0, m], lambda m: _sized(8 * m, m)),
    Shape("range_three", "array_range", RANGE_PRE,
          "array_length(array_range({m3}, {m}))", "Int",
          "range", lambda m: [m - 3, m], lambda m: _sized(8 * 3, 3)),
    Shape("range_empty", "array_range", RANGE_PRE,
          "array_length(array_range({m}, 0))", "Int",
          "range", lambda m: [m, 0], lambda m: Outcome("value", 0)),
    Shape("range_across", "array_range", RANGE_PRE,
          "array_length(array_range({neg}, {m}))", "Int",
          "range", lambda m: [-m, m], lambda m: _sized(8 * 2 * m, 2 * m)),
    # Clamped to the text or the array, and the exact slice.  A string's
    # positions must fall on a character boundary (#509), a clause the
    # verifier leaves to the run (`E532`); every one here does.
    Shape("str_slice", "string_slice", SLICE_PRE,
          'string_length(string_slice("abc", 1, {m}))', "Nat",
          "str_slice", lambda m: [1, m], lambda m: Outcome("value", 2)),
    Shape("str_slice_past", "string_slice", SLICE_PRE,
          'string_length(string_slice("abc", {m}, {m}))', "Nat",
          "str_slice", lambda m: [m, m], lambda m: Outcome("value", 0)),
    Shape("arr_slice", "array_slice", None,
          "array_length(array_slice([1, 2, 3], 1, {m}))", "Int",
          "arr_slice", lambda m: [1, m], lambda m: Outcome("value", 2)),
    Shape("arr_slice_past", "array_slice", None,
          "array_length(array_slice([1, 2, 3], {m}, {m}))", "Int",
          "arr_slice", lambda m: [m, m], lambda m: Outcome("value", 0)),
    Shape("char_code", "string_char_code", CHAR_PRE,
          'string_char_code("abc", {m})', "Nat",
          "char_code", lambda m: [m], lambda m: Outcome("refused"),
          refused_kind="string_index_out_of_bounds"),
    Shape("json_get", "json_array_get", None,
          "match json_array_get(JArray([JNumber(1.0), JNumber(2.0)]), {m}) "
          "{{ Some(@Json) -> 1, None -> 0 }}", "Nat",
          "json_at", lambda m: [m], lambda m: Outcome("value", 0)),
)

CELLS: list[tuple[Shape, int]] = [(s, m) for s in SHAPES for m in MAGNITUDES]
_IDS = [f"{s.name}-{m}" for s, m in CELLS]


def test_the_shapes_cover_every_sizing_builtin() -> None:
    """Every built-in with a sizing parameter has a shape."""
    sizing = {n for n, roles in ROLES.items() if set(roles) & SIZING}
    assert {s.builtin for s in SHAPES} == sizing


class TestTheOracle:
    """The oracle states the definition, checked without the compiler."""

    def test_the_reported_values(self) -> None:
        # The table the issue reports, each refused rather than reduced.
        by = {s.name: s for s in SHAPES}
        assert by["repeat_a"].oracle(2 ** 32 + 1) == Outcome("refused")
        assert by["repeat_a"].oracle(2 ** 32) == Outcome("refused")
        assert by["repeat_ab"].oracle(2 ** 31 + 1) == Outcome("refused")
        assert by["repeat_ab"].oracle(3000000000) == Outcome("refused")
        assert by["pad_start_x"].oracle(2 ** 32 + 2) == Outcome("refused")
        assert by["range_to"].oracle(2 ** 32 + 1) == Outcome("refused")

    def test_what_stays_fine(self) -> None:
        by = {s.name: s for s in SHAPES}
        for m in MAGNITUDES:
            assert by["repeat_empty"].oracle(m) == Outcome("value", 0)
            assert by["pad_start_empty"].oracle(m) == Outcome("refused")
            assert by["range_three"].oracle(m) == Outcome("value", 3)
        assert by["repeat_a"].oracle(2 ** 31 - 1) == Outcome("heap")
        assert by["range_to"].oracle(2 ** 28 - 1) == Outcome("heap")
        assert by["range_to"].oracle(2 ** 28) == Outcome("refused")
        assert by["range_to"].oracle(5) == Outcome("value", 5)


# ---------------------------------------------------------------------------
# Literal arguments: verified, then run (the differential)
# ---------------------------------------------------------------------------


def _literal(shape: Shape, m: int) -> str:
    return shape.literal.format(m=m, m3=m - 3, neg=f"(0 - {m})")


def _literal_program(shape: Shape) -> str:
    return "\n".join(
        f"public fn c{i}(@Unit -> @{shape.ret})\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        f"  {_literal(shape, m)}\n"
        "}\n"
        for i, m in enumerate(MAGNITUDES))


@functools.cache
def _literal_route(name: str) -> tuple[dict[str, list[str]], list[str], pipeline.Compiled]:
    """The `call_pre` records of each function, every error code, and the
    module, for one shape's literal calls."""
    shape = next(s for s in SHAPES if s.name == name)
    src = _literal_program(shape)
    verified = pipeline.verify(src, file=f"size_{name}.vera")
    statuses: dict[str, list[str]] = {}
    for o in verified.obligations:
        if o.kind == "call_pre":
            statuses.setdefault(o.fn_name, []).append(
                f"{o.expr_text}|{o.status}/{o.error_code}" if o.error_code
                else f"{o.expr_text}|{o.status}")
    codes = [d.error_code for d in verified.diagnostics
             if d.severity == "error"]
    compiled = pipeline.compile(src, file=f"size_{name}.vera")
    assert compiled.ok, compiled.diagnostics
    return statuses, codes, compiled


def _assert_outcome(shape: Shape, want: Outcome, value: object,
                    kind: str | None, message: str) -> None:
    if want.kind == "value":
        assert kind is None, (kind, message)
        assert value == want.n, value
    elif want.kind == "refused":
        assert kind == shape.refused_kind, (kind, value, message)
        if shape.refused_kind == "contract_violation":
            assert (f"Precondition violation in built-in {shape.builtin}("
                    in message), message
            assert f"requires({shape.pre}) failed" in message, message
    else:
        assert kind == "heap_exhausted", (kind, value, message)


@pytest.mark.parametrize(("shape", "m"), CELLS, ids=_IDS)
def test_a_literal_call_is_decided_and_runs_as_decided(shape: Shape, m: int) -> None:
    statuses, codes, compiled = _literal_route(shape.name)
    fn = f"c{MAGNITUDES.index(m)}"
    want = shape.oracle(m)
    records = statuses.get(fn, [])
    if shape.pre is None:
        assert records == [], records
        assert "E501" not in codes
    else:
        verdict = ("tier3/E532" if _never_decided(shape.builtin)
                   else "violated/E501" if want.kind == "refused"
                   else "verified")
        assert records == [f"{shape.pre}|{verdict}"], (m, records)
    ran = pipeline.run(compiled, fn)
    _assert_outcome(shape, want, ran.value if ran.trap is None else None,
                    ran.trap.kind if ran.trap is not None else None,
                    str(ran.trap))


# ---------------------------------------------------------------------------
# Arguments the verifier cannot see: run natively and in the browser,
# under ordinary and eager collection
# ---------------------------------------------------------------------------


@contextmanager
def _eager(on: bool) -> Iterator[None]:
    """`VERA_EAGER_GC=1`, which `$alloc` reads as it is emitted: every
    allocation collects first."""
    saved = os.environ.get("VERA_EAGER_GC")
    if on:
        os.environ["VERA_EAGER_GC"] = "1"
    else:
        os.environ.pop("VERA_EAGER_GC", None)
    try:
        yield
    finally:
        if saved is None:
            os.environ.pop("VERA_EAGER_GC", None)
        else:
            os.environ["VERA_EAGER_GC"] = saved


@functools.cache
def _param_module(eager: bool) -> pipeline.Compiled:
    with _eager(eager):
        compiled = pipeline.compile(_PARAM_SRC, file="size_param.vera")
    assert compiled.ok, compiled.diagnostics
    collects = "call $gc_collect" in compiled.wat.split("(func $alloc_with", 1)[1][:600]
    assert collects == eager
    return compiled


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize(("shape", "m"), CELLS, ids=_IDS)
def test_a_parameter_call_natively(shape: Shape, m: int, eager: bool) -> None:
    ran = pipeline.run(_param_module(eager), shape.fn, shape.args(m))
    _assert_outcome(shape, shape.oracle(m), ran.value if ran.trap is None else None,
                    ran.trap.kind if ran.trap is not None else None,
                    str(ran.trap))



@functools.cache
def _param_wasm(eager: bool, tmp: Path) -> Path:
    wasm = tmp / f"size_param_{'eager' if eager else 'ordinary'}.wasm"
    wasm.write_bytes(_param_module(eager).wasm_bytes)
    return wasm


@_needs_node
@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize(("shape", "m"), CELLS, ids=_IDS)
def test_a_parameter_call_in_the_browser(
        shape: Shape, m: int, eager: bool,
        tmp_path_factory: pytest.TempPathFactory) -> None:
    wasm = _param_wasm(eager, tmp_path_factory.getbasetemp())
    proc = subprocess.run(
        harness_command(wasm, "--fn", shape.fn, "--", *(str(a) for a in shape.args(m))),
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    value = out.get("value")
    _assert_outcome(shape, shape.oracle(m),
                    int(value) if value is not None else None,
                    out.get("trapKind"), str(out.get("error")))


# ---------------------------------------------------------------------------
# The reported instances, unparametrised: each red before the fix
# ---------------------------------------------------------------------------


def _one(call: str, ret: str = "Nat") -> tuple[list[str], pipeline.Ran]:
    src = (f"public fn c(@Unit -> @{ret})\n"
           "  requires(true)\n  ensures(true)\n  effects(pure)\n"
           f"{{\n  {call}\n}}\n")
    verified = pipeline.verify(src, file="size_repro.vera")
    codes = [d.error_code for d in verified.diagnostics if d.severity == "error"]
    return codes, pipeline.run(src, "c", file="size_repro.vera")


@pytest.mark.parametrize(("call", "ret"), [
    ('string_length(string_repeat("a", 4294967297))', "Nat"),
    ('string_length(string_repeat("a", 4294967296))', "Nat"),
    ('string_length(string_repeat("ab", 2147483649))', "Nat"),
    ('string_length(string_repeat("ab", 3000000000))', "Nat"),
    ('string_length(string_pad_start("a", 4294967298, "x"))', "Nat"),
    ('string_length(string_pad_end("a", 4294967298, "x"))', "Nat"),
    ("array_length(array_range(0, 4294967297))", "Int"),
])
def test_repro_the_reported_calls_are_refused(call: str, ret: str) -> None:
    """Each verified clean and ran to a wrong length (1, 0, 2, 1705032704,
    2, 2, 1): now `vera verify` refuses it, and the run stops at the
    built-in's precondition instead of returning a value."""
    codes, ran = _one(call, ret)
    assert codes == ["E501"], codes
    assert ran.trap is not None, ran.value
    assert ran.trap.kind == "contract_violation", ran.trap.kind
    assert "Precondition violation in built-in" in str(ran.trap)


def test_repro_a_count_past_2_to_the_32_is_refused_at_run_time() -> None:
    """The same calls over parameters: a count of 2^32 + 1 is refused in
    64 bits, not reduced to 1."""
    module = _param_module(False)
    for fn in ("rep_a", "pad_start_x", "pad_end_x"):
        ran = pipeline.run(module, fn, [2 ** 32 + 1])
        assert ran.trap is not None, (fn, ran.value)
        assert ran.trap.kind == "contract_violation", (fn, ran.trap.kind)
    ran = pipeline.run(module, "range", [0, 2 ** 32 + 1])
    assert ran.trap is not None and ran.trap.kind == "contract_violation", ran


def test_repro_a_range_across_the_int_range_is_refused() -> None:
    """`end - start` overflows i64 for `array_range(INT_MIN, INT_MAX)`:
    the difference wrapped to -1, an empty array.  It is 2^64 - 1
    elements, and is refused."""
    ran = pipeline.run(_param_module(False), "range", [-(2 ** 63), INT_MAX])
    assert ran.trap is not None, ran.value
    assert ran.trap.kind == "contract_violation", ran.trap.kind


def test_repro_a_reversed_range_whose_difference_overflows_is_empty() -> None:
    """`array_range(1, INT_MIN)` is empty: `INT_MIN - 1` wrapped to
    `INT_MAX`, read as a count."""
    ran = pipeline.run(_param_module(False), "range", [1, -(2 ** 63)])
    assert ran.trap is None, ran.trap
    assert ran.value == 0


def test_repro_an_empty_string_repeated_any_number_of_times_is_empty() -> None:
    """`string_repeat("", n)` is `""` for every `n`: in the domain, proved
    for a literal, and run to the empty string past 2^63 / 2."""
    codes, ran = _one(f'string_length(string_repeat("", {INT_MAX}))')
    assert codes == []
    assert ran.trap is None and ran.value == 0


def test_repro_509_a_pad_with_an_empty_fill_is_refused() -> None:
    """The fill is one ASCII character (#509): an empty fill, which at
    0282b860 returned the text whatever the target, is refused at verify
    and stops the run, at a width the size bound admits."""
    src = ("public fn c(@Unit -> @Nat)\n  requires(true)\n  ensures(true)\n"
           '  effects(pure)\n{\n  string_length(string_pad_end("abc", 5, ""))\n}\n')
    verified = pipeline.verify(src, file="size_repro.vera")
    # Decided before the run: an admitted empty fill would never end its fill.
    assert [d.error_code for d in verified.diagnostics
            if d.severity == "error"] == ["E501"]
    ran = pipeline.run(src, "c", file="size_repro.vera")
    assert ran.trap is not None and ran.trap.kind == "contract_violation"


def test_repro_a_padded_rendering_is_proved() -> None:
    """A rendered number padded to a literal width is decided, though the
    verifier cannot state the text: the domain does not name it."""
    src = ("public fn c(@Int -> @Nat)\n"
           "  requires(true)\n  ensures(true)\n  effects(pure)\n"
           '{\n  string_length(string_pad_start(int_to_string(@Int.0), 2, "0"))\n}\n')
    verified = pipeline.verify(src, file="size_pad_render.vera")
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "call_pre"] == [("verified", "")]


def test_repro_a_caller_bound_discharges_the_range() -> None:
    """A parameter count is refused until the caller states its bound."""
    def statuses(requires: str) -> list[str]:
        src = ("public fn c(@Nat -> @Int)\n"
               f"  requires({requires})\n  ensures(true)\n  effects(pure)\n"
               "{\n  array_length(array_range(0, nat_to_int(@Nat.0)))\n}\n")
        verified = pipeline.verify(src, file="size_bound.vera")
        return [o.error_code for o in verified.obligations
                if o.kind == "call_pre"]
    assert statuses("true") == ["E501"]
    assert statuses("@Nat.0 < 268435456") == [""]
