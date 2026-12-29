"""#1502: a built-in's domain is written once, and every reader agrees.

A built-in that declares a domain (`Domain.requires` in `vera/builtins.py`)
is read by two consumers: the verifier, which obligates the clause at each
call over the call's arguments (proved, E501, or E532 and checked at run
time), and code generation, which compiles the same clause at the call
over the same values, by the path a user function's `requires` takes
(`_lower_domain_call`), and emits it even where it is proved.  No
translation of a built-in compares its arguments with a bound of its own.

The instrument is a differential over EVERY built-in with a domain
(enumerated from the registry, so a new one reddens
`test_every_domain_has_a_shape`): argument tuples on both sides of the
clause, drawn from the clause's own structure (the parameters it reads, and
the magnitudes either side of every constant it writes), crossed with

- the route: literal arguments the verifier decides, and parameters it
  cannot see;
- the runtime: native (wasmtime) and the browser (Node).

In every cell three readers agree: the verifier's verdict (proved or E501
for literals, E532 for parameters), the run-time outcome (the clause's own
trap, or no trap), and an oracle that evaluates the declared clause in
Python integers and floats, independent of both.  The value an admitted
`clamp` or `float_clamp` call returns is the oracle's of
`test_builtin_preconditions_1978.py`, the one statement of those two
definitions in the suite, compared bit for bit, so a zero of the wrong sign
is a different value; the browser route reads the sign inside the program.

A tuple the clause admits whose result needs more than a few bytes and less
than the heap ceiling is verified but not run: running it would allocate up
to 2 GiB on the test machine.  Every other admitted tuple's result is tiny,
or so near 2^31 bytes that `$alloc` refuses it as `heap_exhausted`.

The unparametrised repros (`test_repro_*`) are red where a translation keeps
a hand-written bound: a domain constant compared outside the compiled
clause, an argument evaluated twice, a record whose clause the run time does
not follow.
"""

from __future__ import annotations

import dataclasses
import json
import math
import re
import subprocess
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from itertools import product
from pathlib import Path

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import harness_command, needs_node
from tests.test_builtin_preconditions_1978 import (
    _float_lit,
    _int_lit,
    _same,
    clamp_oracle,
    float_clamp_oracle,
)
from vera import builtin_domains
from vera.builtins import BUILTINS, Domain, Prelude
from vera.types import PrimitiveType, Type

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/builtin_domains.py",
    "vera/heap_layout.py",
    "vera/wasm/calls.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/calls_containers.py",
    "vera/wasm/calls_math.py",
    "vera/wasm/calls_strings.py",
])

INT_MIN = -(2 ** 63)
INT_MAX = 2 ** 63 - 1
F_MAX = 1.7976931348623157e308
MIN_SUB = 5e-324

#: An admitted result of this many bytes or fewer runs to its value.
SMALL = 64
#: An admitted result within this many bytes of 2^31 runs out of heap.
NEAR = 2 ** 20
HEAP_CEILING = 2 ** 31

DOMAIN_NAMES: tuple[str, ...] = tuple(sorted(
    name for name, spec in BUILTINS.items() if spec.domain is not None))


def _clause(name: str) -> Domain:
    domain = BUILTINS[name].domain
    assert domain is not None, name
    return domain


# ---------------------------------------------------------------------------
# The oracle: the declared clause, read in Python integers and floats
# ---------------------------------------------------------------------------

_SLOT = re.compile(r"@(\w+)\.(\d+)")
_CONSTANT = re.compile(r"(?<![\w.@])(\d+)(?![\w.])")


def _type_name(t: Type) -> str:
    assert isinstance(t, PrimitiveType), t
    return t.name


def _param_types(name: str) -> tuple[str, ...]:
    return tuple(_type_name(t) for t in BUILTINS[name].signature.params)


def _slot_position(types: tuple[str, ...], type_name: str, index: int) -> int:
    """The parameter `@T.n` names: the n-th most recent of type T."""
    positions = [i for i, t in enumerate(types) if t == type_name]
    return positions[len(positions) - 1 - index]


def char_boundary_oracle(s: str, i: int) -> bool:
    """Spec §9.6.13's character boundary, read from Python's own UTF-8
    encoder: an offset outside the string's bytes (none before the first,
    the length or past it), or one whose byte is not a continuation byte
    (`10xxxxxx`), which begins a character."""
    data = s.encode("utf-8")
    return i <= 0 or i >= len(data) or data[i] & 0xC0 != 0x80


def _read(name: str) -> tuple[Callable[[tuple[object, ...]], bool], set[int]]:
    """The clause as a Python predicate over the argument tuple, and the
    positions of the parameters it reads.

    The clause's operators are Python's under a renaming (`&&`, `||`, `!`),
    and its functions are their definitions: `string_length` is the UTF-8
    byte length, `float_is_nan` and `float_is_infinite` are `math`'s.  The
    arithmetic is Python's unbounded integers, the verifier's reading."""
    types = _param_types(name)
    used: set[int] = set()

    def slot(m: re.Match[str]) -> str:
        position = _slot_position(types, m.group(1), int(m.group(2)))
        used.add(position)
        return f"a[{position}]"

    text = _SLOT.sub(slot, _clause(name).requires)
    text = text.replace("&&", " and ").replace("||", " or ")
    text = re.sub(r"!(?!=)", " not ", text)
    code = compile(text.strip(), f"<domain of {name}>", "eval")
    env = {
        "string_is_char_boundary": char_boundary_oracle,
        "string_length": lambda s: len(s.encode("utf-8")),
        "float_is_nan": math.isnan,
        "float_is_infinite": math.isinf,
    }

    def holds(a: tuple[object, ...]) -> bool:
        # The clause text is the registry's own, never input.
        return bool(eval(code, {**env, "a": a}))

    return holds, used


def _constants(name: str) -> list[int]:
    """The integer constants the clause writes, bar 0 and 1."""
    return sorted({int(c) for c in _CONSTANT.findall(_clause(name).requires)}
                  - {0, 1})


# ---------------------------------------------------------------------------
# The argument tuples, from the clause's structure
# ---------------------------------------------------------------------------

#: The floats a clause that reads a float is given: NaN, both infinities,
#: both zeros, and either side of them; a clause that classifies a float
#: (`float_is_nan`, `float_is_infinite`) also gets the finite extremes.
_FLOATS: tuple[float, ...] = (
    math.nan, math.inf, -math.inf, -1.0, -0.0, 0.0, 1.0)
_EXTREMES: tuple[float, ...] = (F_MAX, -F_MAX, MIN_SUB)
_STRINGS: tuple[str, ...] = ("", "a", "ab", "abc", "é")


def _ints(name: str, nat: bool) -> list[int]:
    """Either side of zero and of every constant the clause writes (and of
    its half, where the clause multiplies: a two-byte string's product),
    the negation of each where the type has one, a value past 2^32 (which a
    narrowing to 32 bits reduces), and the edges of the type."""
    base = {-1, 0, 1, 2, 3, 2 ** 32 + 1, INT_MAX, INT_MIN}
    for c in _constants(name):
        base |= {c - 2, c - 1, c, c + 1}
        if "*" in _clause(name).requires:
            base |= {c // 2 - 1, c // 2, c // 2 + 1}
        if not nat:
            base |= {-c, 1 - c}
    return sorted(n for n in base if (0 if nat else INT_MIN) <= n <= INT_MAX)


#: The strings a clause that reads a string's length is given: empty, one,
#: two and three bytes, and one character of two bytes.
_READ_STRINGS: tuple[str, ...] = ("", "a", "ab", "abc", "\u00e9")


def _values(name: str, position: int, used: set[int]) -> list[object]:
    t = _param_types(name)[position]
    if position not in used:
        # A parameter the clause does not read: two values, to show the
        # verdict does not depend on it.
        return {"Int": [5, INT_MIN], "Nat": [5, INT_MAX],
                "Float64": [0.5, -1.0], "String": ["abc", ""]}[t]
    if t == "Float64":
        classifies = "float_is_" in _clause(name).requires
        return [*_FLOATS, *(_EXTREMES if classifies else ())]
    if t == "String":
        return list(_READ_STRINGS)
    return list(_ints(name, nat=(t == "Nat")))


def _thin(name: str, used: set[int],
          cells: list[tuple[object, ...]]) -> list[tuple[object, ...]]:
    """Keep a product of two integers the clause reads to the pairs at a
    boundary: their difference within two of zero or of a constant, either
    at an edge of the type, or both small."""
    ints_at = [i for i, t in enumerate(_param_types(name))
               if t in ("Int", "Nat") and i in used]
    if len(ints_at) < 2:
        return cells
    marks = set(_constants(name)) | {0}

    def near(n: int) -> bool:
        return any(abs(n - m) <= 2 for m in marks)

    kept = []
    for cell in cells:
        first, second = cell[ints_at[0]], cell[ints_at[1]]
        assert isinstance(first, int) and isinstance(second, int)
        if (near(second - first) or {first, second} & {INT_MIN, INT_MAX}
                or (abs(first) <= 3 and abs(second) <= 3)):
            kept.append(cell)
    return kept


@kept
def tuples(name: str) -> list[tuple[object, ...]]:
    _holds, used = _read(name)
    types = _param_types(name)
    axes = [_values(name, i, used) for i in range(len(types))]
    return _thin(name, used, list(product(*axes)))


# ---------------------------------------------------------------------------
# The call, the result, and what an admitted tuple returns
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Shape:
    """How a call of the built-in is observed: the scalar its result is
    read as, the bytes the result allocates, and the value it returns
    (None where only the absence of a trap is compared)."""

    wrap: str
    ret: str
    size: Callable[[tuple[object, ...]], int]
    value: Callable[[tuple[object, ...]], object | None]


def _u8(s: object) -> int:
    assert isinstance(s, str)
    return len(s.encode("utf-8"))


#: What `float_clamp`'s result is observed as: the result, but a zero as
#: this marker with the zero's sign, read inside the program from the sign
#: of `1.0 / r`.  The browser harness reports a JSON number, which writes
#: `-0.0` as `0`, so the sign has to be read before the result leaves the
#: module.  No `float_clamp` cell returns a value of this magnitude.
ZERO_MARK = 2.0
_FLOAT_CLAMP_WRAP = (
    "let @Float64 = {call};\n"
    "  if @Float64.0 == 0.0 then {{\n"
    "    if 1.0 / @Float64.0 < 0.0 then {{ 0.0 - 2.0 }} else {{ 2.0 }}\n"
    "  }} else {{\n    @Float64.0\n  }}")


def _zero_marked(x: float | None) -> float | None:
    """The value `_FLOAT_CLAMP_WRAP` returns for a result *x*."""
    if x is not None and x == 0.0:
        return math.copysign(ZERO_MARK, x)
    return x


def _float_clamp(a: tuple[object, ...]) -> float | None:
    v, lo, hi = a
    assert isinstance(v, float) and isinstance(lo, float) and isinstance(hi, float)
    return _zero_marked(float_clamp_oracle(v, lo, hi))


def _slice_length(a: tuple[object, ...]) -> int:
    s, start, end = a
    assert isinstance(s, str) and isinstance(start, int) and isinstance(end, int)
    n = _u8(s)
    lo = min(max(start, 0), n)
    return max(lo, min(max(end, 0), n)) - lo


def _clamp(a: tuple[object, ...]) -> int | None:
    v, lo, hi = a
    assert isinstance(v, int) and isinstance(lo, int) and isinstance(hi, int)
    return clamp_oracle(v, lo, hi)


SHAPES: dict[str, Shape] = {
    "string_char_code": Shape(
        "{call}", "Nat", lambda a: 0,
        lambda a: str(a[0]).encode("utf-8")[int(a[1])]),  # type: ignore[call-overload]
    "clamp": Shape("{call}", "Int", lambda a: 0, _clamp),
    "float_clamp": Shape(_FLOAT_CLAMP_WRAP, "Float64", lambda a: 0, _float_clamp),
    "string_repeat": Shape(
        "string_length({call})", "Nat",
        lambda a: _u8(a[0]) * int(a[1]),  # type: ignore[call-overload]
        lambda a: _u8(a[0]) * int(a[1])),  # type: ignore[call-overload]
    **{
        # An admitted fill is one byte (#509), so a pad is the target's
        # length or the text's, whichever is longer.
        f"string_pad_{side}": Shape(
            "string_length({call})", "Nat",
            lambda a: max(int(a[1]), _u8(a[0])),  # type: ignore[call-overload]
            lambda a: max(int(a[1]), _u8(a[0])))  # type: ignore[call-overload]
        for side in ("start", "end")
    },
    # The slice's length: both positions clamped to the string, the end
    # to no less than the start (#475).
    "string_slice": Shape(
        "string_length({call})", "Nat", lambda a: 0, _slice_length),
    "string_from_char_code": Shape(
        "string_char_code({call}, 0)", "Nat", lambda a: 0, lambda a: a[0]),
    "array_range": Shape(
        "array_length({call})", "Int",
        lambda a: 8 * max(0, int(a[1]) - int(a[0])),  # type: ignore[call-overload]
        lambda a: max(0, int(a[1]) - int(a[0]))),  # type: ignore[call-overload]
}


def test_every_domain_has_a_shape() -> None:
    assert set(SHAPES) == set(DOMAIN_NAMES)


@dataclass(frozen=True)
class Want:
    """``refused`` stops at the clause; ``value`` returns (``n`` when
    compared); ``heap`` is admitted and no heap holds it; ``large`` is
    admitted and is verified but not run."""

    kind: str
    n: object | None = None


def oracle(name: str, a: tuple[object, ...]) -> Want:
    holds, _used = _read(name)
    if not holds(a):
        return Want("refused")
    shape = SHAPES[name]
    size = shape.size(a)
    if size <= SMALL:
        return Want("value", shape.value(a))
    if size >= HEAP_CEILING - NEAR:
        return Want("heap")
    return Want("large")


class TestTheOracle:
    """The oracle reads the clause, checked without the compiler."""

    def test_every_domain_has_cells_on_both_sides(self) -> None:
        for name in DOMAIN_NAMES:
            kinds = {oracle(name, a).kind for a in tuples(name)}
            assert "refused" in kinds and "value" in kinds, (name, kinds)

    def test_the_clause_is_read_as_declared(self) -> None:
        assert oracle("clamp", (5, 10, 0)).kind == "refused"
        assert oracle("clamp", (5, 0, 10)) == Want("value", 5)
        assert oracle("float_clamp", (0.5, math.nan, 1.0)).kind == "refused"
        assert oracle("string_char_code", ("abc", 3)).kind == "refused"
        assert oracle("string_char_code", ("abc", 2)) == Want("value", 99)
        assert oracle("string_repeat", ("ab", 2 ** 30)).kind == "refused"
        assert oracle("string_repeat", ("", INT_MAX)) == Want("value", 0)
        assert oracle("string_pad_start", ("abc", INT_MAX, "")).kind == "refused"
        assert oracle("string_pad_start", ("abc", 5, "")).kind == "refused"
        assert oracle("string_pad_start", ("abc", 5, "ab")).kind == "refused"
        assert oracle("string_pad_start", ("abc", 5, "\u00e9")).kind == "refused"
        assert oracle("string_pad_start", ("abc", 5, "a")) == Want("value", 5)
        assert oracle("array_range", (INT_MIN, INT_MAX)).kind == "refused"
        assert oracle("array_range", (INT_MAX, INT_MIN)) == Want("value", 0)
        assert oracle("array_range", (0, 2 ** 28 - 1)).kind == "heap"
        assert oracle("array_range", (0, 2 ** 28)).kind == "refused"
        assert oracle("array_range", (-1, 2 ** 28 - 1)).kind == "refused"
        assert oracle("string_slice", ("\u00e9", 0, 1)).kind == "refused"
        assert oracle("string_slice", ("\u00e9", 0, 2)) == Want("value", 2)
        assert oracle("string_slice", ("\u00e9", 1, 5)).kind == "refused"
        assert oracle("string_slice", ("ab", 3, 9)) == Want("value", 0)
        assert oracle("string_from_char_code", (127,)) == Want("value", 127)
        assert oracle("string_from_char_code", (128,)).kind == "refused"

    def test_a_zero_result_is_marked_with_its_sign(self) -> None:
        """`float_clamp`'s zeros are told apart by sign (spec §9.6.10), and
        the marker coincides with no result a cell returns."""
        assert oracle("float_clamp", (-1.0, 0.0, -0.0)) == Want("value", -ZERO_MARK)
        assert oracle("float_clamp", (0.0, -1.0, -0.0)) == Want("value", -ZERO_MARK)
        assert oracle("float_clamp", (-0.0, 0.0, 1.0)) == Want("value", ZERO_MARK)
        for a in tuples("float_clamp"):
            raw = float_clamp_oracle(*a)  # type: ignore[arg-type]
            assert raw is None or abs(raw) != ZERO_MARK, a


# ---------------------------------------------------------------------------
# Writing the cells as programs
# ---------------------------------------------------------------------------


def _string_lit(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def _lit(t: str, v: object) -> str:
    if t == "String":
        return _string_lit(str(v))
    if t == "Float64":
        assert isinstance(v, float)
        return _float_lit(v)
    assert isinstance(v, int)
    return _int_lit(v)


def _call(name: str, args: list[str]) -> str:
    return SHAPES[name].wrap.format(call=f"{name}({', '.join(args)})")


#: Cells per literal program: every call's check interns its own message,
#: and a module whose data does not fit its first page does not
#: instantiate (as `test_builtin_preconditions_1978.py` found).
_CHUNK = 40


@kept
def _literal_route(name: str, chunk: int) -> tuple[dict[str, list[str]], pipeline.Compiled]:
    types = _param_types(name)
    cells = tuples(name)[chunk * _CHUNK:(chunk + 1) * _CHUNK]
    src = "\n".join(
        f"public fn c{i}(@Unit -> @{SHAPES[name].ret})\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  {_call(name, [_lit(t, v) for t, v in zip(types, a, strict=True)])}\n}}\n"
        for i, a in enumerate(cells))
    verified = pipeline.verify(src, file=f"domain_{name}_literal.vera")
    pre = _clause(name).requires
    statuses: dict[str, list[str]] = {}
    for o in verified.obligations:
        if o.kind == "call_pre" and o.expr_text == pre:
            statuses.setdefault(o.fn_name, []).append(
                f"{o.status}/{o.error_code}" if o.error_code else o.status)
    compiled = pipeline.compile(src, file=f"domain_{name}_literal.vera")
    assert compiled.ok, compiled.diagnostics
    return statuses, compiled


def _pick_fn() -> str:
    """`pick`, the string a selector names, and `seen_<t>`, the identity:
    each a call whose result the caller's verifier reads only through
    `ensures(true)`, so a clause over it is neither proved nor refuted at
    the call (E532), where over a bare parameter it is refuted (E501)."""
    arms = "".join(
        f"if @Int.0 == {i} then {{ {_string_lit(s)} }} else {{ "
        for i, s in enumerate(_STRINGS))
    seen = "".join(
        f"private fn seen_{t.lower()}(@{t} -> @{t})\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  @{t}.0\n}}\n\n"
        for t in ("Int", "Nat", "Float64"))
    return (seen + "private fn pick(@Int -> @String)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n"
            f"{{\n  {arms}\"\"{' }' * len(_STRINGS)}\n}}\n")


def _param_signature(name: str) -> tuple[list[str], list[str]]:
    """The parameter function's parameter types and the call's argument
    expressions: an `Int` selector for a string (`pick`), a numerator and a
    denominator for a float (so a NaN or an infinity crosses the host
    boundary as two finite numbers), and the parameter itself otherwise."""
    fn_types: list[str] = []
    for t in _param_types(name):
        fn_types += {"String": ["Int"], "Float64": ["Float64", "Float64"]}.get(
            t, [t])

    def ref(position: int) -> str:
        t = fn_types[position]
        later = sum(1 for u in fn_types[position + 1:] if u == t)
        return f"@{t}.{later}"

    args: list[str] = []
    at = 0
    for t in _param_types(name):
        if t == "String":
            args.append(f"pick({ref(at)})")
            at += 1
        elif t == "Float64":
            args.append(f"seen_float64({ref(at)} / {ref(at + 1)})")
            at += 2
        else:
            args.append(f"seen_{t.lower()}({ref(at)})")
            at += 1
    return fn_types, args


def _param_args(name: str, a: tuple[object, ...]) -> list[object]:
    out: list[object] = []
    for t, v in zip(_param_types(name), a, strict=True):
        if t == "String":
            out.append(_STRINGS.index(str(v)))
        elif t == "Float64":
            assert isinstance(v, float)
            if math.isnan(v):
                out += [0.0, 0.0]
            elif math.isinf(v):
                out += [math.copysign(1.0, v), 0.0]
            else:
                out += [v, 1.0]
        else:
            out.append(v)
    return out


@kept
def _param_route(name: str) -> tuple[list[str], pipeline.Compiled]:
    fn_types, args = _param_signature(name)
    src = (_pick_fn() + "\n"
           f"public fn p({', '.join('@' + t for t in fn_types)} -> "
           f"@{SHAPES[name].ret})\n"
           "  requires(true)\n  ensures(true)\n  effects(pure)\n"
           f"{{\n  {_call(name, args)}\n}}\n")
    verified = pipeline.verify(src, file=f"domain_{name}_param.vera")
    pre = _clause(name).requires
    statuses = [f"{o.status}/{o.error_code}" for o in verified.obligations
                if o.kind == "call_pre" and o.expr_text == pre
                and o.fn_name == "p"]
    compiled = pipeline.compile(src, file=f"domain_{name}_param.vera")
    assert compiled.ok, compiled.diagnostics
    return statuses, compiled


# ---------------------------------------------------------------------------
# Running a cell, natively and in the browser
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Outcome:
    trap: str | None
    message: str
    value: object
    #: The value came through JSON (the browser harness).
    inexact: bool = False


def _native(compiled: pipeline.Compiled, fn: str, args: list[object]) -> Outcome:
    ran = pipeline.run(compiled, fn, args)
    if ran.trap is not None:
        return Outcome(ran.trap.kind, str(ran.trap), None)
    return Outcome(None, "", ran.value)


def _node_arg(v: object) -> str:
    if isinstance(v, float):
        text = repr(v)
        return text if "." in text else text.replace("e", ".0e")
    return str(v)


def _wasm_file(compiled: pipeline.Compiled, tmp: Path, stem: str) -> Path:
    """The module's bytes, written once per session and worker."""
    wasm = tmp / f"{stem}.wasm"
    if not wasm.exists():
        wasm.write_bytes(compiled.wasm_bytes)
    return wasm


def _browser(wasm: Path, fn: str, args: list[object]) -> Outcome:
    proc = subprocess.run(
        harness_command(wasm, "--fn", fn, "--", *(_node_arg(a) for a in args)),
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    return Outcome(out.get("trapKind"), str(out.get("error")),
                   out.get("value"), inexact=True)


def _agrees(name: str, want: Want, got: Outcome) -> None:
    domain = _clause(name)
    if want.kind == "refused":
        assert got.trap == domain.kind, got
        if domain.kind == "contract_violation":
            assert f"Precondition violation in built-in {name}(" in got.message
            assert f"requires({domain.requires}) failed" in got.message, got
        return
    if want.kind == "heap":
        assert got.trap == "heap_exhausted", got
        return
    assert got.trap is None, got
    if want.n is None:
        return
    if got.inexact and (isinstance(want.n, float) and not math.isfinite(want.n)
                        or isinstance(want.n, int) and abs(want.n) > 2 ** 53):
        # The browser harness reports its result as a JSON number: an
        # infinity is `null`, and an `Int` past 2^53 is rounded.
        return
    if isinstance(want.n, float):
        # Bit for bit, so a zero of the wrong sign is a different value
        # (`float_clamp`'s zeros arrive as `ZERO_MARK`, signed, by either
        # runtime).
        assert isinstance(got.value, (int, float)), got
        assert _same(float(got.value), want.n), (got, want)
    else:
        assert int(got.value) == want.n, (got, want)  # type: ignore[call-overload]


# ---------------------------------------------------------------------------
# The differential
# ---------------------------------------------------------------------------


#: The runtimes a cell runs on; the browser where Node can run the harness.
RUNTIMES = ["native", pytest.param("browser", marks=needs_node)]


def _cells() -> Iterator[tuple[str, int]]:
    for name in DOMAIN_NAMES:
        for i in range(len(tuples(name))):
            yield name, i


CELLS = list(_cells())


def _cell_id(name: str, i: int) -> str:
    a = tuples(name)[i]
    return f"{name}-" + "|".join(
        _STRINGS.index(v).__str__() + "s" if isinstance(v, str) else repr(v)
        for v in a)


IDS = [_cell_id(n, i) for n, i in CELLS]


@pytest.mark.parametrize("runtime", RUNTIMES)
@pytest.mark.parametrize(("name", "index"), CELLS, ids=IDS)
def test_a_literal_cell(name: str, index: int, runtime: str,
                        tmp_path_factory: pytest.TempPathFactory) -> None:
    """Literal arguments: the verifier decides the call exactly as the
    clause does (proved, or E501), and the run agrees.  A clause that calls
    a library function is decided too: the verifier has the value the
    function returns for known arguments (spec §6.4.2)."""
    a = tuples(name)[index]
    want = oracle(name, a)
    statuses, compiled = _literal_route(name, index // _CHUNK)
    fn = f"c{index % _CHUNK}"
    verdict = "violated/E501" if want.kind == "refused" else "verified"
    assert statuses.get(fn) == [verdict], (a, statuses.get(fn))
    if want.kind == "large":
        return
    if runtime == "native":
        got = _native(compiled, fn, [])
    else:
        wasm = _wasm_file(compiled, tmp_path_factory.getbasetemp(),
                          f"domain_{name}_lit{index // _CHUNK}")
        got = _browser(wasm, fn, [])
    _agrees(name, want, got)


def _param_verdict(name: str) -> str:
    """The verdict on a call over values the verifier cannot see.  Every
    `Int`, `Nat` and `Float64` value is one the verifier states, so a
    falsifiable clause over numbers alone is refuted (E501: some value of
    the result types violates it).  The length of a string it cannot see is
    one it cannot state, so a clause that reads one is left to run time
    (E532)."""
    return ("tier3/E532" if "string_length(" in _clause(name).requires
            or _reads_the_library(name) else "violated/E501")


def _reads_the_library(name: str) -> bool:
    """Whether *name*'s clause calls a function the library declares in
    Vera (`string_is_char_boundary`, #509), read from the clause."""
    return any(isinstance(BUILTINS[c].lowering, Prelude)
               for c in builtin_domains.clause_calls(name)
               if c in BUILTINS)


@pytest.mark.parametrize("runtime", RUNTIMES)
@pytest.mark.parametrize(("name", "index"), CELLS, ids=IDS)
def test_a_parameter_cell(name: str, index: int, runtime: str,
                          tmp_path_factory: pytest.TempPathFactory) -> None:
    """Values the verifier cannot see (each a call's result it reads
    through `ensures(true)` alone): the call is never proved, since the
    clause is falsifiable (the oracle holds a refused tuple of every
    built-in); and the compiled clause decides the run as the oracle does."""
    a = tuples(name)[index]
    want = oracle(name, a)
    statuses, compiled = _param_route(name)
    assert statuses == [_param_verdict(name)], statuses
    if want.kind == "large":
        return
    args = _param_args(name, a)
    if runtime == "native":
        got = _native(compiled, "p", args)
    else:
        wasm = _wasm_file(compiled, tmp_path_factory.getbasetemp(),
                          f"domain_{name}_param")
        got = _browser(wasm, "p", args)
    _agrees(name, want, got)


# ---------------------------------------------------------------------------
# The repros, unparametrised
# ---------------------------------------------------------------------------


def test_repro_2107_a_float_clamp_of_three_quotients() -> None:
    """The cells that ran out of time: `float_clamp` of three calls of one
    pure function, each on a quotient of two parameters.  The clause is
    refuted from the results alone, with the input it is refuted at shown;
    the values were withheld where the solver spent its budget on whether
    the quotients are equal."""
    statuses, compiled = _param_route("float_clamp")
    assert statuses == ["violated/E501"]
    for a in ((-1.0, -1.0, 1.0), (-1.0, math.inf, math.inf)):
        got = _native(compiled, "p", _param_args("float_clamp", a))
        _agrees("float_clamp", oracle("float_clamp", a), got)
    fn_types, args = _param_signature("float_clamp")
    verified = pipeline.verify(
        _pick_fn() + "\n"
        f"public fn p({', '.join('@' + t for t in fn_types)} -> @Float64)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  float_clamp({', '.join(args)})\n}}\n")
    [row] = [o for o in verified.obligations if o.kind == "call_pre"]
    assert row.counterexample

#: The comparisons WAT writes, by instruction name.
_COMPARE = re.compile(r"^i(?:32|64)\.(?:eq|ne|lt_[su]|gt_[su]|le_[su]|ge_[su])$")
_CONST = re.compile(r"^i(?:32|64)\.const\s+(-?(?:0x[0-9a-fA-F]+|\d+))$")


def _function_body(wat: str, fn: str) -> list[str]:
    """The instructions of exported function *fn*, one per line."""
    lines = wat.splitlines()
    start = next(i for i, line in enumerate(lines)
                 if line.lstrip().startswith(f"(func $:{fn} "))
    body: list[str] = []
    for line in lines[start + 1:]:
        text = line.strip()
        if text.startswith("(func ") or text.startswith("(export "):
            break
        if text and not text.startswith(";;") and not text.startswith("(local"):
            body.append(text)
    return body


def _compared_constants(body: list[str]) -> set[int]:
    """Every constant a comparison reads: a constant whose next instruction
    (bar a `local.get` of the other operand, or a widening) is a compare."""
    found: set[int] = set()
    for i, ins in enumerate(body):
        m = _CONST.match(ins)
        if not m:
            continue
        for nxt in body[i + 1:i + 4]:
            if _COMPARE.match(nxt):
                found.add(int(m.group(1), 0) & 0xFFFFFFFFFFFFFFFF)
                break
            if not (nxt.startswith("local.get") or "extend" in nxt):
                break
    return found


def _forget_parses() -> None:
    """Drop every parse of a clause, so the next reader parses the record
    as it now stands."""
    builtin_domains.domain_contract.cache_clear()
    builtin_domains.call_contract.cache_clear()
    builtin_domains.clause_types.cache_clear()


def _vacuous(monkeypatch: pytest.MonkeyPatch, name: str) -> None:
    """Make built-in *name*'s declared clause `true`, so its compiled check
    holds no constant, and drop the parses of the old one."""
    spec = BUILTINS[name]
    assert spec.domain is not None
    monkeypatch.setitem(BUILTINS, name, dataclasses.replace(
        spec, domain=dataclasses.replace(spec.domain, requires="true")))
    _forget_parses()


@pytest.fixture
def _fresh_domains() -> Iterator[None]:
    _forget_parses()
    yield
    _forget_parses()


def test_repro_no_domain_constant_is_compared_outside_the_clause(
        monkeypatch: pytest.MonkeyPatch, _fresh_domains: None) -> None:
    """With every clause made vacuous, the WAT of a call of each built-in
    compares no constant its declared clause writes: a translation that
    keeps a hand-written bound (`_HEAP_REQUEST_LIMIT`, `_RANGE_COUNT_LIMIT`)
    compares it here.  The constants are read from the registry, as the
    clause writes them, and as the 32-bit pattern a narrowed one takes."""
    constants: dict[str, set[int]] = {}
    for name in DOMAIN_NAMES:
        constants[name] = {c for c in _constants(name)} | {
            c & 0xFFFFFFFF for c in _constants(name)}
    for name in DOMAIN_NAMES:
        _vacuous(monkeypatch, name)
    offenders: dict[str, set[int]] = {}
    for name in DOMAIN_NAMES:
        fn_types, args = _param_signature(name)
        src = (_pick_fn() + "\n"
               f"public fn p({', '.join('@' + t for t in fn_types)} -> "
               f"@{SHAPES[name].ret})\n"
               "  requires(true)\n  ensures(true)\n  effects(pure)\n"
               f"{{\n  {_call(name, args)}\n}}\n")
        compiled = pipeline.compile(src, file=f"wat_{name}.vera")
        assert compiled.ok, compiled.diagnostics
        every = set().union(*constants.values())
        hit = _compared_constants(_function_body(compiled.wat, "p")) & every
        if hit:
            offenders[name] = hit
    assert offenders == {}, offenders


def test_repro_the_wat_scan_finds_a_compared_constant() -> None:
    """The scan above is not blind: it finds a domain constant a user's own
    comparison writes."""
    src = ("public fn p(@Int -> @Bool)\n"
           "  requires(true)\n  ensures(true)\n  effects(pure)\n"
           "{\n  @Int.0 < 268435456\n}\n")
    compiled = pipeline.compile(src, file="wat_scan.vera")
    assert 268435456 in _compared_constants(_function_body(compiled.wat, "p"))


_ONCE_SRC = """\
private fn say_s(@String -> @String)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(@String.0);
  @String.0
}

private fn say_n(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(nat_to_string(@Nat.0));
  @Nat.0
}

private fn say_i(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(int_to_string(@Int.0));
  @Int.0
}

public fn main(-> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Nat = string_length(string_pad_start(say_s("a"), say_n(4), say_s("x")));
  let @Int = clamp(say_i(7), say_i(1), say_i(9));
  let @Int = array_length(array_range(say_i(2), say_i(5)));
  IO.print(";");
  IO.print(nat_to_string(@Nat.0));
  IO.print(int_to_string(@Int.1));
  IO.print(int_to_string(@Int.0))
}
"""


def test_repro_each_argument_is_evaluated_once_in_order() -> None:
    """A domain call evaluates each argument once, left to right, before
    its clause and its translation read the values: the clause is compiled
    over the values, not over the argument expressions."""
    ran = pipeline.run(_ONCE_SRC, "main", file="once.vera")
    assert ran.trap is None, ran.trap
    assert ran.stdout == "a4x719" "25" ";" "4" "7" "3", ran.stdout


def test_repro_an_argument_that_traps_stops_the_call_before_its_check() -> None:
    """An argument that traps is the call's trap, not the clause's."""
    src = ("public fn p(@Int -> @Int)\n"
           "  requires(true)\n  ensures(true)\n  effects(pure)\n"
           "{\n  clamp(1, 10 / @Int.0, 0)\n}\n")
    ran = pipeline.run(src, "p", [0], file="once_trap.vera")
    assert ran.trap is not None and ran.trap.kind == "divide_by_zero", ran.trap


def test_repro_the_run_time_follows_the_record(
        monkeypatch: pytest.MonkeyPatch, _fresh_domains: None) -> None:
    """The mutant: a clause constant changed in the registry changes what
    the compiled program admits; reverted, the program admits what it did.
    A translation that compares by a bound of its own ignores the record."""
    name = "string_repeat"
    src = ("public fn p(@Nat -> @Nat)\n"
           "  requires(true)\n  ensures(true)\n  effects(pure)\n"
           '{\n  string_length(string_repeat("ab", @Nat.0))\n}\n')
    spec = BUILTINS[name]
    assert spec.domain is not None
    limit = max(_constants(name))
    mutated = spec.domain.requires.replace(str(limit), "100")
    assert mutated != spec.domain.requires
    monkeypatch.setitem(BUILTINS, name, dataclasses.replace(
        spec, domain=dataclasses.replace(spec.domain, requires=mutated)))
    _forget_parses()
    compiled = pipeline.compile(src, file="mutant.vera")
    assert compiled.ok, compiled.diagnostics
    assert pipeline.run(compiled, "p", [40]).value == 80
    refused = pipeline.run(compiled, "p", [60])
    assert refused.trap is not None, refused.value
    assert refused.trap.kind == "contract_violation"
    assert f"requires({mutated}) failed" in str(refused.trap)

    monkeypatch.undo()
    _forget_parses()
    reverted = pipeline.compile(src, file="mutant.vera")
    assert reverted.ok, reverted.diagnostics
    assert pipeline.run(reverted, "p", [60]).value == 120
