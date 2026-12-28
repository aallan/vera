"""#1978: `clamp`, `float_clamp` and `decimal_from_float` declare preconditions.

The rule (spec §9.6.10 and §9.7.2): `clamp(v, lo, hi)` and
`float_clamp(v, lo, hi)` require `lo <= hi` (for `float_clamp` the IEEE
`<=`, false when a bound is NaN), and `decimal_from_float(f)` requires a
finite `f`.  Each is the built-in's declared `requires` (`Domain` in
`vera/builtins.py`, the mechanism `string_char_code` is the first member
of, #1480, for the first two, and `decimal_from_float`'s own, in the
library, #1731): obligated at each call, proved there, refused (E501) where it
may not hold, and checked at run time, where the check reports a contract
violation naming the built-in.  Before this a reversed interval returned
`hi` (`clamp(5, 10, 0)` was 0), a NaN bound returned NaN, and
`decimal_from_float` of a NaN or an infinity returned a `Decimal` that was
one.

The class is a built-in whose precondition the language did not state, so
a call outside its domain returned a value.  Its boundary is the domain of
each of the three, and the instrument is the matrix over that boundary
(the interval in order, equal, one apart and reversed, at the `Int`
extremes; both zeros, both infinities and NaN in each position of
`float_clamp`; finite, subnormal, largest, zero, NaN and infinite arguments
of `decimal_from_float`), by every route a call runs on, against an oracle
written from the definition, never the implementation under test:

- a parameter, run natively: one compiled module, every cell handed to it;
  a cell traps exactly where the oracle's precondition is false, as a
  `contract_violation` naming the built-in, and otherwise returns the
  oracle's value, bit for bit;
- a literal call, verified and run: the verifier decides a constant call,
  `verified` where the oracle's precondition holds and `violated` (E501)
  where it does not, and the run traps exactly where it says `violated`
  (the differential);
- the browser runtime (Node), the same module bytes;
- the edges that decide a verifier verdict, and the routes that decide no
  cell by value (a caller's premise that proves the precondition; a value
  the verifier cannot state, Tier 3, whose check is reconciled), each an
  unparametrised `repro` test.

A precondition makes the verifier assume nothing at the call: the model of
`float_clamp`'s value does not assume `lo <= hi`, so a postcondition that
holds only under it is not proved (`test_repro_the_model_assumes_no_order`).
"""

from __future__ import annotations

import functools
import json
import math
import struct
import subprocess
from decimal import Decimal
from pathlib import Path

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import harness_command, needs_node as _needs_node
from vera import ast, prelude
from vera.builtins import BUILTINS
from vera.formatter import format_expr_canonical

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/builtin_domains.py",
    "vera/wasm/calls.py",
    "vera/wasm/calls_math.py",
    "vera/wasm/calls_containers.py",
    "vera/smt.py",
])


INT_MIN = -(2 ** 63)
INT_MAX = 2 ** 63 - 1
F_MAX = 1.7976931348623157e308
MIN_SUB = 5e-324



def _pre(name: str) -> str:
    """The built-in's declared clause, as its record or its library
    declaration writes it: the message names it, and the oracles below
    state it independently."""
    domain = BUILTINS[name].domain
    if domain is not None:
        return domain.requires
    (decl,) = (fn for fn in prelude._library_fns() if fn.name == name)
    (clause,) = (c for c in decl.contracts if isinstance(c, ast.Requires))
    return format_expr_canonical(clause.expr)


CLAMP_PRE = _pre("clamp")
FLOAT_CLAMP_PRE = _pre("float_clamp")
DECIMAL_PRE = _pre("decimal_from_float")


# ---------------------------------------------------------------------------
# The oracles, from the definitions
# ---------------------------------------------------------------------------


def clamp_oracle(v: int, lo: int, hi: int) -> int | None:
    """The value of `[lo, hi]` nearest to `v`; None where `lo > hi`."""
    if lo > hi:
        return None
    if v < lo:
        return lo
    if v > hi:
        return hi
    return v


def _ieee_le(a: float, b: float) -> bool:
    """IEEE 754 `a <= b`: false when either is NaN, true for `-0 <= +0`
    and `+0 <= -0`, written from the standard's cases."""
    if math.isnan(a) or math.isnan(b):
        return False
    if a == 0.0 and b == 0.0:
        return True
    return a < b or a == b


def _key(x: float) -> tuple[float, int]:
    """WebAssembly's `f64.max`/`f64.min` order: IEEE order, with `-0.0`
    below `+0.0`."""
    return (x, 1 if x == 0.0 and math.copysign(1.0, x) > 0 else 0)


def float_clamp_oracle(v: float, lo: float, hi: float) -> float | None:
    """None where the precondition fails; NaN for a NaN `v`; otherwise
    `min(max(v, lo), hi)` in the order `f64.max` and `f64.min` use (spec
    §9.6.10: a zero result takes its sign from those two instructions)."""
    if not _ieee_le(lo, hi):
        return None
    if math.isnan(v):
        return math.nan
    m = v if _key(v) >= _key(lo) else lo
    return m if _key(m) <= _key(hi) else hi


def decimal_oracle(f: float) -> float | None:
    """The value `decimal_from_float(f)` holds, as a float, or None where
    `f` is not finite.  The conversion is exact or shortest-repr, and both
    read back as `f`."""
    if math.isnan(f) or math.isinf(f):
        return None
    return f


def _same(a: float, b: float) -> bool:
    """Bit for bit, but any NaN is NaN."""
    if math.isnan(a) or math.isnan(b):
        return math.isnan(a) and math.isnan(b)
    return struct.pack("<d", a) == struct.pack("<d", b)


# ---------------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------------

_INT_BOUNDS = (INT_MIN, -1, 0, 1, INT_MAX)
_INT_VALUES = (INT_MIN, INT_MIN + 1, -2, -1, 0, 1, 2, INT_MAX - 1, INT_MAX)
INT_CELLS: list[tuple[int, int, int]] = [
    (v, lo, hi) for lo in _INT_BOUNDS for hi in _INT_BOUNDS for v in _INT_VALUES]

_FLOAT_BOUNDS = (-math.inf, -1.0, -0.0, 0.0, 1.0, math.inf, math.nan)
_FLOAT_VALUES = (-math.inf, -F_MAX, -1.5, -0.0, 0.0, MIN_SUB, 0.5, 1.0, 1.5,
                 F_MAX, math.inf, math.nan)
FLOAT_CELLS: list[tuple[float, float, float]] = [
    (v, lo, hi) for lo in _FLOAT_BOUNDS for hi in _FLOAT_BOUNDS
    for v in _FLOAT_VALUES]

DECIMAL_CELLS: list[float] = [
    0.0, -0.0, MIN_SUB, -MIN_SUB, 2.2250738585072014e-308, 0.1, 2.5, -3.7,
    1e22, 2.0 ** 53 + 2, F_MAX, -F_MAX, math.inf, -math.inf, math.nan]


def _int_lit(n: int) -> str:
    if n == INT_MIN:
        return f"(0 - {INT_MAX} - 1)"
    return str(n) if n >= 0 else f"(0 - {-n})"


def _float_lit(x: float) -> str:
    """A Vera expression whose value is exactly *x*."""
    if math.isnan(x):
        return "nan()"
    if math.isinf(x):
        return "infinity()" if x > 0 else "(0.0 - infinity())"
    if x == 0.0:
        return "((0.0 - 1.0) * 0.0)" if math.copysign(1.0, x) < 0 else "0.0"
    if x < 0:
        return f"(0.0 - {_float_lit(-x)})"
    text = format(Decimal(repr(x)), "f")
    if "." not in text:
        text += ".0"
    return text


def _fid(x: float) -> str:
    return repr(x)


class TestTheOracle:
    """The oracle states the definition, checked without the compiler."""

    def test_the_reported_values(self) -> None:
        assert clamp_oracle(5, 10, 0) is None
        assert clamp_oracle(15, 0, 10) == 10
        nan_value = float_clamp_oracle(math.nan, 0.0, 1.0)
        assert nan_value is not None and math.isnan(nan_value)
        assert float_clamp_oracle(0.5, math.nan, 1.0) is None
        assert float_clamp_oracle(0.5, 0.0, math.nan) is None
        assert decimal_oracle(math.nan) is None
        assert decimal_oracle(math.inf) is None

    def test_the_zeros(self) -> None:
        for (v, lo, hi), want in (((-0.0, 0.0, 1.0), 0.0),
                                  ((0.0, -1.0, -0.0), -0.0),
                                  ((1.0, 0.0, -0.0), -0.0),
                                  ((-1.0, 0.0, -0.0), -0.0)):
            got = float_clamp_oracle(v, lo, hi)
            assert got is not None and _same(got, want), (v, lo, hi, got)
        assert _ieee_le(0.0, -0.0) and _ieee_le(-0.0, 0.0)

    def test_the_literals_are_the_values(self) -> None:
        for x in (*_FLOAT_VALUES, *DECIMAL_CELLS):
            if not (math.isnan(x) or math.isinf(x) or x == 0.0):
                assert _same(float(_float_lit(abs(x))), abs(x)), x


# --- by a parameter, run natively -------------------------------------------

_PARAM_SRC = """\
public fn cl(@Int, @Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  clamp(@Int.2, @Int.1, @Int.0)
}

public fn fc(@Float64, @Float64, @Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  float_clamp(@Float64.2, @Float64.1, @Float64.0)
}

public fn df(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  decimal_to_float(decimal_from_float(@Float64.0))
}
"""


@functools.cache
def _param_module() -> pipeline.Compiled:
    compiled = pipeline.compile(_PARAM_SRC, file="precond_param.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def _violation(builtin: str) -> str:
    """How the message of a failed check begins: a record's domain is
    checked at the call, of a built-in, and a library function's `requires`
    in the function."""
    kind = "built-in " if BUILTINS[builtin].domain is not None else ""
    return f"Precondition violation in {kind}{builtin}("


def _assert_trapped(ran: pipeline.Ran, builtin: str, pre: str) -> None:
    assert ran.trap is not None, ran.value
    assert ran.trap.kind == "contract_violation", ran.trap.kind
    message = str(ran.trap)
    assert _violation(builtin) in message, message
    assert f"requires({pre}) failed" in message, message


@pytest.mark.parametrize(("v", "lo", "hi"), INT_CELLS)
def test_clamp_of_parameters(v: int, lo: int, hi: int) -> None:
    ran = pipeline.run(_param_module(), "cl", [v, lo, hi])
    expected = clamp_oracle(v, lo, hi)
    if expected is None:
        _assert_trapped(ran, "clamp", CLAMP_PRE)
    else:
        assert ran.trap is None, ran.trap
        assert ran.value == expected


@pytest.mark.parametrize(("v", "lo", "hi"), FLOAT_CELLS, ids=[
    f"{_fid(v)}|{_fid(lo)}|{_fid(hi)}" for v, lo, hi in FLOAT_CELLS])
def test_float_clamp_of_parameters(v: float, lo: float, hi: float) -> None:
    ran = pipeline.run(_param_module(), "fc", [v, lo, hi])
    expected = float_clamp_oracle(v, lo, hi)
    if expected is None:
        _assert_trapped(ran, "float_clamp", FLOAT_CLAMP_PRE)
    else:
        assert ran.trap is None, ran.trap
        assert isinstance(ran.value, float)
        assert _same(ran.value, expected), (ran.value, expected)


@pytest.mark.parametrize("f", DECIMAL_CELLS, ids=[_fid(f) for f in DECIMAL_CELLS])
def test_decimal_from_float_of_a_parameter(f: float) -> None:
    ran = pipeline.run(_param_module(), "df", [f])
    expected = decimal_oracle(f)
    if expected is None:
        _assert_trapped(ran, "decimal_from_float", DECIMAL_PRE)
    else:
        assert ran.trap is None, ran.trap
        # A zero's sign is the zero-printing line's (#1978), not this one.
        assert ran.value == expected, (ran.value, expected)


# --- of literals: verified, then run (the differential) ---------------------


def _literal_program(ret: str, calls: list[str]) -> str:
    return "\n".join(
        f"public fn c{i}(@Unit -> @{ret})\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        f"  {call}\n"
        "}\n"
        for i, call in enumerate(calls))


def _int_call(v: int, lo: int, hi: int) -> str:
    return f"clamp({_int_lit(v)}, {_int_lit(lo)}, {_int_lit(hi)})"


def _float_call(v: float, lo: float, hi: float) -> str:
    return f"float_clamp({_float_lit(v)}, {_float_lit(lo)}, {_float_lit(hi)})"


def _decimal_call(f: float) -> str:
    return f"decimal_to_float(decimal_from_float({_float_lit(f)}))"


_LITERAL_ROUTES: dict[str, tuple[str, str, list[str]]] = {
    "clamp": ("Int", CLAMP_PRE, [_int_call(*c) for c in INT_CELLS]),
    "float_clamp": ("Float64", FLOAT_CLAMP_PRE,
                    [_float_call(*c) for c in FLOAT_CELLS]),
    "decimal_from_float": ("Float64", DECIMAL_PRE,
                           [_decimal_call(f) for f in DECIMAL_CELLS]),
}


#: Cells per program.  Every call's check interns its own message, and a
#: module whose data does not fit its one initial page of memory does not
#: instantiate (a defect of its own, outside this class), so a route is
#: verified and compiled in programs of this many calls.
_CHUNK = 40


@kept
def _literal_route(name: str, chunk: int) -> tuple[dict[str, list[str]], pipeline.Compiled]:
    """Each function's domain records, and the module, for one chunk of a
    built-in's literal calls: one program, verified once and compiled
    once.  Function `c<i>` is the chunk's `i`-th cell."""
    ret, pre, calls = _LITERAL_ROUTES[name]
    src = _literal_program(ret, calls[chunk * _CHUNK:(chunk + 1) * _CHUNK])
    verified = pipeline.verify(src, file=f"precond_{name}_literal.vera")
    statuses: dict[str, list[str]] = {}
    for o in verified.obligations:
        if o.kind == "call_pre" and o.expr_text == pre:
            statuses.setdefault(o.fn_name, []).append(
                f"{o.status}/{o.error_code}" if o.error_code else o.status)
    compiled = pipeline.compile(src, file=f"precond_{name}_literal.vera")
    assert compiled.ok, compiled.diagnostics
    return statuses, compiled


def _decided(name: str, index: int, holds: bool) -> pipeline.Ran:
    """A constant call is decided: proved where the precondition holds,
    E501 where it does not, never left to run time; and the run traps
    exactly where the verifier refused the call."""
    statuses, compiled = _literal_route(name, index // _CHUNK)
    fn = f"c{index % _CHUNK}"
    want = "verified" if holds else "violated/E501"
    assert statuses.get(fn) == [want], (index, statuses.get(fn))
    ran = pipeline.run(compiled, fn)
    assert (ran.trap is not None) == (not holds), (index, ran.trap)
    return ran


@pytest.mark.parametrize("index", range(len(INT_CELLS)),
                         ids=[f"{v}|{lo}|{hi}" for v, lo, hi in INT_CELLS])
def test_clamp_of_literals_verifier_against_run(index: int) -> None:
    expected = clamp_oracle(*INT_CELLS[index])
    ran = _decided("clamp", index, expected is not None)
    if expected is None:
        _assert_trapped(ran, "clamp", CLAMP_PRE)
    else:
        assert ran.value == expected


@pytest.mark.parametrize("index", range(len(FLOAT_CELLS)), ids=[
    f"{_fid(v)}|{_fid(lo)}|{_fid(hi)}" for v, lo, hi in FLOAT_CELLS])
def test_float_clamp_of_literals_verifier_against_run(index: int) -> None:
    expected = float_clamp_oracle(*FLOAT_CELLS[index])
    ran = _decided("float_clamp", index, expected is not None)
    if expected is None:
        _assert_trapped(ran, "float_clamp", FLOAT_CLAMP_PRE)
    else:
        assert isinstance(ran.value, float)
        assert _same(ran.value, expected), (ran.value, expected)


@pytest.mark.parametrize("index", range(len(DECIMAL_CELLS)),
                         ids=[_fid(f) for f in DECIMAL_CELLS])
def test_decimal_from_float_of_a_literal_verifier_against_run(index: int) -> None:
    expected = decimal_oracle(DECIMAL_CELLS[index])
    ran = _decided("decimal_from_float", index, expected is not None)
    if expected is None:
        _assert_trapped(ran, "decimal_from_float", DECIMAL_PRE)
    else:
        assert ran.value == expected


# --- under the browser runtime ----------------------------------------------

_SAME_SRC = """\
private fn same(@Float64, @Float64 -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  if float_is_nan(@Float64.0) then {
    float_is_nan(@Float64.1)
  } else {
    @Float64.1 == @Float64.0 && 1.0 / @Float64.1 == 1.0 / @Float64.0
  }
}
"""


def _node(wasm: Path) -> dict[str, object]:
    proc = subprocess.run(
        harness_command(wasm),
        capture_output=True, text=True, encoding="utf-8", timeout=60, check=False,
    )
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert isinstance(out, dict)
    return out


def _main(lines: list[str]) -> str:
    return "\n".join([
        _PARAM_SRC, _SAME_SRC,
        "public fn main(@Unit -> @Unit)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(<IO>)",
        "{",
        *lines,
        "  ()",
        "}",
        "",
    ])


def _returning_program() -> str:
    """Every cell whose precondition holds, each line `1` where the result
    is the oracle's (bit for bit, a NaN as a NaN), else `0`."""
    lines = []
    for v, lo, hi in INT_CELLS:
        expected = clamp_oracle(v, lo, hi)
        if expected is not None:
            lines.append(
                f"  IO.print(string_concat(int_to_string(cl({_int_lit(v)}, "
                f'{_int_lit(lo)}, {_int_lit(hi)})), "\\n"));')
    for v, lo, hi in FLOAT_CELLS:
        fexp = float_clamp_oracle(v, lo, hi)
        if fexp is not None:
            lines.append(
                f"  IO.print(if same(fc({_float_lit(v)}, {_float_lit(lo)}, "
                f'{_float_lit(hi)}), {_float_lit(fexp)}) then {{ "1\\n" }} '
                'else { "0\\n" });')
    for f in DECIMAL_CELLS:
        dexp = decimal_oracle(f)
        if dexp is not None:
            lines.append(
                f"  IO.print(if df({_float_lit(f)}) == {_float_lit(dexp)} "
                'then { "1\\n" } else { "0\\n" });')
    return _main(lines)


def _expected_returning() -> list[str]:
    out = [str(e) for e in (clamp_oracle(*c) for c in INT_CELLS) if e is not None]
    out += ["1" for c in FLOAT_CELLS if float_clamp_oracle(*c) is not None]
    out += ["1" for f in DECIMAL_CELLS if decimal_oracle(f) is not None]
    return out


@kept
def _returning_outputs(tmp: Path) -> tuple[list[str], list[str]]:
    compiled = pipeline.compile(_returning_program(), file="precond_browser.vera")
    assert compiled.ok, compiled.diagnostics
    wasm = tmp / "precond_browser.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    native = pipeline.run(compiled).stdout.splitlines()
    browser = str(_node(wasm)["stdout"]).splitlines()
    return native, browser


@_needs_node
def test_the_returning_cells_under_the_browser_runtime(
        tmp_path_factory: pytest.TempPathFactory) -> None:
    native, browser = _returning_outputs(tmp_path_factory.mktemp("precond_browser"))
    expected = _expected_returning()
    assert native == expected
    assert browser == expected


#: One refused call of each kind of refusal: the trap depends on the bounds
#: (the argument) alone, so one value stands for each.
_BROWSER_TRAPS: list[tuple[str, str]] = [
    *((f"cl(0, {_int_lit(lo)}, {_int_lit(hi)})", "clamp")
      for lo in _INT_BOUNDS for hi in _INT_BOUNDS if lo > hi),
    *((f"fc(0.5, {_float_lit(lo)}, {_float_lit(hi)})", "float_clamp")
      for lo in _FLOAT_BOUNDS for hi in _FLOAT_BOUNDS if not _ieee_le(lo, hi)),
    *((f"df({_float_lit(f)})", "decimal_from_float")
      for f in DECIMAL_CELLS if decimal_oracle(f) is None),
]


@_needs_node
@pytest.mark.parametrize(("call", "builtin"), _BROWSER_TRAPS)
def test_a_refused_call_traps_under_the_browser_runtime(
        call: str, builtin: str, tmp_path: Path) -> None:
    show = (f"int_to_string({call})" if builtin == "clamp"
            else f"int_to_string(float_to_int({call}))")
    compiled = pipeline.compile(_main([f"  IO.print({show});"]),
                                file="precond_trap.vera")
    assert compiled.ok, compiled.diagnostics
    wasm = tmp_path / "precond_trap.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    out = _node(wasm)
    assert out.get("trapKind") == "contract_violation", out
    assert _violation(builtin) in str(out.get("error")), out
    assert out.get("stdout") == ""


# ---------------------------------------------------------------------------
# The edges, unparametrised: each decides a verifier verdict, or the verdict
# against the run, so each is stated where every pull request runs it.
# ---------------------------------------------------------------------------


def _one(call: str, ret: str = "Int", pre: str = CLAMP_PRE) -> tuple[list[str], pipeline.Ran]:
    src = _literal_program(ret, [call])
    verified = pipeline.verify(src, file="precond_edge.vera")
    statuses = [f"{o.status}/{o.error_code}" if o.error_code else o.status
                for o in verified.obligations
                if o.kind == "call_pre" and o.expr_text == pre]
    return statuses, pipeline.run(src, "c0", file="precond_edge.vera")


def test_repro_clamp_reversed_interval_is_refused() -> None:
    """The reported instance: `clamp(5, 10, 0)` returned 0."""
    statuses, ran = _one("clamp(5, 10, 0)")
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "clamp", CLAMP_PRE)
    assert "`clamp(5, 10, 0)`, which needs `10 <= 0`" in str(ran.trap)


def test_repro_clamp_lo_equal_to_hi_is_proved() -> None:
    statuses, ran = _one("clamp(7, 3, 3)")
    assert statuses == ["verified"]
    assert ran.value == 3


def test_repro_clamp_lo_one_above_hi_is_refused() -> None:
    statuses, ran = _one("clamp(0, 1, 0)")
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "clamp", CLAMP_PRE)


def test_repro_clamp_at_the_int_extremes() -> None:
    statuses, ran = _one(f"clamp(0, {_int_lit(INT_MIN)}, {INT_MAX})")
    assert statuses == ["verified"]
    assert ran.value == 0
    statuses, ran = _one(f"clamp(0, {INT_MAX}, {_int_lit(INT_MIN)})")
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "clamp", CLAMP_PRE)
    statuses, ran = _one(f"clamp({_int_lit(INT_MIN)}, {INT_MAX}, {INT_MAX})")
    assert statuses == ["verified"]
    assert ran.value == INT_MAX


def _fone(call: str) -> tuple[list[str], pipeline.Ran]:
    return _one(call, "Float64", FLOAT_CLAMP_PRE)


@pytest.mark.parametrize("call", [
    "float_clamp(0.5, nan(), 1.0)",
    "float_clamp(0.5, 0.0, nan())",
    "float_clamp(nan(), nan(), nan())",
])
def test_repro_float_clamp_nan_bound_is_refused(call: str) -> None:
    statuses, ran = _fone(call)
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "float_clamp", FLOAT_CLAMP_PRE)


def test_repro_float_clamp_nan_value_is_nan() -> None:
    """Not a precondition failure: NaN, as `f64.max`/`f64.min` give it."""
    statuses, ran = _fone("float_clamp(nan(), 0.0, 1.0)")
    assert statuses == ["verified"]
    assert isinstance(ran.value, float) and math.isnan(ran.value)


def test_repro_float_clamp_reversed_interval_is_refused() -> None:
    statuses, ran = _fone("float_clamp(0.5, 1.0, 0.0)")
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "float_clamp", FLOAT_CLAMP_PRE)


@pytest.mark.parametrize(("lo", "hi", "v", "expected"), [
    ("0.0", "((0.0 - 1.0) * 0.0)", "1.0", -0.0),
    ("((0.0 - 1.0) * 0.0)", "0.0", "((0.0 - 1.0) * 0.0)", -0.0),
    ("0.0", "1.0", "((0.0 - 1.0) * 0.0)", 0.0),
    ("(0.0 - 1.0)", "((0.0 - 1.0) * 0.0)", "0.0", -0.0),
])
def test_repro_float_clamp_zeros_of_either_sign_are_bounds(
        lo: str, hi: str, v: str, expected: float) -> None:
    statuses, ran = _fone(f"float_clamp({v}, {lo}, {hi})")
    assert statuses == ["verified"]
    assert isinstance(ran.value, float) and _same(ran.value, expected)


def test_repro_float_clamp_infinite_bounds_are_bounds() -> None:
    statuses, ran = _fone("float_clamp(2.5, 0.0 - infinity(), infinity())")
    assert statuses == ["verified"]
    assert ran.value == 2.5
    statuses, ran = _fone("float_clamp(infinity(), 0.0, 1.0)")
    assert statuses == ["verified"]
    assert ran.value == 1.0
    statuses, ran = _fone("float_clamp(0.5, infinity(), 0.0 - infinity())")
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "float_clamp", FLOAT_CLAMP_PRE)


def _done(arg: str) -> tuple[list[str], pipeline.Ran]:
    return _one(f"decimal_to_float(decimal_from_float({arg}))", "Float64",
                DECIMAL_PRE)


@pytest.mark.parametrize("arg", ["nan()", "infinity()", "0.0 - infinity()"])
def test_repro_decimal_from_float_non_finite_is_refused(arg: str) -> None:
    """The reported instance: each returned a `Decimal` that was one."""
    statuses, ran = _done(arg)
    assert statuses == ["violated/E501"]
    _assert_trapped(ran, "decimal_from_float", DECIMAL_PRE)


@pytest.mark.parametrize("f", [F_MAX, -F_MAX, MIN_SUB, 0.0, -0.0],
                         ids=["max", "-max", "min_subnormal", "+0", "-0"])
def test_repro_decimal_from_float_finite_extremes_are_proved(f: float) -> None:
    statuses, ran = _done(_float_lit(f))
    assert statuses == ["verified"]
    assert ran.value == f


# --- the routes no cell decides by value ------------------------------------

_PREMISE_SRC = """\
public fn cl(@Int, @Int, @Int -> @Int)
  requires(@Int.1 <= @Int.0)
  ensures(@Int.result >= @Int.1 && @Int.result <= @Int.0)
  effects(pure)
{
  clamp(@Int.2, @Int.1, @Int.0)
}

public fn fc(@Float64, @Float64, @Float64 -> @Float64)
  requires(@Float64.1 <= @Float64.0)
  ensures(true)
  effects(pure)
{
  float_clamp(@Float64.2, @Float64.1, @Float64.0)
}

public fn df(@Float64 -> @Float64)
  requires(!float_is_nan(@Float64.0) && !float_is_infinite(@Float64.0))
  ensures(true)
  effects(pure)
{
  decimal_to_float(decimal_from_float(@Float64.0))
}
"""


def test_repro_a_callers_premise_proves_the_precondition() -> None:
    verified = pipeline.verify(_PREMISE_SRC, file="precond_premise.vera",
                               reconcile=True)
    assert verified.ok, verified.errors
    pre = sorted((o.fn_name, o.status) for o in verified.obligations
                 if o.kind == "call_pre")
    assert pre == [("cl", "verified"), ("df", "verified"), ("fc", "verified")]
    assert not [d for d in verified.diagnostics
                if d.error_code in ("E541", "W004")]


def test_repro_no_premise_is_refused() -> None:
    """A parameter no premise orders: a counterexample exists, so E501, as
    a user callee's `requires` is (§6.4.2)."""
    verified = pipeline.verify(_PARAM_SRC, file="precond_param.vera")
    pre = sorted((o.fn_name, f"{o.status}/{o.error_code}")
                 for o in verified.obligations if o.kind == "call_pre")
    assert pre == [("cl", "violated/E501"), ("df", "violated/E501"),
                   ("fc", "violated/E501")]


#: The changelog's upgrade note, run: the guards it tells a program to write
#: in place of a reversed interval and a non-finite argument.  (Its
#: `requires` form is `_PREMISE_SRC`'s `cl` and `df`.)  Each verifies with no
#: obligation left to run time, and returns what the old program did.
_UPGRADE_SRC = """\
public fn reversed_gives_hi(@Int, @Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Int.1 > @Int.0 then { @Int.0 } else { clamp(@Int.2, @Int.1, @Int.0) }
}

public fn finite_or_zero(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  if float_is_nan(@Float64.0) || float_is_infinite(@Float64.0) then { 0.0 }
  else { decimal_to_float(decimal_from_float(@Float64.0)) }
}
"""


def test_repro_the_upgrade_notes_guards() -> None:
    verified = pipeline.verify(_UPGRADE_SRC, file="precond_upgrade.vera",
                               reconcile=True)
    assert verified.ok, verified.errors
    assert sorted((o.fn_name, o.status) for o in verified.obligations
                  if o.kind == "call_pre") == [
        ("finite_or_zero", "verified"), ("reversed_gives_hi", "verified")]
    assert not verified.warnings, verified.warnings
    compiled = pipeline.compile(_UPGRADE_SRC, file="precond_upgrade.vera")
    # `clamp(5, 10, 0)` returned `hi`, 0; the guard keeps that value.
    assert pipeline.run(compiled, "reversed_gives_hi", [5, 10, 0]).value == 0
    assert pipeline.run(compiled, "reversed_gives_hi", [5, 0, 3]).value == 3
    assert pipeline.run(compiled, "reversed_gives_hi", [-4, 0, 3]).value == 0
    for f, want in ((math.nan, 0.0), (math.inf, 0.0), (-math.inf, 0.0),
                    (2.5, 2.5)):
        assert pipeline.run(compiled, "finite_or_zero", [f]).value == want, f


_OPAQUE_SRC = """\
public fn cl(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Random>)
{
  let @Int = Random.random_int(0, 10);
  clamp(5, @Int.1, @Int.0)
}

public fn fc(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(<Random>)
{
  let @Float64 = Random.random_float(());
  float_clamp(0.5, @Float64.0, @Float64.1)
}

public fn df(@Unit -> @Float64)
  requires(true)
  ensures(true)
  effects(<Random>)
{
  decimal_to_float(decimal_from_float(Random.random_float(())))
}
"""


def test_repro_an_undecided_call_is_checked_at_run_time_and_reconciled() -> None:
    """Over a value the verifier cannot state the obligation is Tier 3
    (E532), and the check the call holds, or the library function it
    calls, is its runtime half: the join finds each, with neither E541 nor
    W004."""
    verified = pipeline.verify(_OPAQUE_SRC, file="precond_opaque.vera",
                               reconcile=True)
    pre = sorted((o.fn_name, f"{o.status}/{o.error_code}")
                 for o in verified.obligations if o.kind == "call_pre")
    # `cl`'s other record is the `random_int` draw's own clause (#1502).
    assert pre == [("cl", "tier3/E532"), ("cl", "verified/"),
                   ("df", "tier3/E532"),
                   ("fc", "tier3/E532")]
    assert verified.ok, verified.errors
    assert not [d for d in verified.diagnostics
                if d.error_code in ("E541", "W004")]
    compiled = pipeline.compile(_OPAQUE_SRC, file="precond_opaque.vera")
    for fn in ("cl", "fc"):
        assert len(compiled.checks(
            emitter="wasm/calls.py:_domain_contract_trap", function=fn)) == 1, fn
    assert len([c for c in compiled.checks(function="decimal_from_float")
                if "requires" in c.obligations]) == 1


def test_repro_the_model_assumes_no_order() -> None:
    """The direction rule: `float_clamp`'s result is at least `lo` only
    when `lo <= hi`.  A postcondition that needs that is not proved where
    the call does not prove it, refused here (E501) or undecided."""
    src = """\
public fn f(@Float64, @Float64, @Float64 -> @Float64)
  requires(!float_is_nan(@Float64.2) && !float_is_nan(@Float64.1) && !float_is_nan(@Float64.0))
  ensures(@Float64.result >= @Float64.1)
  effects(pure)
{
  float_clamp(@Float64.2, @Float64.1, @Float64.0)
}
"""
    verified = pipeline.verify(src, file="precond_direction.vera")
    by_kind = {o.kind: o.status for o in verified.obligations}
    assert by_kind["call_pre"] == "violated"
    assert by_kind["ensures"] != "verified"
    # With the order a premise, the same postcondition is proved.
    ordered = src.replace("!float_is_nan(@Float64.0))",
                          "!float_is_nan(@Float64.0) && @Float64.1 <= @Float64.0)")
    verified = pipeline.verify(ordered, file="precond_direction.vera")
    assert verified.ok, verified.errors
    assert {o.kind: o.status for o in verified.obligations}["ensures"] == "verified"
