"""#1978: how a `Float64` and a `Decimal` print.

The rules (spec §9.6.11 and §9.7.2):

- `float_to_string(x)` is the shortest decimal that reads back as `x`; of
  the strings of that length that read back, the one nearest `x`, and of two
  equally near the one whose last digit is even.  The digits are placed as
  `json_stringify` places a number's (§9.7.1: positional from `1e-6` up to
  but not including `1e21`, `d.ddde+x` / `d.ddde-x` outside), and a whole
  value written positionally keeps `.0`.  A zero prints `0.0` whatever its
  sign; NaN and the infinities print `nan`, `inf` and `-inf`.  `show` and
  string interpolation of a `Float64`, alone or inside a value, print the
  same text, and so does `vera run --fn` of a function returning one.
- `decimal_to_string` of a zero prints no sign: a negative zero prints as
  the zero of the same exponent does (`-0.0` prints `0.0`).

Before this `float_to_string` printed at most six fractional digits
(`0.0000001` printed `0.0`, `0.1 + 0.2` printed `0.3`), trapped on a finite
value of magnitude `2^63` or more, and the verifier carried an E529
obligation for that trap at every rendering; `vera run --fn` printed
Python's `repr` (`-0.0`, `1e-07`); `decimal_to_string` printed `-0` and
`-0.0`.

The instrument is a matrix over the boundary values (both zeros, the
extremes, the subnormals, the places where the form changes, exact ties
between two shortest strings, NaN and both infinities), both signs, plus a
seeded sample of random bit patterns, by every route a `Float64` is printed
on: `float_to_string`, `show`, interpolation, `show` of an `Option`, and of
a recursive data type (its generated helper) on a parameter at run time;
literals in one program under the native host and under the browser
runtime (Node), the same module bytes; inside a postcondition, checked at
run time; a literal verified and then run (the differential: the verifier
records no obligation, and no run traps); and the command line's printer.
The oracle is written from the definition in exact rational arithmetic
(`fractions.Fraction`): a string is right when it reads back as the value
(it lies inside the value's rounding interval) and no string with fewer
digits does, and its form is the spec's, written here from the rule rather
than from any implementation's `repr`.
"""

from __future__ import annotations

import functools
import json
import math
import random
import re
import shutil
import struct
import subprocess
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import pytest

from tests import pipeline
from tests.codegen_helpers import reached_functions, trapping_instructions
from vera.wasm.float_print import float_text

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/float_print.py",
    "vera/wasm/bignum.py",
    "vera/wasm/calls_strings.py",
    "vera/verifier.py",
    "vera/cli.py",
    "vera/runtime/decimal.py",
    "vera/browser/runtime.mjs",
])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

_MAX = 1.7976931348623157e308
_MIN_NORMAL = 2.2250738585072014e-308
_MIN_SUB = 5e-324


# ---------------------------------------------------------------------------
# The oracle, from the definition
# ---------------------------------------------------------------------------


def _interval(x: float) -> tuple[Fraction, Fraction, bool]:
    """The decimals that read back as positive finite *x*: those strictly
    between the two midpoints to its neighbours, and the midpoints too when
    its significand is even (a reading takes a tie to the even one)."""
    v = Fraction(x)
    below = Fraction(math.nextafter(x, 0.0))
    above_x = math.nextafter(x, math.inf)
    above = (Fraction(above_x) if math.isfinite(above_x)
             else v + (v - below))  # past the largest: a gap like the last
    bits = struct.unpack("<Q", struct.pack("<d", x))[0]
    even = bits & 1 == 0
    return (v + below) / 2, (v + above) / 2, even


def _inside(q: Fraction, low: Fraction, high: Fraction, even: bool) -> bool:
    return (low <= q <= high) if even else (low < q < high)


def _decade(v: Fraction) -> int:
    """The `e` with `10^e <= v < 10^(e+1)`."""
    e = math.floor(math.log10(float(v))) if float(v) > 0 else -324
    while Fraction(10) ** e > v:
        e -= 1
    while Fraction(10) ** (e + 1) <= v:
        e += 1
    return e


def _shortest(x: float) -> tuple[str, int]:
    """The digits (no trailing zero) and the place of the point, `k`, of the
    shortest decimal reading back as positive finite *x*: the value is
    `0.digits * 10^k`.  Searched digit count by digit count, so no string
    with fewer digits reads back."""
    v = Fraction(x)
    low, high, even = _interval(x)
    e = _decade(v)
    for n in range(1, 18):
        found: list[tuple[Fraction, int, int]] = []
        # The decimal point can sit for n digits ending at 10^q with q one
        # of two places either side of the decade (the interval may cross a
        # power of ten).
        for q in range(e - n, e - n + 3):
            scale = Fraction(10) ** q
            m0 = math.floor(v / scale)
            for m in (m0 - 1, m0, m0 + 1, m0 + 2):
                if m <= 0 or len(str(m)) > n:
                    continue
                cand = m * scale
                if _inside(cand, low, high, even):
                    found.append((abs(cand - v), m, q))
        if found:
            best = min(d for d, _, _ in found)
            near = [(m, q) for d, m, q in found if d == best]
            # Two equally near: the even last digit.  Normalise first, so a
            # candidate with a trailing zero is not counted twice.
            norm = set()
            for m, q in near:
                while m % 10 == 0:
                    m //= 10
                    q += 1
                norm.add((m, q))
            if len(norm) > 1:
                norm = {(m, q) for m, q in norm if m % 2 == 0}
            assert len(norm) == 1, (x, norm)
            (m, q), = norm
            digits = str(m)
            return digits, q + len(digits)
    raise AssertionError(f"no decimal of 17 digits reads back as {x!r}")


def oracle(x: float) -> str:
    """`float_to_string(x)`, from the spec's rule."""
    if math.isnan(x):
        return "nan"
    if math.isinf(x):
        return "inf" if x > 0 else "-inf"
    if x == 0.0:
        return "0.0"
    sign = "-" if x < 0 else ""
    digits, k = _shortest(abs(x))
    n = len(digits)
    if n <= k <= 21:
        body = digits + "0" * (k - n) + ".0"
    elif 0 < k <= 21:
        body = digits[:k] + "." + digits[k:]
    elif -6 < k <= 0:
        body = "0." + "0" * -k + digits
    else:
        mantissa = digits if n == 1 else digits[0] + "." + digits[1:]
        exp = k - 1
        body = f"{mantissa}e{'+' if exp >= 0 else '-'}{abs(exp)}"
    return sign + body


def _reads_back(text: str, x: float) -> bool:
    """*text* reads back as *x*: it lies in *x*'s interval."""
    if x == 0.0:
        return text == "0.0"
    if not math.isfinite(x):
        return text == oracle(x)
    low, high, even = _interval(abs(x))
    q = Fraction(text)
    return (q < 0) == (x < 0) and _inside(abs(q), low, high, even)


def _significant(text: str) -> int:
    mantissa = text.lstrip("-").split("e")[0].replace(".", "")
    return len(mantissa.strip("0"))


# ---------------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------------

_BOUNDARY: dict[str, float] = {
    "zero": 0.0,
    "0.1": 0.1,
    "0.1+0.2": 0.1 + 0.2,
    "0.3": 0.3,
    "1/3": 1 / 3,
    "min_subnormal": _MIN_SUB,
    "3*min_subnormal": 3 * _MIN_SUB,
    "max_subnormal": math.nextafter(_MIN_NORMAL, 0.0),
    "min_normal": _MIN_NORMAL,
    "max": _MAX,
    "below_max": math.nextafter(_MAX, 0.0),
    "1e21": 1e21,
    "below_1e21": math.nextafter(1e21, 0.0),
    "1e22": 1e22,
    "1e23": 1e23,
    "1e20": 1e20,
    "1e-7": 1e-7,
    "1e-6": 1e-6,
    "below_1e-6": math.nextafter(1e-6, 0.0),
    "0.0000123": 0.0000123,
    "123456789012345680": 123456789012345680.0,
    "2^53": 2.0 ** 53,
    "2^53+2": 2.0 ** 53 + 2,
    "9007199254740993": 9007199254740993.0,
    "2^63": 2.0 ** 63,
    "below_2^63": math.nextafter(2.0 ** 63, 0.0),
    "2^64": 2.0 ** 64,
    "17_digits": 2.2250738585072014e-308 * 3,
    "100": 100.0,
    "42": 42.0,
    "1e6": 1e6,
    "1.5": 1.5,
    "4.35": 4.35,
    "tie_2^-25": 2.0 ** -25,  # two 17-digit strings equally near
    "tie_2^50+0.25": 2.0 ** 50 + 0.25,
    "2^-1022": 2.0 ** -1022,
    "2^1023": 2.0 ** 1023,
    "1e308": 1e308,
    "1e-323": 1e-323,
    "+inf": math.inf,
    "nan": math.nan,
}

#: Both signs of every boundary value (a NaN has no printed sign).
_FLOATS: dict[str, float] = {
    **_BOUNDARY,
    **{f"-{name}": -x for name, x in _BOUNDARY.items() if name != "nan"},
}


def _sample(count: int, seed: int) -> list[float]:
    """Finite doubles from random bit patterns: every exponent alike."""
    rng = random.Random(seed)
    out: list[float] = []
    while len(out) < count:
        x = struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0]
        if math.isfinite(x):
            out.append(x)
    return out


_SAMPLE = _sample(600, 1978)


def _literal(x: float) -> str:
    """A Vera expression whose value is exactly *x*."""
    if math.isnan(x):
        return "nan()"
    if math.isinf(x):
        return "infinity()" if x > 0 else "0.0 - infinity()"
    if x == 0.0:
        return "(0.0 - 1.0) * 0.0" if math.copysign(1.0, x) < 0 else "0.0"
    if x < 0:
        return f"0.0 - {_literal(-x)}"
    text = format(Decimal(repr(x)), "f")
    if "." not in text:
        text += ".0"
    assert float(text) == x
    return text


class TestTheOracle:
    """The oracle states the definition; checked without the compiler."""

    def test_the_decided_instances(self) -> None:
        assert oracle(0.1 + 0.2) == "0.30000000000000004"
        assert oracle(0.1) == "0.1"
        assert oracle(42.0) == "42.0"
        assert oracle(-0.0) == "0.0"
        assert oracle(1e21) == "1e+21"
        assert oracle(1e-7) == "1e-7"
        assert oracle(1e-6) == "0.000001"
        assert oracle(_MIN_SUB) == "5e-324"
        assert oracle(_MAX) == "1.7976931348623157e+308"
        assert oracle(2.0 ** 63) == "9223372036854776000.0"

    def test_a_tie_takes_the_even_digit(self) -> None:
        assert oracle(2.0 ** -25) == "2.9802322387695312e-8"
        assert oracle(2.0 ** 50 + 0.25) == "1125899906842624.2"

    @pytest.mark.parametrize("x", [*_FLOATS.values(), *_SAMPLE[:200]])
    def test_every_answer_reads_back_and_none_shorter_does(self, x: float) -> None:
        text = oracle(x)
        assert _reads_back(text, x), (x, text)
        if math.isfinite(x) and x != 0.0:
            digits, _ = _shortest(abs(x))
            assert _significant(text) == len(digits)


# ---------------------------------------------------------------------------
# On a parameter, at run time, by each route
# ---------------------------------------------------------------------------

_PARAM_SRC = """\
private data FL {
  Nil,
  Cons(Float64, FL)
}

public fn fs(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  float_to_string(@Float64.0)
}

public fn sh(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  show(@Float64.0)
}

public fn ip(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  "<\\(@Float64.0)>"
}

public fn so(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  show(Some(@Float64.0))
}

public fn sl(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  show(Cons(@Float64.0, Cons(0.0 - @Float64.0, Nil)))
}

public fn post(@Float64 -> @String)
  requires(true)
  ensures(@String.result == float_to_string(@Float64.0))
  effects(pure)
{
  show(@Float64.0)
}
"""

#: Each route's text around the value's.  `sl` renders its first `Cons`
#: inline and the second, holding the negated value, in the data type's
#: generated helper, so the helper's text is checked too.
_ROUTES = {
    "fs": "{}",
    "sh": "{}",
    "ip": "<{}>",
    "so": "Some({})",
    "sl": "Cons({}, Cons({}, Nil))",
    "post": "{}",
}


def _expected(route: str, x: float) -> str:
    return _ROUTES[route].format(oracle(x), oracle(-x))


@functools.cache
def _param_module() -> pipeline.Compiled:
    compiled = pipeline.compile(_PARAM_SRC, file="float_print_param.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


@pytest.mark.parametrize("route", list(_ROUTES))
@pytest.mark.parametrize("name", list(_FLOATS))
def test_a_parameter_by_each_route(name: str, route: str) -> None:
    x = _FLOATS[name]
    ran = pipeline.run(_param_module(), route, [x])
    assert ran.trap is None, (x, route, ran.trap)
    assert ran.value == _expected(route, x), (x, route, ran.value)


# ---------------------------------------------------------------------------
# Literals in one program, under both hosts
# ---------------------------------------------------------------------------

_needs_node = pytest.mark.skipif(NODE is None, reason="Node.js not available")

_ALL = [*_FLOATS.values(), *_SAMPLE]


def _print_program(values: list[float]) -> str:
    lines = [
        "public fn main(@Unit -> @Unit)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(<IO>)",
        "{",
    ]
    lines += [f'  IO.print(string_concat(float_to_string({_literal(x)}), "\\n"));'
              for x in values]
    lines += ["  ()", "}", ""]
    return "\n".join(lines)


@functools.cache
def _print_module() -> pipeline.Compiled:
    compiled = pipeline.compile(_print_program(_ALL), file="float_print_all.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def _node(wasm: Path) -> dict[str, object]:
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False,
    )
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert isinstance(out, dict)
    # The harness exits 0 after a guest trap, with the trap in `error`.
    assert out["error"] is None, out["error"]
    return out


def test_literals_native() -> None:
    ran = pipeline.run(_print_module())
    assert ran.trap is None, ran.trap
    got = ran.stdout.splitlines()
    assert len(got) == len(_ALL)
    wrong = [(x, g, oracle(x)) for x, g in zip(_ALL, got, strict=True)
             if g != oracle(x)]
    assert not wrong, wrong[:10]


@_needs_node
def test_literals_under_the_browser_runtime(tmp_path: Path) -> None:
    wasm = tmp_path / "float_print_all.wasm"
    wasm.write_bytes(_print_module().result.wasm_bytes)
    got = str(_node(wasm)["stdout"]).splitlines()
    assert got == [oracle(x) for x in _ALL]


# ---------------------------------------------------------------------------
# Verified, then run: the differential
# ---------------------------------------------------------------------------


def _literal_program(x: float) -> str:
    """The rendering of a literal compared with the oracle's text, under a
    postcondition that the comparison holds: the verifier cannot state the
    text, so the postcondition is checked at run time (a `@Bool` result,
    where one over a `@String` result is not lowered)."""
    return (
        "public fn f(@Unit -> @Bool)\n"
        "  requires(true)\n"
        "  ensures(@Bool.result)\n"
        "  effects(pure)\n"
        "{\n"
        f'  float_to_string({_literal(x)}) == "{oracle(x)}"\n'
        "}\n"
    )


def _verify_and_run(x: float) -> None:
    """The verifier records no obligation a rendering could fail (it is
    total: no E529, no Tier 3 domain over a trap), and leaves nothing
    unguarded; the run returns, its postcondition holding, so the text is
    the oracle's."""
    src = _literal_program(x)
    verified = pipeline.verify(src, file="float_literal.vera", reconcile=True)
    assert verified.ok, [d.description for d in verified.errors]
    kinds = [(o.kind, o.status) for o in verified.obligations]
    assert not [k for k in kinds if k[0] == "float_to_int_domain"], kinds
    assert not [k for k in kinds if k[1] in ("violated", "tier3_unguarded")], kinds
    ran = pipeline.run(src, "f", file="float_literal.vera")
    assert ran.trap is None, (x, ran.trap)
    assert ran.value in (True, 1), (x, ran.value)


@pytest.mark.parametrize("name", list(_FLOATS))
def test_a_literal_verified_then_run(name: str) -> None:
    _verify_and_run(_FLOATS[name])


# ---------------------------------------------------------------------------
# The command line's printer
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("x", [*_FLOATS.values(), *_SAMPLE])
def test_the_command_line_text_is_the_rule(x: float) -> None:
    assert float_text(x) == oracle(x)


_ID_SRC = """\
public fn id(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Float64.0
}
"""


def _cli_value(x: float, tmp_path: Path, as_json: bool = False) -> str:
    """What ``vera run [--json] id.vera --fn id -- <x>`` prints, for the
    argument written as Python's ``repr`` of *x*."""
    path = tmp_path / "id.vera"
    path.write_text(_ID_SRC, encoding="utf-8")
    flags = ["--json"] if as_json else []
    result = pipeline.cli("run", *flags, path, "--fn", "id", "--", repr(x))
    assert result.returncode == 0, result.stderr
    return result.stdout


# ---------------------------------------------------------------------------
# Decimal: a zero prints without a sign
# ---------------------------------------------------------------------------


def _zero_text(exponent: int) -> str:
    """A zero of *exponent*, as the to-scientific-string rule writes a
    `Decimal` (spec §9.7.2): positional where the exponent is at most 0 and
    at least -6, otherwise `0E` and the signed exponent.  No sign."""
    if exponent == 0:
        return "0"
    if -6 <= exponent < 0:
        return "0." + "0" * -exponent
    return f"0E{'+' if exponent > 0 else '-'}{abs(exponent)}"


#: (an expression making a `Decimal` zero, its exponent).
_DECIMAL_ZEROS: list[tuple[str, int]] = [
    *[(f'd("{sign}{text}")', exp)
      for sign in ("", "-")
      for text, exp in (("0", 0), ("0.0", -1), ("0.000", -3), ("0.000000", -6),
                        ("0.0000000", -7), ("0E+3", 3), ("0E-7", -7),
                        ("0E-12", -12), ("0E+12", 12))],
    ('decimal_mul(decimal_from_int(0 - 1), decimal_from_int(0))', 0),
    ('decimal_mul(d("-1.5"), d("0.00"))', -3),
    ('decimal_neg(decimal_from_int(0))', 0),
    ('decimal_neg(d("0.00"))', -2),
    ("decimal_from_float((0.0 - 1.0) * 0.0)", -1),
    ("decimal_from_float(0.0)", -1),
    ('decimal_round(d("-0.4"), 0)', 0),
    ('decimal_round(d("-0.04"), 1)', -1),
    ('decimal_round(d("-4"), 0 - 1)', 0),
    ('decimal_sub(d("-0"), d("0"))', 0),
    ('decimal_add(d("-0"), d("-0.0"))', -1),
]


def _decimal_program(cells: list[tuple[str, int]]) -> str:
    lines = [
        "private fn d(@String -> @Decimal)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(pure)",
        "{",
        "  option_unwrap_or(decimal_from_string(@String.0), decimal_from_int(7))",
        "}",
        "",
        "public fn main(@Unit -> @Unit)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(<IO>)",
        "{",
    ]
    lines += [f'  IO.print(string_concat(decimal_to_string({expr}), "\\n"));'
              for expr, _ in cells]
    lines += ["  ()", "}", ""]
    return "\n".join(lines)


@functools.cache
def _decimal_module() -> pipeline.Compiled:
    compiled = pipeline.compile(_decimal_program(_DECIMAL_ZEROS), file="dz.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


@functools.cache
def _decimal_native() -> tuple[str, ...]:
    ran = pipeline.run(_decimal_module())
    assert ran.trap is None, ran.trap
    return tuple(ran.stdout.splitlines())


@pytest.mark.parametrize("index", range(len(_DECIMAL_ZEROS)),
                         ids=[e for e, _ in _DECIMAL_ZEROS])
def test_a_decimal_zero_native(index: int) -> None:
    out = _decimal_native()
    assert len(out) == len(_DECIMAL_ZEROS)
    expr, exponent = _DECIMAL_ZEROS[index]
    assert out[index] == _zero_text(exponent), (expr, out[index])


@_needs_node
def test_a_decimal_zero_under_the_browser_runtime(tmp_path: Path) -> None:
    wasm = tmp_path / "dz.wasm"
    wasm.write_bytes(_decimal_module().result.wasm_bytes)
    got = str(_node(wasm)["stdout"]).splitlines()
    assert got == [_zero_text(e) for _, e in _DECIMAL_ZEROS]


# ---------------------------------------------------------------------------
# The reported instances, and the edge cells the verifier decides
# ---------------------------------------------------------------------------


def _fs(x: float) -> str:
    ran = pipeline.run(_param_module(), "fs", [x])
    assert ran.trap is None, (x, ran.trap)
    assert isinstance(ran.value, str)
    return ran.value


def test_repro_a_small_value_does_not_print_as_zero() -> None:
    assert _fs(0.0000001) == "1e-7"


def test_repro_the_shortest_string_that_reads_back() -> None:
    assert _fs(0.1 + 0.2) == "0.30000000000000004"
    assert _fs(0.1) == "0.1"
    assert _fs(0.3) == "0.3"
    assert _fs(42.0) == "42.0"


def test_repro_a_zero_prints_without_a_sign() -> None:
    assert _fs(-0.0) == "0.0"
    assert _fs(0.0) == "0.0"


def test_repro_a_value_past_2_to_the_63_prints() -> None:
    """It trapped (`float_conversion`): the integer part was taken with
    `i64.trunc_f64_s`."""
    assert _fs(2.0 ** 63) == "9223372036854776000.0"
    assert _fs(-1e20) == "-100000000000000000000.0"
    assert _fs(_MAX) == "1.7976931348623157e+308"


def test_repro_the_extremes_and_the_non_finite() -> None:
    assert _fs(_MIN_SUB) == "5e-324"
    assert _fs(-_MIN_SUB) == "-5e-324"
    assert _fs(_MIN_NORMAL) == "2.2250738585072014e-308"
    assert _fs(math.nan) == "nan"
    assert _fs(math.inf) == "inf"
    assert _fs(-math.inf) == "-inf"


def test_repro_where_the_form_changes() -> None:
    assert _fs(1e21) == "1e+21"
    assert _fs(math.nextafter(1e21, 0.0)) == "999999999999999900000.0"
    assert _fs(1e-6) == "0.000001"
    assert _fs(math.nextafter(1e-6, 0.0)) == "9.999999999999997e-7"


def test_repro_a_tie_takes_the_even_digit() -> None:
    assert _fs(2.0 ** -25) == "2.9802322387695312e-8"


def test_repro_no_rendering_carries_an_obligation() -> None:
    """`float_to_string(1e19)` was an E529 error, `show` and interpolation
    of a parameter Tier 3 obligations over a trap: the verifier states no
    domain for a rendering now, at either edge or past them."""
    for x in (2.0 ** 63, -(2.0 ** 63), _MAX, -_MAX, 0.0, -0.0, _MIN_SUB,
              math.nan, math.inf, -math.inf):
        _verify_and_run(x)
    verified = pipeline.verify(_PARAM_SRC, file="float_print_param.vera",
                               reconcile=True)
    assert verified.ok, [d.description for d in verified.errors]
    assert not [o for o in verified.obligations
                if o.kind == "float_to_int_domain"]


def test_repro_the_module_has_no_rendering_trap() -> None:
    """No instruction of the rendering can trap: no truncation, no division,
    no `unreachable`, in every function it reaches, the big-number routines
    included; and it reaches the allocator once, for the text it returns
    (its working memory is the data segment's, #2016)."""
    reached = reached_functions(_param_module().result.wat, "$vera_float_to_string")
    for name in ("$vera_float_to_string", "$vera_ftoa_write", "$vera_ftoa_put",
                 "$vera_bn_set", "$vera_bn_shl", "$vera_bn_mul",
                 "$vera_bn_mul_pow10", "$vera_bn_sub", "$vera_bn_cmp", "$alloc"):
        assert name in reached, (name, sorted(reached))
    for name, body in reached.items():
        assert not trapping_instructions(body), (name, trapping_instructions(body))
    calls = [(name, callee) for name, body in reached.items()
             for callee in re.findall(r"call (\$[\w.]+)", body)
             if callee == "$alloc"]
    assert calls == [("$vera_float_to_string", "$alloc")], calls


def test_repro_the_command_line_text_of_the_edge_values() -> None:
    """The command line's printer on the cells a sampled run of the
    parametrised route can leave out: the non-finite values, both zeros,
    the two forms' edges."""
    assert [float_text(x) for x in
            (math.inf, -math.inf, math.nan, 0.0, -0.0, 42.0, 1e-7, 1e21)] == [
        "inf", "-inf", "nan", "0.0", "0.0", "42.0", "1e-7", "1e+21"]


def test_repro_the_command_line_prints_a_negative_zero_result_as_zero(
    tmp_path: Path,
) -> None:
    assert _cli_value(-0.0, tmp_path) == "0.0\n"
    assert _cli_value(1e-7, tmp_path) == "1e-7\n"
    assert _cli_value(0.1 + 0.2, tmp_path) == "0.30000000000000004\n"
    assert _cli_value(1e16, tmp_path) == "10000000000000000.0\n"
    envelope = json.loads(_cli_value(-0.0, tmp_path, as_json=True))
    assert envelope["value"] == 0.0
    assert math.copysign(1.0, envelope["value"]) == 1.0


def test_repro_a_negative_decimal_zero_prints_without_a_sign() -> None:
    cells = [('d("-0")', 0), ('d("-0.0")', -1),
             ('decimal_mul(decimal_from_int(0 - 1), decimal_from_int(0))', 0),
             ("decimal_from_float((0.0 - 1.0) * 0.0)", -1),
             ('decimal_round(d("-0.4"), 0)', 0)]
    ran = pipeline.run(pipeline.compile(_decimal_program(cells), file="r.vera"))
    assert ran.stdout.splitlines() == ["0", "0.0", "0", "0.0", "0"]


@_needs_node
def test_repro_a_negative_decimal_zero_prints_without_a_sign_browser(
    tmp_path: Path,
) -> None:
    cells = [('d("-0")', 0), ('d("-0.0")', -1)]
    compiled = pipeline.compile(_decimal_program(cells), file="r.vera")
    wasm = tmp_path / "r.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    assert str(_node(wasm)["stdout"]).splitlines() == ["0", "0.0"]


def test_repro_a_negative_decimal_zero_keeps_its_sign_as_a_value() -> None:
    """Only the text drops the sign: the value read back as a `Float64` is
    still `-0.0`, which divides to `-inf`."""
    src = _decimal_program([]).replace(
        "  ()\n}",
        '  IO.print(float_to_string(1.0 / decimal_to_float(d("-0"))));\n  ()\n}')
    ran = pipeline.run(pipeline.compile(src, file="r.vera"))
    assert ran.stdout == "-inf"


def test_repro_a_negative_decimal_keeps_its_sign_on_both_hosts(
    tmp_path: Path,
) -> None:
    """Only a zero loses its `-`: a negative value whose digits start with
    `0` keeps it, on either host (the browser host tests the stored text
    for a negative zero without reading its coefficient as a number)."""
    cells = [('d("-0.001")', 0), ('d("-1E+3")', 0), ('d("-0.0000001")', 0),
             ('d("-0E+3")', 0), ('d("-0.000")', 0)]
    want = ["-0.001", "-1E+3", "-1E-7", "0E+3", "0.000"]
    compiled = pipeline.compile(_decimal_program(cells), file="r.vera")
    assert pipeline.run(compiled).stdout.splitlines() == want
    if NODE is None:
        return
    wasm = tmp_path / "r.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    assert str(_node(wasm)["stdout"]).splitlines() == want


# ---------------------------------------------------------------------------
# The upgrade note's recipes for six places
# ---------------------------------------------------------------------------

_SIX_PLACES_SRC = """\
public fn at_most(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  float_to_string(int_to_float(round(@Float64.0 * 1000000.0)) / 1000000.0)
}

public fn exactly(@Float64 -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  decimal_to_string(decimal_round(decimal_from_float(@Float64.0), 6))
}
"""


def test_repro_the_upgrade_notes_six_place_recipes() -> None:
    """The changelog's recipes, run: `format_au`'s rounding prints at most
    six places, trailing zeros trimmed; a rounded `Decimal` prints exactly
    six, its scale kept.  A value rounding up across the point, a negative
    one and one rounding to a zero (whose sign is not printed)."""
    compiled = pipeline.compile(_SIX_PLACES_SRC, file="six.vera")
    assert compiled.ok, compiled.diagnostics
    cells = {
        1.5: ("1.5", "1.500000"),
        0.000001: ("0.000001", "0.000001"),
        -2.5: ("-2.5", "-2.500000"),
        0.9999996: ("1.0", "1.000000"),
        -0.0000004: ("0.0", "0.000000"),
        1.2345675: ("1.234568", "1.234568"),
    }
    for x, (at_most, exactly) in cells.items():
        assert pipeline.run(compiled, "at_most", [x]).value == at_most, x
        assert pipeline.run(compiled, "exactly", [x]).value == exactly, x
    # The exactly-six recipe holds below 1e22; from there the result would
    # hold more than 28 digits and is the value unrounded (spec §9.7.2).
    assert pipeline.run(compiled, "exactly", [9.9e21]).value == (
        "9900000000000000000000.000000")
    assert pipeline.run(compiled, "exactly", [1e22]).value == "1E+22"


# ---------------------------------------------------------------------------
# Reading back what is printed (#1869)
# ---------------------------------------------------------------------------

_READ_BACK_SRC = """\
public fn read_back(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_float64(float_to_string(@Float64.0)) {
    Ok(@Float64) -> if @Float64.0 == @Float64.1 then { 0 } else { 1 },
    Err(@String) -> 2
  }
}
"""


@functools.cache
def _read_back_module() -> pipeline.Compiled:
    compiled = pipeline.compile(_READ_BACK_SRC, file="read_back.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def _read_back(x: float) -> int:
    """0 where `parse_float64(float_to_string(x)) == x`, 1 where it reads
    back as another value, 2 where it is an `Err`."""
    ran = pipeline.run(_read_back_module(), "read_back", [x])
    assert ran.trap is None, (x, ran.trap)
    assert isinstance(ran.value, int)
    return ran.value


def test_repro_what_reads_back_today() -> None:
    """The decided instances that `parse_float64` reads back now."""
    for x in (0.1, 0.1 + 0.2, 42.0, 2.0 ** 53, -2.5, 1e-6):
        assert _read_back(x) == 0, x


def test_repro_a_long_positional_decimal_reads_back() -> None:
    """`2^60 + 512` prints `1152921504606847500.0`, whose nearest `Float64`
    is `2^60 + 512` (the oracle's interval holds it), and reads back as
    it: `parse_float64` rounds the decimal once (#1869), where it rounded at
    each digit and read a value above it."""
    x = 2.0 ** 60 + 512
    assert oracle(x) == "1152921504606847500.0"
    assert _reads_back("1152921504606847500.0", x)
    assert _read_back(x) == 0


def test_repro_an_exponent_form_reads_back() -> None:
    """`parse_float64` reads the exponent form `float_to_string` writes
    below `1e-6` and from `1e21` (#1869), which it refused."""
    assert oracle(1e-7) == "1e-7"
    assert _read_back(1e-7) == 0


# ---------------------------------------------------------------------------
# The longest text, which the printer's reserved region holds (#2016)
# ---------------------------------------------------------------------------


def _with_seventeen_digits(near: float) -> float:
    """The first value from *near* up whose shortest digits number 17."""
    x = near
    while len(_shortest(x)[0]) != 17:
        x = math.nextafter(x, math.inf)
    return x


#: Each notation's longest case: a whole value at the last place written
#: without an exponent (`k` 21, whatever its digits), 17 digits with the
#: point among them, 17 digits after the most leading zeros (`k` -5), and
#: 17 digits in the exponent form at both ends of the range, with an
#: exponent of two and of three digits.
_LONGEST_CASES = {
    "whole_k21": _with_seventeen_digits(1.2345678901234567e20),
    "point_inside": _with_seventeen_digits(1234567890123456.7),
    "leading_zeros_k-5": _with_seventeen_digits(1.2345678901234567e-6),
    "exponent_k-6": _with_seventeen_digits(1.2345678901234567e-7),
    "exponent_k22": _with_seventeen_digits(1.2345678901234567e21),
    "exponent_e+308": _MAX,
    "exponent_e-308": _MIN_NORMAL,
    "exponent_e-100": _with_seventeen_digits(1.2345678901234567e-100),
}


def test_the_longest_text_fits_the_reserved_text_region() -> None:
    """Over every notation at 17 digits and both signs, the longest text
    `float_to_string` writes is `LONGEST_TEXT` bytes, and the region the
    printer writes its text in (`TEXT_BYTES`) holds it: so a smaller
    region than the longest text fails here, not in a program."""
    from vera.wasm.float_print import LONGEST_TEXT, TEXT_BYTES

    lengths = {}
    for name, x in _LONGEST_CASES.items():
        assert len(_shortest(x)[0]) == 17 and math.isfinite(x), name
        for sign in (1.0, -1.0):
            text = _fs(sign * x)
            assert text == oracle(sign * x), (name, text)
            lengths[text] = len(text.encode("utf-8"))
    assert max(lengths.values()) == LONGEST_TEXT, lengths
    assert lengths[oracle(-_LONGEST_CASES["leading_zeros_k-5"])] == LONGEST_TEXT
    assert LONGEST_TEXT <= TEXT_BYTES
