"""#1978: `round` and `decimal_round` take a tie away from zero.

The rule (spec §9.6.9 and §9.7.2): `round(x)` is the integer nearest to
`x`, and a value exactly halfway between two integers goes away from zero,
so `round(2.5)` is 3 and `round(-2.5)` is -3.  `decimal_round(d, n)` is the
multiple of `10^-n` nearest to `d`, a tie away from zero, for every `n`
including a negative one (`decimal_round(15, -1)` is 20).  Before this the
`Float64` `round` lowered to `f64.nearest` (ties to even), the verifier's
model of it was Python's `round` (ties to even), and `decimal_round`
quantized in the host's default context (ties to even, and a negative
`places` rounded to a unit, not to that power of ten).

The instrument is the matrix over the boundary inputs of each operation,
by every route the operation runs on, against an oracle written from the
definition in exact rational arithmetic (`fractions.Fraction`), never the
implementation under test and never Python's `round`:

- `round`, a `Float64` parameter, run natively: one compiled module, every
  value in `_FLOATS` handed to it;
- `round` of a literal, verified and run: the verifier decides the E529
  domain obligation of a constant argument, so its verdict is set beside
  the run's (the differential), and the run's value beside the oracle;
- `round` inside a postcondition, checked at run time;
- `round` under the browser runtime (Node), the same module bytes;
- `decimal_round`, under both hosts, over ties, near-ties, negative
  places, results past 28 digits and extreme places.

The verifier states nothing about `round`'s value (a postcondition over it
is Tier 3, checked at run time), only its domain, and the domain verdict
cannot move with the tie rule: every `Float64` at or beyond `2^52` in
magnitude is already an integer.  The differential still runs over the
whole matrix, so a model that drifted from the lowering would show.
"""

from __future__ import annotations

import functools
import json
import math
import shutil
import struct
import subprocess
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/calls_math.py",
    "vera/verifier.py",
    "vera/runtime/decimal.py",
    "vera/browser/runtime.mjs",
])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

_INT_LOW = -(2 ** 63)
_INT_HIGH = 2 ** 63  # exclusive
_HALF = Fraction(1, 2)


# ---------------------------------------------------------------------------
# The oracles, from the definitions
# ---------------------------------------------------------------------------


def _away(q: Fraction) -> int:
    """The integer nearest to *q*, a tie away from zero, exactly."""
    n = math.floor(abs(q) + _HALF)
    return n if q >= 0 else -n


def round_oracle(x: float) -> int | None:
    """`round(x)`, or None where it traps (`float_conversion`)."""
    if math.isnan(x) or math.isinf(x):
        return None
    r = _away(Fraction(x))
    return r if _INT_LOW <= r < _INT_HIGH else None


def _lead(value: Fraction) -> int:
    """The place of a nonzero *value*'s first nonzero digit: the `p` with
    `10^p <= |value| < 10^(p+1)`."""
    v = abs(value)
    p = int((v.numerator.bit_length() - v.denominator.bit_length()) * math.log10(2))
    while Fraction(10) ** p > v:
        p -= 1
    while Fraction(10) ** (p + 1) <= v:
        p += 1
    return p


def decimal_round_oracle(text: str, places: int) -> Fraction:
    """The value `decimal_round(text, places)` must hold.

    A *places* an `Int` holds can be far past any power worth building, so
    two facts of the definition come first: a value with exponent `e` is
    already a multiple of `10^-places` when `places >= -e`, and a value
    below a tenth of the unit `10^-places` is below half of it, so 0."""
    value = Fraction(Decimal(text))
    exponent = Decimal(text).as_tuple().exponent
    assert isinstance(exponent, int)
    if places >= -exponent:
        return value
    if value == 0 or -places > _lead(value) + 1:
        return Fraction(0)
    unit = Fraction(10) ** -places
    return _away(value / unit) * unit


def decimal_round_exponent(text: str, places: int) -> int:
    """The exponent the spec gives `decimal_round(text, places)`: `-places`
    (0 for a negative *places*) where the result written with that many
    places takes at most 28 digits, counted from its first nonzero digit
    (from the units digit for a zero); otherwise the exponent it has, the
    operand's, or `-places` where that is larger (where it rounded)."""
    value = decimal_round_oracle(text, places)
    scale = max(places, 0)
    written = 1 + scale if value == 0 else _lead(value) + scale + 1
    if written <= 28:
        return -scale
    exponent = Decimal(text).as_tuple().exponent
    assert isinstance(exponent, int)
    return max(exponent, -places)


def _text_value(text: str) -> Fraction:
    return Fraction(Decimal(text))


def _text_exponent(text: str) -> int:
    """The exponent a printed Decimal holds (`1.500` is -3, `1E-8` is -8,
    `0E-8` is -8, `20` is 0, `1E+30` is 30): its printed form is the
    general Decimal one, which writes an exponent for a small or a large
    value; what `decimal_round` fixes is the value and the exponent."""
    exponent = Decimal(text).as_tuple().exponent
    assert isinstance(exponent, int)
    return exponent


# ---------------------------------------------------------------------------
# The Float64 matrix
# ---------------------------------------------------------------------------

_MAX = 1.7976931348623157e308
_BELOW_HALF = 0.49999999999999994  # the largest double below 0.5

_FLOATS: dict[str, float] = {
    **{f"{k / 2:+}": k / 2 for k in range(-9, 10, 2)},  # every half, -4.5..4.5
    "+0": 0.0,
    "-0": -0.0,
    "below_half": _BELOW_HALF,
    "-below_half": -_BELOW_HALF,
    "above_half": 0.5000000000000001,
    "-above_half": -0.5000000000000001,
    "below_1.5": 1.4999999999999998,
    "above_2.5": 2.5000000000000004,
    "0.25": 0.25,
    "-0.75": -0.75,
    "3.7": 3.7,
    "-3.7": -3.7,
    "2^52-1.5": 2.0 ** 52 - 1.5,
    "2^52-0.5": 2.0 ** 52 - 0.5,
    "-(2^52-0.5)": -(2.0 ** 52 - 0.5),
    "-(2^52-1.5)": -(2.0 ** 52 - 1.5),
    "2^52+1": 2.0 ** 52 + 1,
    "-(2^52+1)": -(2.0 ** 52 + 1),
    "2^53": 2.0 ** 53,
    "-2^53": -(2.0 ** 53),
    "2^53+2": 2.0 ** 53 + 2,
    "below_2^63": 2.0 ** 63 - 1024,
    "-2^63": -(2.0 ** 63),
    "2^63": 2.0 ** 63,
    "below_-2^63": -(2.0 ** 63) - 2048,
    "min_subnormal": 5e-324,
    "-min_subnormal": -5e-324,
    "min_normal": 2.2250738585072014e-308,
    "max": _MAX,
    "-max": -_MAX,
    "+inf": math.inf,
    "-inf": -math.inf,
    "nan": math.nan,
}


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


def _same_bits(a: float, b: float) -> bool:
    return struct.pack("<d", a) == struct.pack("<d", b)


class TestTheOracle:
    """The oracle states the definition: a check on it that does not run
    the compiler, so a wrong oracle cannot hide behind a wrong lowering."""

    def test_the_reported_values(self) -> None:
        assert [round_oracle(v) for v in (0.5, 2.5, -2.5, -0.5)] == [1, 3, -3, -1]

    def test_a_near_tie_does_not_move(self) -> None:
        assert round_oracle(_BELOW_HALF) == 0
        assert round_oracle(-_BELOW_HALF) == 0

    def test_the_decimal_shortcuts_are_the_definition(self) -> None:
        """The two shortcuts `decimal_round_oracle` takes for a far
        `places` give what the definition gives, where it can be built."""
        for text in ("0", "1", "-1.5", "1E-40", "9.5", "1234.4", "0.00000001"):
            for places in range(-60, 61):
                unit = Fraction(10) ** -places
                direct = _away(Fraction(Decimal(text)) / unit) * unit
                assert decimal_round_oracle(text, places) == direct, (text, places)

    def test_the_decimal_exponents(self) -> None:
        assert decimal_round_exponent("1.5", 3) == -3
        assert decimal_round_exponent("0.00000001", 8) == -8
        assert decimal_round_exponent("1250", -2) == 0
        assert decimal_round_exponent("1E+30", 2) == 30
        assert decimal_round_exponent("0", 27) == -27
        assert decimal_round_exponent("0", 28) == 0
        assert decimal_round_exponent("0", _INT_HIGH - 1) == 0
        assert decimal_round_exponent("0.0", _INT_HIGH - 1) == -1
        assert decimal_round_exponent("1E-40", 30) == -30
        assert decimal_round_exponent("1", _INT_LOW) == 0

    def test_the_literals_are_the_values(self) -> None:
        for name, x in _FLOATS.items():
            if not (math.isnan(x) or math.isinf(x) or x == 0.0):
                text = _literal(abs(x))
                assert _same_bits(float(text), abs(x)), name


# --- by a parameter, run natively -------------------------------------------

_PARAM_SRC = """\
public fn r(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  round(@Float64.0)
}

public fn c(@Float64, @Int -> @Int)
  requires(true)
  ensures(@Int.result == round(@Float64.0))
  effects(pure)
{
  @Int.0
}
"""


@functools.cache
def _param_module() -> pipeline.Compiled:
    compiled = pipeline.compile(_PARAM_SRC, file="round_param.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def _assert_ran(ran: pipeline.Ran, expected: int | None, x: float) -> None:
    if expected is None:
        assert ran.trap is not None, (x, ran.value)
        assert ran.trap.kind == "float_conversion", (x, ran.trap.kind)
    else:
        assert ran.trap is None, (x, ran.trap)
        assert ran.value == expected, (x, ran.value, expected)


@pytest.mark.parametrize("name", list(_FLOATS))
def test_round_of_a_parameter(name: str) -> None:
    x = _FLOATS[name]
    _assert_ran(pipeline.run(_param_module(), "r", [x]), round_oracle(x), x)


@pytest.mark.parametrize("name", list(_FLOATS))
def test_round_inside_a_postcondition(name: str) -> None:
    """The postcondition's `round` is checked at run time: it agrees with
    the oracle's value exactly where the call returns it."""
    x = _FLOATS[name]
    expected = round_oracle(x)
    ran = pipeline.run(_param_module(), "c", [x, 0 if expected is None else expected])
    _assert_ran(ran, expected, x)


# --- of a literal: verified, then run (the differential) -------------------


def _literal_program(x: float) -> str:
    return (
        "public fn f(@Unit -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        f"  round({_literal(x)})\n"
        "}\n"
    )


@pytest.mark.parametrize("name", list(_FLOATS))
def test_round_of_a_literal_verifier_against_run(name: str) -> None:
    x = _FLOATS[name]
    expected = round_oracle(x)
    src = _literal_program(x)
    verified = pipeline.verify(src, file="round_literal.vera")
    domain = [o for o in verified.obligations if o.kind == "float_to_int_domain"]
    assert len(domain) == 1, [(o.kind, o.status) for o in verified.obligations]
    # A constant argument is decided: verified where it converts, an E529
    # error where it traps.  Never left to run time.
    assert domain[0].status == ("verified" if expected is not None else "violated"), (
        x, domain[0].status)
    ran = pipeline.run(src, "f", file="round_literal.vera")
    _assert_ran(ran, expected, x)
    assert (domain[0].status == "violated") == (ran.trap is not None)


# --- under the browser runtime ----------------------------------------------

_needs_node = pytest.mark.skipif(NODE is None, reason="Node.js not available")


def _node(wasm: Path) -> dict[str, object]:
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=60, check=False,
    )
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert isinstance(out, dict)
    return out


def _node_ran(wasm: Path) -> str:
    """The run's stdout under the browser runtime, which must end with no
    error: a trap partway would leave the lines printed before it, which a
    comparison of a prefix could read as the whole run."""
    out = _node(wasm)
    assert out.get("error") is None, out.get("error")
    return str(out["stdout"])


def _browser_program(values: list[float]) -> str:
    lines = [
        "public fn r(@Float64 -> @Int)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(pure)",
        "{",
        "  round(@Float64.0)",
        "}",
        "",
        "public fn main(@Unit -> @Unit)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(<IO>)",
        "{",
    ]
    lines += [f'  IO.print(string_concat(int_to_string(r({_literal(x)})), "\\n"));'
              for x in values]
    lines += ["  ()", "}", ""]
    return "\n".join(lines)


@functools.cache
def _browser_outputs(tmp: Path) -> tuple[list[str], list[str]]:
    """The converting cells in one program, run under both runtimes."""
    values = [x for x in _FLOATS.values() if round_oracle(x) is not None]
    compiled = pipeline.compile(_browser_program(values), file="round_browser.vera")
    assert compiled.ok, compiled.diagnostics
    wasm = tmp / "round_browser.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    native = pipeline.run(compiled).stdout.splitlines()
    browser = _node_ran(wasm).splitlines()
    return native, browser


@_needs_node
def test_round_under_the_browser_runtime(tmp_path_factory: pytest.TempPathFactory) -> None:
    native, browser = _browser_outputs(tmp_path_factory.mktemp("round_browser"))
    values = [x for x in _FLOATS.values() if round_oracle(x) is not None]
    expected = [str(round_oracle(x)) for x in values]
    assert native == expected
    assert browser == expected


@_needs_node
@pytest.mark.parametrize("name", [n for n, x in _FLOATS.items() if round_oracle(x) is None])
def test_round_traps_under_the_browser_runtime(name: str, tmp_path: Path) -> None:
    x = _FLOATS[name]
    src = (
        "public fn main(@Unit -> @Unit)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(<IO>)\n"
        "{\n"
        f"  IO.print(int_to_string(round({_literal(x)})))\n"
        "}\n"
    )
    compiled = pipeline.compile(src, file="round_trap.vera")
    assert compiled.ok, compiled.diagnostics
    wasm = tmp_path / "round_trap.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    out = _node(wasm)
    assert out.get("error"), out
    assert out.get("stdout") == ""


# ---------------------------------------------------------------------------
# The Decimal matrix
# ---------------------------------------------------------------------------

#: (operand text, places).  Ties at every sign and scale, the values either
#: side of a tie, negative places, results that need more than 28 digits,
#: and places far past any exponent.
_DECIMALS: list[tuple[str, int]] = [
    ("2.5", 0), ("-2.5", 0), ("0.5", 0), ("-0.5", 0), ("1.5", 0), ("-1.5", 0),
    ("3.5", 0), ("4.5", 0), ("-4.5", 0),
    ("0.125", 2), ("-0.125", 2), ("2.675", 2), ("0.135", 2),
    ("9.995", 2), ("-9.995", 2), ("1.5", 3), ("1.5", 26), ("1.5", 40),
    ("0.4999999999999999999999999999999", 0),
    ("0.5000000000000000000000000000001", 0),
    ("-0.4999999999999999999999999999999", 0),
    ("15", -1), ("25", -1), ("-25", -1), ("35", -1), ("5", -1), ("4.9999", -1),
    ("1250", -2), ("-1250", -2), ("1249.999", -2), ("123.456", -1),
    ("20.0", -1), ("0.05", -1), ("5", 0), ("-0.4", 0), ("0", 2), ("0", -3),
    ("1234567890123456789012345678901234.5", 0),
    ("-1234567890123456789012345678901234.5", 0),
    ("1E+30", 2), ("1E+30", -2), ("5", -28), ("5E+30", -31),
    ("52746E+25", -31), ("986480576275650962365099E-24", -37),
    ("1", -999999), ("1", -2000000), ("5E+999998", -999999),
    # A result whose printed form takes an exponent: the general Decimal
    # form, the one `decimal_from_string("0.00000001")` prints too.
    ("0.00000001", 8), ("0.000000014", 8), ("-0.000000015", 8),
    ("0.00000000", 8), ("1234.4", -2),
    # Every `places` an `Int` holds: its extremes, the doubles' 2^53 edge,
    # the host library's exponent floor, and the 28-digit edge, for zeros,
    # results that round to zero, and values that do not move.
    *[(text, places)
      for text in ("0", "-0", "0.0", "1", "-1.5", "1E-40", "9.5")
      for places in (_INT_HIGH - 1, _INT_HIGH - 2, _INT_LOW, _INT_LOW + 1,
                     2 ** 53 + 1, -(2 ** 53 + 1), 1999999999999999998,
                     -1999999999999999998, 26, 27, 28, 29, -27, -28)],
]


def _decimal_program(cells: list[tuple[str, int]]) -> str:
    lines = [
        "private fn d(@String -> @Decimal)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(pure)",
        "{",
        "  option_unwrap_or(decimal_from_string(@String.0), decimal_from_int(0))",
        "}",
        "",
        "public fn main(@Unit -> @Unit)",
        "  requires(true)",
        "  ensures(true)",
        "  effects(<IO>)",
        "{",
    ]
    for text, places in cells:
        if places >= 0:
            n = str(places)
        elif places == _INT_LOW:
            n = f"0 - {_INT_HIGH - 1} - 1"  # 2^63 is no Int literal
        else:
            n = f"0 - {-places}"
        lines.append(
            f'  IO.print(string_concat(decimal_to_string(decimal_round(d("{text}"), {n})), "\\n"));')
    lines += ["  ()", "}", ""]
    return "\n".join(lines)


@functools.cache
def _decimal_outputs(tmp: Path, browser: bool) -> list[str]:
    compiled = pipeline.compile(_decimal_program(_DECIMALS), file="decimal_round.vera")
    assert compiled.ok, compiled.diagnostics
    if not browser:
        return pipeline.run(compiled).stdout.splitlines()
    wasm = tmp / "decimal_round.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    return _node_ran(wasm).splitlines()


def _assert_decimal(cell: tuple[str, int], got: str) -> None:
    """The value and the exponent, exactly, and a zero printed without a
    sign (#1978's zero-printing line: `decimal_to_string` of a negative zero
    is the text of the zero of its exponent, so `-0.4` to 0 places prints
    `0`, though the value keeps the sign)."""
    text, places = cell
    value = decimal_round_oracle(text, places)
    assert _text_value(got) == value, (cell, got, value)
    if value == 0:
        assert not got.startswith("-"), (cell, got)
    expected = decimal_round_exponent(text, places)
    assert _text_exponent(got) == expected, (cell, got, expected)


@pytest.mark.parametrize("index", range(len(_DECIMALS)),
                         ids=[f"{t}@{p}" for t, p in _DECIMALS])
def test_decimal_round_native(index: int, tmp_path_factory: pytest.TempPathFactory) -> None:
    out = _decimal_outputs(tmp_path_factory.getbasetemp(), False)
    assert len(out) == len(_DECIMALS)
    _assert_decimal(_DECIMALS[index], out[index])


@_needs_node
def test_decimal_round_browser_matches_native(tmp_path_factory: pytest.TempPathFactory) -> None:
    base = tmp_path_factory.getbasetemp()
    native = _decimal_outputs(base, False)
    browser = _decimal_outputs(base, True)
    assert browser == native
    for cell, got in zip(_DECIMALS, browser, strict=True):
        _assert_decimal(cell, got)


# ---------------------------------------------------------------------------
# The reported instances
# ---------------------------------------------------------------------------


def test_repro_round_ties_away_from_zero() -> None:
    for x, expected in ((0.5, 1), (2.5, 3), (-2.5, -3), (-0.5, -1)):
        assert pipeline.run(_param_module(), "r", [x]).value == expected, x


def test_repro_round_does_not_move_the_largest_double_below_a_half() -> None:
    assert pipeline.run(_param_module(), "r", [_BELOW_HALF]).value == 0
    assert pipeline.run(_param_module(), "r", [2.0 ** 52 - 0.5]).value == 2 ** 52


def test_repro_decimal_round_ties_and_negative_places() -> None:
    cells = [("2.5", 0), ("-2.5", 0), ("15", -1), ("1250", -2)]
    out = pipeline.run(pipeline.compile(_decimal_program(cells), file="r.vera")).stdout
    assert out.splitlines() == ["3", "-3", "20", "1300"]


_EXTREME_ZEROS = [("0", _INT_HIGH - 1), ("0", _INT_LOW), ("1", _INT_HIGH - 1)]


def test_repro_decimal_round_of_zero_at_the_largest_int_places() -> None:
    """`decimal_round(0, 9223372036854775807)` raised `InvalidOperation` in
    the Python host (a scale of `-places` is past any exponent a Decimal
    holds) and the browser printed `0E-9223372036854776000` (the `Int` as a
    Number).  A zero takes `places` digits only where that is at most 28,
    as every value does, so here it keeps its exponent."""
    ran = pipeline.run(pipeline.compile(_decimal_program(_EXTREME_ZEROS), file="r.vera"))
    assert ran.trap is None, ran.trap
    assert ran.stdout.splitlines() == ["0", "0", "1"]


@_needs_node
def test_repro_decimal_round_of_zero_at_the_largest_int_places_browser(
    tmp_path: Path,
) -> None:
    compiled = pipeline.compile(_decimal_program(_EXTREME_ZEROS), file="r.vera")
    wasm = tmp_path / "r.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    assert _node_ran(wasm).splitlines() == ["0", "0", "1"]


def test_repro_a_small_result_prints_as_any_decimal_of_that_value() -> None:
    """`0.00000001` to 8 places is `0.00000001` with exponent -8, which a
    Decimal prints `1E-8` wherever it comes from: `decimal_round` fixes the
    exponent, `decimal_to_string` the form."""
    src = _decimal_program([("0.00000001", 8)]).replace(
        "  ()\n}", '  IO.print(decimal_to_string(d("0.00000001")));\n  ()\n}')
    out = pipeline.run(pipeline.compile(src, file="r.vera")).stdout
    assert out == "1E-8\n1E-8"


def test_repro_round_of_a_literal_at_the_edge_of_int_is_decided() -> None:
    """The verifier's own rounding step decides E529 for a constant: `2^63`
    and the first double below `-2^63` are refused, their neighbours inside
    `Int` are proved.  The matrix holds these cells; this states them
    unparametrised, so a run that samples the matrix still has them (a
    rounding step off by one, or of the wrong sign, proves `round(2^63)`)."""
    for name, status in (
        ("2^63", "violated"),
        ("below_2^63", "verified"),
        ("-2^63", "verified"),
        ("below_-2^63", "violated"),
    ):
        verified = pipeline.verify(
            _literal_program(_FLOATS[name]), file="round_literal.vera")
        domain = [o for o in verified.obligations if o.kind == "float_to_int_domain"]
        assert [o.status for o in domain] == [status], (name, domain)


def test_repro_the_lowering_does_not_use_f64_nearest() -> None:
    """`f64.nearest` takes a tie to the even neighbour, which is not the rule."""
    assert "f64.nearest" not in _param_module().wat
