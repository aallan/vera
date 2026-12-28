"""The class instrument for #1978's division line: `/` and `%` are Euclidean.

Spec §4.4 states the rule: for `b != 0`, `a == (a / b) * b + a % b` and
`0 <= a % b < |b|`.  Integer `/` used to truncate toward zero and `%` to take
the dividend's sign (`i64.div_s`, `i64.rem_s`), so `-7 / 2` was `-3` and
`-7 % 2` was `-1`, and `x % 2 == 1` was false for a negative odd `x`.  The
verifier modelled the same truncation, so the two agreed with each other and
not with mathematics.

The class is every place a quotient or a remainder of program values is
computed: the instruction code generation emits (`vera/wasm/operators.py`),
the term the verifier states (`vera/smt.py`), and the checker's fold of a
literal-only expression (`vera/checker/resolution.py`).  Two of them must
agree on every input, and both must agree with the rule, so each cell is a
differential between a proof and a run:

1. the run's value is the mathematical one;
2. `vera verify` proves a contract stating that value;
3. `vera verify` refutes a contract stating the truncated value, where the
   two differ.

The dimensions are the operator (`/`, `%`), the operand pair (every sign
combination, and the edges: a zero dividend, `1`, `-1`, `INT_MIN`, `INT_MAX`,
a divisor of `INT_MIN`), the operands' type (`Int`, `Nat`, a refinement of
each) and the position the operation is evaluated in (a body, a `requires`,
an `ensures`, a refinement predicate, a `decreases` measure: spec §6.4.3's
"where an operation is obligated").  `Float64` `%` has its own cells.

What is not a cell, and why:

- `INT_MIN / -1` has no value: its overflow obligation (E528) and its trap
  are unchanged, and are pinned by the unparametrised tests below, as is
  division by zero.  `INT_MIN % -1` is `0`, and is a cell.
- `Nat` and a refinement of `Nat` take only the non-negative pairs.
- A refinement predicate is written over its base type (`Int` or `Nat`): a
  refinement over a refinement has no runtime guard (spec §2.6.5), so a
  refined operand in a predicate is not a cell.  Its divisor is a literal,
  the dividend the refined value.
- A `decreases` measure has no refutation diagnostic: a measure the verifier
  cannot prove is Tier 3 (E525) and checked at run time.  Its third reading
  is E525 and the run's trap.
"""

from __future__ import annotations

import math
import struct
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from typing import Callable

import pytest
import z3

from tests import pipeline
from vera.codegen.api import WasmTrapError

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/operators.py",
    "vera/smt.py",
    "vera/checker/resolution.py",
])

FILE = "euclid.vera"

INT_MIN = -(2 ** 63)
INT_MAX = 2 ** 63 - 1


# =====================================================================
# The two rules
# =====================================================================


def euclid(op: str, a: int, b: int) -> int:
    """The Euclidean quotient or remainder: `0 <= r < |b|`."""
    r = a % abs(b)
    return (a - r) // b if op == "/" else r


def truncated(op: str, a: int, b: int) -> int:
    """The old rule: the quotient truncated toward zero, the remainder
    taking the dividend's sign."""
    q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
    return q if op == "/" else a - b * q


def f_euclid(a: float, b: float) -> float:
    """`Float64` `%`: the exact Euclidean remainder, rounded once.  NaN, an
    infinite dividend and a zero divisor give NaN, and an infinite divisor
    gives the dividend, as IEEE 754's remainder does."""
    if math.isnan(a) or math.isnan(b) or math.isinf(a) or b == 0:
        return math.nan
    r = math.fmod(a, b)  # exact
    if r < 0 and not math.isinf(b):
        r = r + abs(b)   # the one rounding
    return r


def f_truncated(a: float, b: float) -> float:
    """The old `Float64` `%`: `a - trunc(a / b) * b`, each step rounded."""
    return a - float(math.trunc(a / b)) * b


# =====================================================================
# Literals
# =====================================================================


def lit(v: int) -> str:
    """*v* as a Vera expression of literals (a literal's own range is
    E149's, so `INT_MIN` is written as arithmetic)."""
    if v == INT_MIN:
        return f"(0 - {INT_MAX} - 1)"
    return str(v) if v >= 0 else f"(0 - {-v})"


def flit(x: float) -> str:
    """*x* as a Vera `Float64` expression."""
    if math.isnan(x):
        return "nan()"
    if math.isinf(x):
        return "infinity()" if x > 0 else "(0.0 - infinity())"
    if x == 0 and math.copysign(1.0, x) < 0:
        # The negation of `0.0` (a leading `-` is negation, spec §4.2) is
        # `-0.0`; `0.0 - 0.0` is `+0.0`, so it cannot spell this one.
        return "(-0.0)"
    if x < 0:
        return f"(0.0 - {flit(-x)})"
    text = format(Decimal(repr(x)), "f")
    return text if "." in text else text + ".0"


# =====================================================================
# The cells
# =====================================================================

#: The operand pairs of `Int` (and of a refinement of `Int`): every sign
#: combination, both operators' sign cases, and the edges.
INT_PAIRS: tuple[tuple[int, int], ...] = (
    (-7, 2), (7, -2), (-7, -2), (7, 2),
    (-6, 3), (6, -3), (-6, -3),
    (0, 2), (0, -2), (1, -2), (-1, 2), (-1, -2),
    (-5, 1), (5, -1), (-5, -1),
    (INT_MIN, 2), (INT_MIN, -2), (INT_MIN, 3), (INT_MIN, 1),
    (INT_MAX, -2), (INT_MAX, 2), (INT_MIN + 1, -1),
    (-7, INT_MIN), (7, INT_MIN), (0, INT_MIN), (-1, INT_MIN),
    (INT_MIN, INT_MIN), (INT_MAX, INT_MIN), (INT_MIN, INT_MAX),
    (-7, INT_MAX),
)

#: `INT_MIN % -1` is `0`; `INT_MIN / -1` overflows and is no cell.
MOD_ONLY_PAIRS: tuple[tuple[int, int], ...] = ((INT_MIN, -1),)

#: The operand pairs of `Nat` (and of a refinement of `Nat`).
NAT_PAIRS: tuple[tuple[int, int], ...] = (
    (7, 2), (0, 2), (1, 1), (6, 3), (5, 7), (INT_MAX, 2), (INT_MAX, INT_MAX),
)

#: The operand types: the slot type a cell's parameters are declared at,
#: and the base it refines.
TYPES = {"Int": "Int", "Nat": "Nat", "RInt": "Int", "RNat": "Nat"}

#: The refinements, each admitting every value of its pairs.
ALIASES = (
    "type RInt = { @Int | @Int.0 != 4 };\n"
    "type RNat = { @Nat | @Nat.0 != 4 };\n"
)

POSITIONS = ("body", "requires", "ensures", "predicate", "measure")


@dataclass(frozen=True)
class Cell:
    op: str
    a: int
    b: int
    ty: str
    position: str

    @property
    def math(self) -> int:
        return euclid(self.op, self.a, self.b)

    @property
    def old(self) -> int:
        return truncated(self.op, self.a, self.b)

    @property
    def id(self) -> str:
        return f"{self.position}-{self.ty}-{self.a}{self.op}{self.b}"


def _cells() -> list[Cell]:
    out: list[Cell] = []
    for position in POSITIONS:
        for ty, base in TYPES.items():
            if position == "predicate" and ty != base:
                continue  # a refinement over a refinement: see the docstring
            pairs = INT_PAIRS if base == "Int" else NAT_PAIRS
            for op in ("/", "%"):
                extra = MOD_ONLY_PAIRS if op == "%" and base == "Int" else ()
                for a, b in (*pairs, *extra):
                    out.append(Cell(op, a, b, ty, position))
    return out


CELLS = _cells()


# =====================================================================
# Programs
# =====================================================================


def program(cell: Cell, value: int) -> tuple[str, str, list[int]]:
    """A program evaluating *cell*'s operation in its position, stating
    that it yields *value*; the function to run and its arguments."""
    t, op = cell.ty, cell.op
    a, b = f"@{t}.1", f"@{t}.0"
    pinned = f"{a} == {lit(cell.a)} && {b} == {lit(cell.b)}"
    v = lit(value)
    if cell.position == "body":
        src = (f"public fn f(@{t}, @{t} -> @Int)\n"
               f"  requires({pinned})\n"
               f"  ensures(@Int.result == {v})\n"
               f"  effects(pure)\n"
               f"{{\n  {a} {op} {b}\n}}\n")
        return src, "f", [cell.a, cell.b]
    if cell.position == "requires":
        # The callee's precondition states the value: the caller's call
        # proves it (or is refuted, E501), and a run of the callee checks
        # it on entry.
        src = (f"public fn f(@{t}, @{t} -> @Int)\n"
               f"  requires({b} != 0 && {a} {op} {b} == {v})\n"
               f"  ensures(true)\n"
               f"  effects(pure)\n"
               f"{{\n  0\n}}\n\n"
               f"public fn caller(-> @Int)\n"
               f"  requires(true)\n"
               f"  ensures(true)\n"
               f"  effects(pure)\n"
               f"{{\n  f({lit(cell.a)}, {lit(cell.b)})\n}}\n")
        return src, "f", [cell.a, cell.b]
    if cell.position == "ensures":
        src = (f"public fn f(@{t}, @{t} -> @Int)\n"
               f"  requires({pinned})\n"
               f"  ensures(@Int.result == {a} {op} {b})\n"
               f"  effects(pure)\n"
               f"{{\n  {v}\n}}\n")
        return src, "f", [cell.a, cell.b]
    if cell.position == "predicate":
        src = (f"type Q = {{ @{t} | @{t}.0 {op} {lit(cell.b)} == {v} }};\n\n"
               f"public fn f(@{t} -> @Q)\n"
               f"  requires(@{t}.0 == {lit(cell.a)})\n"
               f"  ensures(true)\n"
               f"  effects(pure)\n"
               f"{{\n  @{t}.0\n}}\n")
        return src, "f", [cell.a]
    assert cell.position == "measure"
    # The measure counts down where the operation yields *value* and is
    # constant otherwise, so a wrong value fails to decrease: unproved
    # (E525), and the run's re-entry check traps.
    n = "@Nat.2" if t == "Nat" else "@Nat.0"
    src = (f"public fn f(@Nat, @{t}, @{t} -> @Int)\n"
           f"  requires({pinned})\n"
           f"  ensures(true)\n"
           f"  decreases(if {a} {op} {b} == {v} then {{ {n} }} else {{ 0 }})\n"
           f"  effects(pure)\n"
           f"{{\n  if {n} == 0 then {{ 0 }} else {{ f({n} - 1, {a}, {b}) }}\n}}\n")
    return src, "f", [1, cell.a, cell.b]


#: The diagnostic a contract stating a wrong value draws, by position.
REFUTED = {"body": "E500", "ensures": "E500", "requires": "E501",
           "predicate": "E505", "measure": "E525"}

#: The diagnostics that say a position's contract was not proved.
UNPROVED = {"body": {"E500", "E522", "E523", "E524"},
            "ensures": {"E500", "E522", "E523", "E524"},
            "requires": {"E501", "E521", "E532"},
            "predicate": {"E505", "E506"},
            "measure": {"E525"}}


def _verify(source: str) -> pipeline.Verified:
    return pipeline.verify(ALIASES + source, file=FILE)


def _codes(verified: pipeline.Verified) -> set[str]:
    return {d.error_code for d in (*verified.errors, *verified.warnings)}


def _run(source: str, fn: str, args: list[int] | list[float]) -> pipeline.Ran:
    ran = pipeline.run(ALIASES + source, fn, args, file=FILE)
    assert ran.compiled is not None and ran.compiled.ok, (
        [(d.error_code, d.description[:80]) for d in ran.compiled.errors]
        if ran.compiled is not None else "no compile")
    return ran


@pytest.mark.parametrize("cell", CELLS, ids=[c.id for c in CELLS])
def test_the_proof_and_the_run_agree_with_the_rule(cell: Cell) -> None:
    source, fn, args = program(cell, cell.math)

    # 1. The run.
    ran = _run(source, fn, args)
    assert ran.trap is None, f"{cell.id}: trapped: {ran.trap}"
    if cell.position == "body":
        assert ran.value == cell.math, (cell.id, ran.value, cell.math)

    # 2. The proof of the mathematical value.
    verified = _verify(source)
    assert not verified.errors, (
        cell.id, [(d.error_code, d.description[:100]) for d in verified.errors])
    assert not (_codes(verified) & UNPROVED[cell.position]), (
        cell.id, sorted(_codes(verified)))

    # 3. The refutation of the truncated value, where the two differ.
    if cell.old == cell.math:
        return
    wrong, fn, args = program(cell, cell.old)
    assert REFUTED[cell.position] in _codes(_verify(wrong)), cell.id
    if cell.position != "body":
        assert isinstance(_run(wrong, fn, args).trap, WasmTrapError), cell.id


# =====================================================================
# Float64 `%`
# =====================================================================

NAN = math.nan
INF = math.inf

FLOAT_PAIRS: tuple[tuple[float, float], ...] = (
    (-7.5, 2.0), (7.5, -2.0), (-7.5, -2.0), (7.5, 2.0),
    (5.0, 3.0), (-5.0, 3.0), (-5.0, -3.0),
    (-1e-20, 1.0), (1e-20, -1.0),
    (0.5, 0.1), (-0.5, 0.1),
    (1e17, 3.0), (-1e17, 3.0),
    (-4.0, 2.0), (0.0, -2.0),
    # A negative zero dividend: the zero remainder takes its sign, by the
    # literal route (`flit` writes `-0.0`) and the argument route alike.
    (-0.0, 2.0), (-0.0, -2.0), (-0.0, INF), (4.0, -2.0),
    (NAN, 2.0), (2.0, NAN), (2.0, 0.0), (-2.0, 0.0),
    (INF, 2.0), (-INF, 2.0),
    (-7.5, INF), (7.5, -INF), (-7.5, -INF),
    # Spec §4.4's one rounding, at the midpoint between `|b|` and the
    # `Float64` below it (`1 - 2^-53` for `|b| = 1`, a midpoint of
    # `1 - 2^-54`): above it the exact remainder rounds up to `|b|`, at it
    # to the even one of the two (`1.0`), below it down.
    (-(2.0 ** -55), 1.0), (-(2.0 ** -54), 1.0), (-3 * 2.0 ** -55, 1.0),
    # `|b| = 1 + 2^-52` has an odd significand, so the tie at the midpoint
    # `1 + 2^-53` rounds down to `1.0`, not up to `|b|`.
    (-(2.0 ** -53), 1.0 + 2.0 ** -52),
    # A non-zero subnormal remainder, re-encoded by the helper's subnormal
    # branch: `5u % 3u` is `2u` and `-5u % 3u` is `u`, `u` the least
    # positive `Float64`.
    (5 * 5e-324, 3 * 5e-324), (-5 * 5e-324, 3 * 5e-324),
)


def _bits(x: float) -> bytes:
    return struct.pack("<d", x)


def _pin(slot: str, x: float) -> str:
    return (f"float_is_nan({slot})" if math.isnan(x)
            else f"{slot} == {flit(x)}")


def _states(x: float) -> str:
    return ("float_is_nan(@Float64.result)" if math.isnan(x)
            else f"@Float64.result == {flit(x)}")


def float_program(a: float, b: float, value: float) -> str:
    """`f` states the remainder of two constants, the remainder the
    verifier states (spec §6.3.1); `g` takes both operands as arguments,
    for the run."""
    return (f"public fn f(-> @Float64)\n"
            f"  requires(true)\n"
            f"  ensures({_states(value)})\n"
            f"  effects(pure)\n"
            f"{{\n  {flit(a)} % {flit(b)}\n}}\n\n"
            f"public fn g(@Float64, @Float64 -> @Float64)\n"
            f"  requires(true)\n"
            f"  ensures(true)\n"
            f"  effects(pure)\n"
            f"{{\n  @Float64.1 % @Float64.0\n}}\n")


@pytest.mark.parametrize(
    ("a", "b"), FLOAT_PAIRS, ids=[f"{a}%{b}" for a, b in FLOAT_PAIRS])
def test_float_remainder_proof_and_run_agree_with_the_rule(
        a: float, b: float) -> None:
    expected = f_euclid(a, b)
    source = float_program(a, b, expected)

    for fn, args in (("f", []), ("g", [a, b])):
        value = _run(source, fn, args).value
        assert isinstance(value, float)
        if math.isnan(expected):
            assert math.isnan(value), (fn, a, b, value)
        else:
            # The bits: a zero's sign is the dividend's, as IEEE 754's is.
            assert _bits(value) == _bits(expected), (fn, a, b, value, expected)
            assert 0 <= value <= abs(b) or math.isinf(b), (fn, a, b, value)

    verified = _verify(source)
    assert not verified.errors, (
        [(d.error_code, d.description[:100]) for d in verified.errors])
    assert not (_codes(verified) & UNPROVED["body"]), sorted(_codes(verified))

    if math.isnan(expected) or math.isinf(a) or math.isinf(b) or b == 0:
        return
    old = f_truncated(a, b)
    if old == expected:
        return
    assert "E500" in _codes(_verify(float_program(a, b, old))), (a, b, old)


# ---------------------------------------------------------------------
# What the verifier states of a remainder it cannot fold is true of the run
# ---------------------------------------------------------------------
#
# A `%` over an operand the solver cannot fold is stated as a term exact in
# every case but finite operands with `|a| >= |b|`, where it reads the
# uninterpreted `vera_f64_rem` under a range (`float_rem_term`), and a
# refutation's model is checked by adding the remainder over a band of
# dividends (`float_rem_band`).  A fact that is false of the run would let
# the verifier prove what the run breaks, so each is evaluated, at constants,
# against the value the compiled helper returns, over every pair of the
# boundary values below.

_U = 5e-324
_BOUNDARY = (
    0.0, -0.0, _U, -_U, 3 * _U, -3 * _U, 5 * _U, -5 * _U,
    2.0 ** -1022, -(2.0 ** -1022), 2.0 ** -55, -(2.0 ** -54),
    0.1, -0.1, 0.5, -0.5, 1.0 - 2.0 ** -53, -(1.0 - 2.0 ** -53),
    1.0, -1.0, 1.0 + 2.0 ** -52, -(1.0 + 2.0 ** -52), 1.5, -1.5,
    2.0, -2.0, 2.5, -2.5, 3.0, -3.0, 7.5, -7.5,
    1e17, -1e17, 2.0 ** 53 + 2.0, -(2.0 ** 53 + 2.0), 1e300, -1e300,
    1.7976931348623157e308, -1.7976931348623157e308, INF, -INF, NAN,
)

_G = ("public fn g(@Float64, @Float64 -> @Float64)\n"
      "  requires(true)\n  ensures(true)\n  effects(pure)\n"
      "{\n  @Float64.1 % @Float64.0\n}\n")


@pytest.fixture(scope="module")
def remainder_of() -> Callable[[float, float], float]:
    """The compiled helper, called on one pair."""
    compiled = pipeline.compile(_G, file=FILE)

    def run(a: float, b: float) -> float:
        value = pipeline.run(compiled, "g", [a, b]).value
        assert isinstance(value, float)
        return value
    return run


def _fp(x: float) -> z3.FPRef:
    return z3.FPVal(x, fps=z3.Float64())


def _same(term: z3.ExprRef, x: float) -> bool:
    """*term*, folded at constants, is the `Float64` *x*, bit for bit (any
    NaN for a NaN)."""
    folded = z3.simplify(term)
    if math.isnan(x):
        return z3.is_true(z3.simplify(z3.fpIsNaN(folded)))
    return z3.is_true(z3.simplify(folded == _fp(x)))


@pytest.mark.parametrize("b", _BOUNDARY, ids=[repr(b) for b in _BOUNDARY])
def test_every_stated_fact_of_a_remainder_holds_of_the_run(
        b: float, remainder_of: Callable[[float, float], float]) -> None:
    from vera.smt import float_euclidean_rem, float_rem_band, float_rem_term

    for a in _BOUNDARY:
        r = remainder_of(a, b)
        # The definition the refinement checks a model against.
        assert _same(float_euclidean_rem(_fp(a), _fp(b)), r), (a, b, r)
        # The term, with the uninterpreted part at the run's value, is the
        # run's value, and the range stated of that part holds of it.
        term, fact = float_rem_term(_fp(a), _fp(b), _fp(r))
        assert _same(term, r), (a, b, r)
        assert z3.is_true(z3.simplify(fact)), (a, b, r)
        # The band around the point: its ends are the least and greatest
        # `Float64` whose quotient by `|b|` floors to the point's, and at
        # the point and at both ends the value it states is the run's.
        band = float_rem_band(_fp(a), _fp(b), _fp(r), a, b)
        if band is None:
            continue
        big_b = Fraction(abs(b))
        n = math.floor(Fraction(a) / big_b)
        guard = band.arg(0)
        lo = _float_of(guard.arg(1).arg(1))
        hi = _float_of(guard.arg(2).arg(1))
        assert Fraction(lo) >= n * big_b > Fraction(math.nextafter(lo, -INF))
        assert (Fraction(hi) < (n + 1) * big_b
                <= Fraction(math.nextafter(hi, INF))), (a, b, lo, hi)
        x = z3.Const("x", z3.Float64())
        rem = z3.Const("rem", z3.Float64())
        general = float_rem_band(x, _fp(b), rem, a, b)
        assert general is not None
        for y in (lo, a, hi):
            ry = remainder_of(y, b)
            assert z3.is_true(z3.simplify(z3.substitute(
                general, (x, _fp(y)), (rem, _fp(ry))))), (y, b, ry)


def _float_of(value: z3.ExprRef) -> float:
    """A `Float64` constant's value, read through its bits."""
    num = z3.simplify(z3.fpToIEEEBV(value))
    assert isinstance(num, z3.BitVecNumRef)
    return float(struct.unpack("<d", struct.pack("<Q", num.as_long()))[0])


# ---------------------------------------------------------------------
# A contract over a remainder of pinned operands is decided
# ---------------------------------------------------------------------
#
# Where a precondition pins both operands to constants, the remainder has
# one value, and a contract over it is proved or refuted at compile time,
# as it was under the old encoding, wherever it sits: an `ensures` of a
# `String`-returning function, whose epilogue has no general check, and a
# refinement held in a constructor's payload, which no boundary
# decomposes, are the two places a Tier 3 verdict would have no check
# behind it (spec §6.3.1).  So in both the verdict must be a proof or a
# refutation, never a warning.

_PINNED = FLOAT_PAIRS


def _wrong(x: float) -> float:
    return 0.0 if math.isnan(x) else math.nextafter(x, INF)


def _holds(expr: str, value: float) -> str:
    """The predicate that *expr* is the `Float64` *value*."""
    return (f"float_is_nan({expr})" if math.isnan(value)
            else f"{expr} == {flit(value)}")


def pinned_programs(a: float, b: float, value: float) -> str:
    """`s` states the remainder in a `String` function's `ensures`; `p`
    returns the dividend in an `Option` of a refinement that states it."""
    return (f"type Rem = {{ @Float64 | "
            f"{_holds(f'@Float64.0 % {flit(b)}', value)} }};\n\n"
            f"public fn s(@Float64, @Float64 -> @String)\n"
            f"  requires({_pin('@Float64.1', a)} && {_pin('@Float64.0', b)})\n"
            f"  ensures({_holds('@Float64.1 % @Float64.0', value)})\n"
            f"  effects(pure)\n"
            f"{{\n  \"x\"\n}}\n\n"
            f"public fn p(@Float64 -> @Option<Rem>)\n"
            f"  requires({_pin('@Float64.0', a)})\n"
            f"  ensures(true)\n"
            f"  effects(pure)\n"
            f"{{\n  Some(@Float64.0)\n}}\n")


@pytest.mark.parametrize(
    ("a", "b"), _PINNED, ids=[f"{a}%{b}" for a, b in _PINNED])
def test_a_remainder_of_pinned_operands_is_decided(a: float, b: float) -> None:
    expected = f_euclid(a, b)
    right = _verify(pinned_programs(a, b, expected))
    assert not right.errors, (
        a, b, [(d.error_code, d.description[:100]) for d in right.errors])
    assert not (_codes(right) & {"E506", "E522", "E523", "E543"}), (
        a, b, sorted(_codes(right)))
    wrong = _codes(_verify(pinned_programs(a, b, _wrong(expected))))
    assert {"E500", "E505"} <= wrong, (a, b, sorted(wrong))


# =====================================================================
# The reported instance, the identity, and the obligations kept
# =====================================================================


def test_repro_negative_odd_modulo_two_is_one() -> None:
    """#1978: `x % 2 == 1` for a negative odd `x`, and `-7 / 2` is `-4`."""
    src = (
        "public fn odd(@Int -> @Bool)\n"
        "  requires(@Int.0 == 0 - 7)\n"
        "  ensures(@Bool.result)\n"
        "  effects(pure)\n"
        "{\n  @Int.0 % 2 == 1\n}\n\n"
        "public fn half(@Int -> @Int)\n"
        "  requires(@Int.0 == 0 - 7)\n"
        "  ensures(@Int.result == 0 - 4)\n"
        "  effects(pure)\n"
        "{\n  @Int.0 / 2\n}\n")
    assert _run(src, "odd", [-7]).value == 1
    assert _run(src, "half", [-7]).value == -4
    verified = _verify(src)
    assert not verified.errors, [d.error_code for d in verified.errors]
    assert not (_codes(verified) & UNPROVED["body"])


def test_repro_float_remainder_of_a_negative_dividend() -> None:
    """#1978: `-7.5 % 2.0` is `0.5`, and `-1e-20 % 1.0` rounds to `1.0`."""
    assert _run(float_program(-7.5, 2.0, 0.5), "g", [-7.5, 2.0]).value == 0.5
    assert _run(float_program(-1e-20, 1.0, 1.0), "g", [-1e-20, 1.0]).value == 1.0


def test_repro_a_negative_zero_dividend_keeps_its_sign_in_both() -> None:
    """`flit(-0.0)` is a negative zero (it wrote `0.0 - 0.0`, a positive
    one, so no literal cell ran on `-0.0`), and a zero remainder takes the
    dividend's sign (spec §4.4): `-0.0 % 2.0` and `-4.0 % 2.0` are `-0.0`,
    and `0.0 % -2.0` is `0.0`, in the proof and in the run.  The contract
    tells the two zeros apart by the sign of the infinity `1.0 / x`."""
    assert flit(-0.0) == "(-0.0)"
    for a, b, negative in ((-0.0, 2.0, True), (-4.0, 2.0, True),
                           (0.0, -2.0, False), (-0.0, -2.0, True)):
        sign = "<" if negative else ">"
        src = (f"public fn f(-> @Float64)\n"
               f"  requires(true)\n"
               f"  ensures(1.0 / @Float64.result {sign} 0.0)\n"
               f"  effects(pure)\n"
               f"{{\n  {flit(a)} % {flit(b)}\n}}\n\n" + _G)
        verified = _verify(src)
        assert not verified.errors, (a, b, [d.error_code for d in verified.errors])
        assert not (_codes(verified) & UNPROVED["body"]), (a, b)
        expected = -0.0 if negative else 0.0
        for fn, args in (("f", []), ("g", [a, b])):
            value = _run(src, fn, args).value
            assert isinstance(value, float)
            assert _bits(value) == _bits(expected), (fn, a, b, value)
        wrong = src.replace(f"result {sign} 0.0",
                            f"result {'>' if negative else '<'} 0.0")
        assert "E500" in _codes(_verify(wrong)), (a, b)


def test_a_float_remainder_of_a_free_operand_is_refuted_by_a_true_model() -> None:
    """A contract over the remainder of an operand nothing pins is refuted
    where a dividend breaks it (`0.0 % 2.0` is `0.0`, not `0.5`): the
    model's remainder is checked against the definition before it counts."""
    src = ("public fn f(@Float64, @Float64 -> @Float64)\n"
           "  requires(@Float64.0 == 2.0)\n"
           "  ensures(@Float64.result == 0.5)\n"
           "  effects(pure)\n"
           "{\n  @Float64.1 % @Float64.0\n}\n")
    assert "E500" in _codes(_verify(src))
    assert _run(src, "f", [-7.5, 2.0]).value == 0.5
    assert isinstance(_run(src, "f", [0.0, 2.0]).trap, WasmTrapError)


def test_repro_a_string_ensures_over_a_pinned_remainder_is_refuted() -> None:
    """PR #1998 review: `0.0 % 2.0 == 1.0` in a `String` function's
    `ensures`, whose epilogue has no general check, is refuted at compile
    time, as it was, not left a warning with nothing behind it (E543)."""
    src = ("public fn f(@Float64 -> @String)\n"
           "  requires(@Float64.0 == 0.0)\n"
           "  ensures(@Float64.0 % 2.0 == 1.0)\n"
           "  effects(pure)\n"
           "{\n  \"x\"\n}\n")
    codes = _codes(_verify(src))
    assert "E500" in codes and "E543" not in codes, sorted(codes)


def test_repro_a_payload_refinement_over_a_pinned_remainder_is_refuted() -> None:
    """PR #1998 review: an `Option` payload refined by `% 2.0 == 0.0`,
    which no boundary decomposes, is refuted at `1.0`, as it was, not
    disclosed unguarded (E506)."""
    src = ("type Even = { @Float64 | @Float64.0 % 2.0 == 0.0 };\n\n"
           "public fn f(@Float64 -> @Option<Even>)\n"
           "  requires(@Float64.0 == 1.0)\n"
           "  ensures(true)\n"
           "  effects(pure)\n"
           "{\n  Some(@Float64.0)\n}\n")
    codes = _codes(_verify(src))
    assert "E505" in codes and "E506" not in codes, sorted(codes)


def test_repro_distrust_generates_inputs_a_remainder_precondition_admits() -> None:
    """PR #1998 review: `vera test --distrust` runs a trial where a
    `requires` over a remainder admits one (`0.0 % 2.0 == 0.0`), and runs
    none the precondition refuses: a model's remainder is checked against
    the definition before it is an input."""
    for pre in ("@Float64.0 == 0.0 && @Float64.0 % 2.0 == 0.0",
                "@Float64.0 % 2.0 == 1.0"):
        src = ("public fn f(@Float64 -> @Int)\n"
               f"  requires({pre})\n"
               "  ensures(@Int.result == 0)\n"
               "  effects(pure)\n"
               "{\n  0\n}\n")
        result = pipeline.contract_test(
            ALIASES + src, file=FILE, trials=20, distrust=True).result
        (fn,) = [f for f in result.functions if f.fn_name == "f"]
        assert fn.trials_run > 0 and fn.trials_failed == 0, (
            pre, fn.category, fn.reason, fn.trials_run, fn.trials_failed)


def test_a_float_remainder_the_solver_cannot_decide_is_checked() -> None:
    """A true contract over dividends spanning more quotient bands than the
    refinement adds is not decided: it is Tier 3 (E522) and checked at run
    time, never proved.  `0 <= a` and a divisor of `3.0` keep the remainder
    below `3.0`, which only a rounded negative remainder reaches."""
    src = ("public fn f(@Float64, @Float64 -> @Float64)\n"
           "  requires(@Float64.0 == 3.0 && @Float64.1 >= 0.0\n"
           "           && @Float64.1 <= 1000000.0)\n"
           "  ensures(@Float64.result != 3.0)\n"
           "  effects(pure)\n"
           "{\n  @Float64.1 % @Float64.0\n}\n")
    verified = _verify(src)
    assert not verified.errors, [d.error_code for d in verified.errors]
    assert "E522" in _codes(verified), sorted(_codes(verified))
    assert _run(src, "f", [999998.5, 3.0]).value == 2.5


def test_the_identity_and_the_range_are_proved_for_every_operand() -> None:
    """For every `a` and `b != 0` away from the overflow edge,
    `a == (a / b) * b + a % b` and `0 <= a % b < |b|`."""
    bound = 2 ** 62
    src = (
        "public fn identity(@Int, @Int -> @Bool)\n"
        f"  requires(@Int.0 != 0 && @Int.1 < {bound} && @Int.1 > 0 - {bound}\n"
        f"           && @Int.0 < {bound} && @Int.0 > 0 - {bound})\n"
        "  ensures(@Bool.result)\n"
        "  effects(pure)\n"
        "{\n  (@Int.1 / @Int.0) * @Int.0 + @Int.1 % @Int.0 == @Int.1\n}\n\n"
        "public fn range(@Int, @Int -> @Bool)\n"
        f"  requires(@Int.0 != 0 && @Int.0 > 0 - {INT_MAX})\n"
        "  ensures(@Bool.result)\n"
        "  effects(pure)\n"
        "{\n  @Int.1 % @Int.0 >= 0\n"
        "    && (@Int.0 > 0 ==> @Int.1 % @Int.0 < @Int.0)\n"
        "    && (@Int.0 < 0 ==> @Int.1 % @Int.0 < 0 - @Int.0)\n}\n")
    verified = _verify(src)
    assert not verified.errors, [
        (d.error_code, d.description[:100]) for d in verified.errors]
    assert not (_codes(verified) & UNPROVED["body"]), sorted(_codes(verified))
    obligations = verified.envelope()["verification"]
    assert obligations["tier3_runtime"] == 0, obligations


def test_division_by_zero_keeps_its_obligation_and_its_trap() -> None:
    for op in ("/", "%"):
        src = ("public fn f(@Int, @Int -> @Int)\n"
               "  requires(@Int.0 == 0)\n"
               "  ensures(true)\n"
               "  effects(pure)\n"
               f"{{\n  @Int.1 {op} @Int.0\n}}\n")
        assert "E526" in _codes(_verify(src)), op
        trap = _run(src, "f", [7, 0]).trap
        assert isinstance(trap, WasmTrapError), op
        assert trap.kind == "divide_by_zero", (op, trap.kind)


def test_int_min_over_minus_one_keeps_its_obligation_and_its_trap() -> None:
    src = ("public fn f(@Int, @Int -> @Int)\n"
           f"  requires(@Int.1 == {lit(INT_MIN)} && @Int.0 == 0 - 1)\n"
           "  ensures(true)\n"
           "  effects(pure)\n"
           "{\n  @Int.1 / @Int.0\n}\n")
    assert "E528" in _codes(_verify(src))
    trap = _run(src, "f", [INT_MIN, -1]).trap
    assert isinstance(trap, WasmTrapError)
    assert trap.kind == "overflow", trap.kind


def test_a_literal_only_expression_folds_by_the_rule() -> None:
    """The checker's fold of a literal-only expression (spec §4.2) is the
    run's value: `0 - 7 / 2` folded wrong would put a `@Nat` binding of a
    negative fold through without its guard, or refuse a good one."""
    from vera.checker.resolution import literal_value
    from vera.parser import parse

    for a, b in INT_PAIRS + NAT_PAIRS:
        for op in ("/", "%"):
            if (a, b, op) == (INT_MIN, -1, "/"):
                continue
            expr_text = f"{lit(a)} {op} {lit(b)}"
            src = ("public fn f(-> @Int)\n  requires(true)\n  ensures(true)\n"
                   f"  effects(pure)\n{{\n  {expr_text}\n}}\n")
            from vera.transform import transform
            prog = transform(parse(src))
            body = prog.declarations[0].decl.body
            expr = body.expr if hasattr(body, "expr") else body
            assert literal_value(expr) == euclid(op, a, b), expr_text


# =====================================================================
# The cost of the input search
# =====================================================================


_SEARCH_N = 200


def _search_counts(
    src: str, monkeypatch: pytest.MonkeyPatch,
) -> tuple[int, int, int]:
    """Generate `_SEARCH_N` inputs for *src*'s one function: the inputs
    found, and how many times the search read a solver's assertions and
    asked a solver for a verdict."""
    from vera.naming import EMPTY_ALIAS_ENV
    from vera.tester import _generate_inputs, _get_param_types

    decl = pipeline.parse(src, file=FILE).program.declarations[0].decl
    param_types = _get_param_types(decl, EMPTY_ALIAS_ENV)
    counts = {"assertions": 0, "check": 0}
    real_assertions, real_check = z3.Solver.assertions, z3.Solver.check

    def assertions(self: z3.Solver) -> z3.AstVector:
        counts["assertions"] += 1
        return real_assertions(self)

    def check(self: z3.Solver, *args: object) -> z3.CheckSatResult:
        counts["check"] += 1
        return real_check(self, *args)

    monkeypatch.setattr(z3.Solver, "assertions", assertions)
    monkeypatch.setattr(z3.Solver, "check", check)
    inputs = _generate_inputs(decl, param_types, _SEARCH_N)
    assert inputs is not None
    return len(inputs), counts["assertions"], counts["check"]


def test_repro_a_search_with_no_remainder_walks_its_assertions_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """PR #1998's stress run: `refined_check` walked every assertion of the
    search's solver at each check, for a function with no `Float64` `%`
    as well, and the blocking clauses the search adds made each walk
    longer than the last: 2,010 walks and 43 s of a 52 s
    `ch06_requires` at 1,000 trials, against 4 s on `main`.  The
    applications are found once per search, so the assertions are read
    twice whatever N is (once to copy them to a fresh context, once to
    find the applications), and the verdicts asked are those of `main`:
    one per seed and one per model."""
    from vera.tester import _BOUNDARY_INT

    src = ("public fn f(@Int, @Int -> @Int)\n"
           "  requires(@Int.1 > @Int.0)\n"
           "  ensures(@Int.result > 0)\n"
           "  effects(pure)\n"
           "{\n  @Int.1 - @Int.0\n}\n")
    found, reads, checks = _search_counts(src, monkeypatch)
    assert found == _SEARCH_N
    assert reads <= 2, reads
    seeds = 2 * len(_BOUNDARY_INT)
    assert checks <= seeds + _SEARCH_N + 1, checks


def test_repro_a_search_over_a_remainder_is_bounded_per_model(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A search whose precondition reads a `Float64` `%` checks each model
    against the exact remainder, at most `_FLOAT_REM_ROUNDS` further
    verdicts a model and as many at the points met, and still reads the assertions only twice."""
    import vera.tester as tester
    from vera.smt import _FLOAT_REM_ROUNDS

    walked: list[int] = []
    real_apps = tester.float_rem_apps

    def apps(terms: object) -> list[z3.ExprRef]:
        found = real_apps(terms)  # type: ignore[arg-type]
        walked.append(len(found))
        return found

    monkeypatch.setattr(tester, "float_rem_apps", apps)
    src = ("public fn f(@Float64 -> @Float64)\n"
           "  requires(@Float64.0 >= 0.0 && @Float64.0 <= 100.0\n"
           "           && @Float64.0 % 2.0 < 1.0)\n"
           "  ensures(true)\n"
           "  effects(pure)\n"
           "{\n  @Float64.0\n}\n")
    found, reads, checks = _search_counts(src, monkeypatch)
    assert walked and walked[0] > 0, walked  # the search reads the symbol
    assert found == _SEARCH_N
    assert reads <= 2, reads
    asked = len(tester._BOUNDARY_FLOAT64) + _SEARCH_N + 1
    assert checks <= (1 + 2 * _FLOAT_REM_ROUNDS) * asked, checks
