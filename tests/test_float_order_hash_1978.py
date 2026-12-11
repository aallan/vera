"""The class instrument for #1978's `compare` and `hash` lines on `Float64`.

Spec §9.8.1 states the rules:

- `compare` on a `Float64` is a total order.  Every NaN is one value that
  sorts after every number, `-0.0` and `0.0` are `Equal`, and `compare` and
  `==` differ on a NaN alone.  It used to be the if-chain
  `a < b ? Less : (a == b ? Equal : Greater)` over IEEE comparisons, under
  which a NaN on either side gave `Greater`, so `compare` was not an order
  and `array_sort_by` left a NaN wherever the insertion left it.
- `hash` agrees with `==`: values `==` holds equal hash alike, and every NaN
  hashes alike, so a `Float64` is hashed in the canonical form a `Map` key
  is (`-0.0` as `0.0`, every NaN as one NaN).  It used to hash the bit
  pattern, so `hash(-0.0)` was `-2^63` where `hash(0.0)` is `0`.

The class is every place a `Float64` is compared, ordered, hashed or used as
a key.  Enumerated from the code: `compare` lowers through one if-chain that
code generation (Pass 1.6, `vera/codegen/core.py`) and the verifier
(`vera/smt.py`) both build with `vera.lowering.compare_desugar`, written
directly or reached through an `Ord<T>` constraint at `Float64`; `hash` of a
`Float64` and of every composite holding one (`Option`, `Tuple`, `Array`, a
data type, a recursive data type through its generated helper, a `Hash<T>`
constraint at `Float64`) is `vera/wasm/calls_handlers.py`'s; a `Map` key and
a `Set` element are the trie's, which already compared and hashed the
canonical form (#1898).  `==` and the derived `eq` are IEEE equality and do
not change.  No host implements any of them, and no constant folder folds
them, so the native and browser hosts run the same instructions, and the
literal and the parameter routes differ only in what the verifier sees.

The instrument:

1. a run-time matrix over every ordered pair of the boundary values (both
   zeros, numbers of each sign, both infinities, the subnormals, the largest
   finite value and four NaNs with different bit patterns, passed in from
   the host as their bits), checking each route against an oracle written
   from the definition (exact rationals, never the operation under test),
   and the laws: antisymmetry, totality, `==` implies equal hashes, `compare`
   `Equal` implies equal hashes, `Equal` and `==` agreeing off NaN, and a
   `Set` or `Map` of the two holding one entry exactly where they are
   `Equal`; transitivity is checked over every triple of the run's table;
2. a differential over every ordered pair of the values a program can write
   as literals: the verifier proves `compare`'s oracle value and the run
   returns it, and where the old rule's value differs the verifier refutes
   it;
3. the laws proved by the verifier over free `Float64` parameters;
4. the browser host's run of the same module, against the oracle.
"""

from __future__ import annotations

import functools
import itertools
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
    "vera/lowering.py",
    "vera/codegen/core.py",
    "vera/smt.py",
    "vera/wasm/calls_handlers.py",
])

FILE = "order.vera"
ROOT = Path(__file__).parent.parent

LESS, EQUAL, GREATER = 0, 1, 2
FLIP = {LESS: GREATER, EQUAL: EQUAL, GREATER: LESS}


def from_bits(bits: int) -> float:
    return float(struct.unpack("<d", struct.pack("<Q", bits))[0])


def bits_of(x: float) -> int:
    return int(struct.unpack("<Q", struct.pack("<d", x))[0])


# =====================================================================
# The oracle
# =====================================================================


def _rank(x: float) -> tuple[int, Fraction]:
    """*x*'s place in the total order of spec §9.8.1: `-inf`, the finite
    values by their exact rational value (both zeros are `0`), `+inf`, then
    every NaN as one value."""
    if math.isnan(x):
        return (3, Fraction(0))
    if math.isinf(x):
        return (0, Fraction(0)) if x < 0 else (2, Fraction(0))
    return (1, Fraction(x))


def order(a: float, b: float) -> int:
    """`compare(a, b)` as the rule states it."""
    ra, rb = _rank(a), _rank(b)
    return LESS if ra < rb else EQUAL if ra == rb else GREATER


def ieee_eq(a: float, b: float) -> bool:
    """`a == b`: IEEE 754 equality, which no NaN satisfies."""
    return not (math.isnan(a) or math.isnan(b)) and _rank(a) == _rank(b)


def old_order(a: float, b: float) -> int:
    """The old rule: `a < b ? Less : (a == b ? Equal : Greater)` over IEEE
    comparisons, under which a NaN on either side is `Greater`."""
    if math.isnan(a) or math.isnan(b):
        return GREATER
    return order(a, b)


# =====================================================================
# The values
# =====================================================================

U = 5e-324
VALUES: dict[str, float] = {
    "zero": 0.0,
    "negzero": -0.0,
    "pos": 1.5,
    "neg": -2.5,
    "inf": math.inf,
    "neginf": -math.inf,
    "sub": U,
    "negsub": -U,
    "max": 1.7976931348623157e308,
    "negmax": -1.7976931348623157e308,
    # Four NaNs, each a different bit pattern: the canonical quiet NaN, one
    # with a payload, one with the sign bit set, and a signalling one.
    "nan": from_bits(0x7FF8000000000000),
    "nanpayload": from_bits(0x7FF8000000000123),
    "negnan": from_bits(0xFFF8000000000000),
    "snan": from_bits(0x7FF0000000000001),
}
NAMES = tuple(VALUES)
PAIRS = tuple(itertools.product(NAMES, NAMES))

PROGRAM = """\
private data P { P(Float64, Int) }

private data FList { FNil, FCons(Float64, FList) }

private fn code(@Ordering -> @Int)
  requires(true)
  ensures(@Int.result >= 0 && @Int.result <= 2)
  effects(pure)
{
  match @Ordering.0 { Less -> 0, Equal -> 1, Greater -> 2 }
}

private forall<T where Ord<T>> fn gcompare(@T, @T -> @Ordering)
  requires(true)
  ensures(true)
  effects(pure)
{
  compare(@T.1, @T.0)
}

private forall<T where Hash<T>> fn ghash(@T -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash(@T.0)
}

public fn cmp(@Float64, @Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  code(compare(@Float64.1, @Float64.0))
}

public fn cmp_generic(@Float64, @Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  code(gcompare(@Float64.1, @Float64.0))
}

public fn eqf(@Float64, @Float64 -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Float64.1 == @Float64.0
}

public fn eq_some(@Float64, @Float64 -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  Some(@Float64.1) == Some(@Float64.0)
}

public fn set_size_of(@Float64, @Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  set_size(set_add(set_add(set_new(), @Float64.1), @Float64.0))
}

public fn map_size_of(@Float64, @Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  map_size(map_insert(map_insert(map_new(), @Float64.1, 1), @Float64.0, 2))
}

public fn h(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash(@Float64.0)
}

public fn h_generic(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  ghash(@Float64.0)
}

public fn h_option(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash(Some(@Float64.0))
}

public fn h_tuple(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash(Tuple(@Float64.0, 1))
}

public fn h_array(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash([1.0, @Float64.0])
}

public fn h_data(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash(P(@Float64.0, 7))
}

public fn h_recursive(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  hash(FCons(@Float64.0, FCons(2.0, FNil)))
}
"""

#: Every route a `Float64` is hashed by.
HASHES = ("h", "h_generic", "h_option", "h_tuple", "h_array", "h_data",
          "h_recursive")


@functools.lru_cache(maxsize=1)
def _module() -> pipeline.Compiled:
    compiled = pipeline.compile(PROGRAM, file=FILE)
    assert compiled.ok, [(d.error_code, d.description[:100])
                         for d in compiled.errors]
    return compiled


@functools.lru_cache(maxsize=None)
def _call(fn: str, *args: str) -> int:
    """*fn* run on the named values; a `Bool` is `0` or `1`."""
    value = pipeline.run(_module(), fn, [VALUES[a] for a in args]).value
    assert isinstance(value, int), (fn, args, value)
    return int(value)


# =====================================================================
# 1. The run, against the oracle and the laws
# =====================================================================


@pytest.mark.parametrize(("x", "y"), PAIRS, ids=[f"{x}-{y}" for x, y in PAIRS])
def test_the_run_agrees_with_the_rule(x: str, y: str) -> None:
    a, b = VALUES[x], VALUES[y]
    expected = order(a, b)

    # compare, written and through `Ord<T>`, is the oracle's, and
    # antisymmetric.
    for fn in ("cmp", "cmp_generic"):
        assert _call(fn, x, y) == expected, (fn, x, y)
        assert _call(fn, y, x) == FLIP[expected], (fn, y, x)

    # `==` is IEEE equality, unchanged; the derived `eq` of a composite is
    # its field's.
    eq = ieee_eq(a, b)
    assert bool(_call("eqf", x, y)) == eq, (x, y)
    assert bool(_call("eq_some", x, y)) == eq, (x, y)
    # `compare` and `==` differ on a NaN alone.
    if not (math.isnan(a) or math.isnan(b)):
        assert (expected == EQUAL) == eq, (x, y)

    # `hash` agrees with `==`, and with `compare`'s `Equal`: one hash for the
    # two zeros, one for every NaN.
    if eq or expected == EQUAL:
        for fn in HASHES:
            assert _call(fn, x) == _call(fn, y), (fn, x, y)

    # A `Set` or a `Map` holding the two has one entry exactly where
    # `compare` calls them `Equal`.
    entries = 1 if expected == EQUAL else 2
    assert _call("set_size_of", x, y) == entries, (x, y)
    assert _call("map_size_of", x, y) == entries, (x, y)


def test_compare_is_transitive_over_every_triple() -> None:
    table = {(x, y): _call("cmp", x, y) for x, y in PAIRS}
    for x, y, z in itertools.product(NAMES, repeat=3):
        for kind in (LESS, EQUAL):
            if table[x, y] == kind and table[y, z] == kind:
                assert table[x, z] == kind, (x, y, z, kind)


def test_the_hosts_hand_over_every_nan_bit_pattern() -> None:
    """The matrix's four NaNs are four bit patterns as the host holds them,
    so a hash that read the bits would see four values."""
    nans = [VALUES[n] for n in ("nan", "nanpayload", "negnan", "snan")]
    assert len({bits_of(v) for v in nans}) == 4
    assert all(math.isnan(v) for v in nans)


# =====================================================================
# 2. The verifier against the run, at literal operands
# =====================================================================

#: The values a program can write, as Vera expressions.
LITERALS: dict[str, tuple[float, str]] = {
    "zero": (0.0, "0.0"),
    "negzero": (-0.0, "-0.0"),
    "pos": (1.5, "1.5"),
    "neg": (-2.5, "-2.5"),
    "inf": (math.inf, "infinity()"),
    "neginf": (-math.inf, "-infinity()"),
    "max": (1.7976931348623157e308,
            format(Decimal(repr(1.7976931348623157e308)), "f") + ".0"),
    "nan": (math.nan, "nan()"),
    "negnan": (math.nan, "-nan()"),
}
LITERAL_PAIRS = tuple(itertools.product(LITERALS, LITERALS))
CTOR = {LESS: "Less", EQUAL: "Equal", GREATER: "Greater"}


def literal_program(x: str, y: str, value: int) -> str:
    """`f` states that `compare` of the two literals is *value*; `g` runs
    the same `compare`."""
    a, b = LITERALS[x][1], LITERALS[y][1]
    return (f"public fn f(@Unit -> @Ordering)\n"
            f"  requires(true)\n"
            f"  ensures(@Ordering.result == {CTOR[value]})\n"
            f"  effects(pure)\n"
            f"{{\n  compare({a}, {b})\n}}\n\n"
            f"public fn g(@Unit -> @Int)\n"
            f"  requires(true)\n"
            f"  ensures(true)\n"
            f"  effects(pure)\n"
            f"{{\n  let @Ordering = compare({a}, {b});\n"
            f"  match @Ordering.0 {{ Less -> 0, Equal -> 1, Greater -> 2 }}\n}}\n")


def _codes(verified: pipeline.Verified) -> set[str]:
    return {d.error_code for d in (*verified.errors, *verified.warnings)}


#: The diagnostics that say `f`'s postcondition was not proved.
UNPROVED = {"E500", "E522", "E523", "E524"}


@pytest.mark.parametrize(("x", "y"), LITERAL_PAIRS,
                         ids=[f"{x}-{y}" for x, y in LITERAL_PAIRS])
def test_the_proof_and_the_run_agree_with_the_rule(x: str, y: str) -> None:
    a, b = LITERALS[x][0], LITERALS[y][0]
    expected = order(a, b)
    source = literal_program(x, y, expected)

    ran = pipeline.run(source, "g", [], file=FILE)
    assert ran.value == expected, (x, y, ran.value)

    verified = pipeline.verify(source, file=FILE)
    assert not verified.errors, [(d.error_code, d.description[:100])
                                 for d in verified.errors]
    assert not (_codes(verified) & UNPROVED), sorted(_codes(verified))

    old = old_order(a, b)
    if old != expected:
        wrong = pipeline.verify(literal_program(x, y, old), file=FILE)
        assert "E500" in _codes(wrong), (x, y)


IDENT = """\
private fn ident(@Float64 -> @Float64)
  requires(true)
  ensures(@Float64.result == @Float64.0
    || (float_is_nan(@Float64.result) && float_is_nan(@Float64.0)))
  effects(pure)
{
  @Float64.0
}

"""


@pytest.mark.parametrize(("x", "y"), LITERAL_PAIRS,
                         ids=[f"{x}-{y}" for x, y in LITERAL_PAIRS])
def test_the_proof_and_the_run_agree_over_call_operands(x: str, y: str) -> None:
    """The same differential with each operand a call: code generation
    evaluates a `compare` operand once into a local (#2004), the verifier
    reads its term in each test of the chain."""
    a, b = LITERALS[x][0], LITERALS[y][0]
    expected = order(a, b)
    source = IDENT + literal_program(x, y, expected).replace(
        f"compare({LITERALS[x][1]}, {LITERALS[y][1]})",
        f"compare(ident({LITERALS[x][1]}), ident({LITERALS[y][1]}))")
    assert source.count("compare(ident(") == 2

    ran = pipeline.run(source, "g", [], file=FILE)
    assert ran.value == expected, (x, y, ran.value)

    verified = pipeline.verify(source, file=FILE)
    assert not verified.errors, [(d.error_code, d.description[:100])
                                 for d in verified.errors]
    assert not (_codes(verified) & UNPROVED), sorted(_codes(verified))


# =====================================================================
# 3. The laws, proved over free operands
# =====================================================================

LAWS: dict[str, str] = {
    "antisymmetric":
        "(compare(@Float64.1, @Float64.0) == Less)"
        " == (compare(@Float64.0, @Float64.1) == Greater)",
    "equal-is-symmetric":
        "(compare(@Float64.1, @Float64.0) == Equal)"
        " == (compare(@Float64.0, @Float64.1) == Equal)",
    "nan-after-every-number":
        "(float_is_nan(@Float64.1) && !float_is_nan(@Float64.0))"
        " ==> compare(@Float64.1, @Float64.0) == Greater",
    "every-nan-equal":
        "(float_is_nan(@Float64.1) && float_is_nan(@Float64.0))"
        " ==> compare(@Float64.1, @Float64.0) == Equal",
    "equal-off-nan-is-eq":
        "(!float_is_nan(@Float64.1) || !float_is_nan(@Float64.0))"
        " ==> ((compare(@Float64.1, @Float64.0) == Equal)"
        " == (@Float64.1 == @Float64.0))",
    "numbers-by-less-than":
        "(@Float64.1 < @Float64.0) == (compare(@Float64.1, @Float64.0) == Less"
        " && !float_is_nan(@Float64.0))",
}


def law_program(law: str) -> str:
    return (f"public fn law(@Float64, @Float64 -> @Int)\n"
            f"  requires(true)\n"
            f"  ensures({law})\n"
            f"  effects(pure)\n"
            f"{{\n  0\n}}\n")


@pytest.mark.parametrize("name", LAWS)
def test_the_verifier_proves_each_law(name: str) -> None:
    verified = pipeline.verify(law_program(LAWS[name]), file=FILE)
    assert not verified.errors, [(d.error_code, d.description[:100])
                                 for d in verified.errors]
    assert not (_codes(verified) & UNPROVED), (name, sorted(_codes(verified)))


def test_the_verifier_proves_transitivity() -> None:
    source = ("public fn law(@Float64, @Float64, @Float64 -> @Int)\n"
              "  requires(true)\n"
              "  ensures((compare(@Float64.2, @Float64.1) == Less"
              " && compare(@Float64.1, @Float64.0) == Less)"
              " ==> compare(@Float64.2, @Float64.0) == Less)\n"
              "  effects(pure)\n"
              "{\n  0\n}\n")
    verified = pipeline.verify(source, file=FILE)
    assert not verified.errors
    assert not (_codes(verified) & UNPROVED), sorted(_codes(verified))


# =====================================================================
# The reported instances
# =====================================================================


def test_repro_hash_of_the_two_zeros() -> None:
    """The issue's reproduction: `hash(0.0)` and `hash(-0.0)` printed `0`
    and `-9223372036854775808`."""
    source = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(int_to_string(hash(0.0)));
  IO.print(" ");
  IO.print(int_to_string(hash(0.0 * (0.0 - 1.0))));
  IO.print("\\n")
}
"""
    assert pipeline.run(source, file=FILE).stdout == "0 0\n"


def test_repro_hash_of_nan_is_unchanged() -> None:
    """The upgrade note's other half: `hash(nan())` keeps the value it had,
    the bits of the quiet NaN `nan()` returns (`0x7FF8000000000000`, read
    as a signed `Int`).  Only a NaN with other bits hashes differently: it
    now hashes as this one."""
    source = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(int_to_string(hash(nan())));
  IO.print("\\n")
}
"""
    want = struct.unpack("<q", struct.pack("<Q", 0x7FF8000000000000))[0]
    assert pipeline.run(source, file=FILE).stdout == f"{want}\n"


def test_repro_derived_hash_of_some_zero() -> None:
    assert _call("h_option", "zero") == _call("h_option", "negzero")
    assert _call("eq_some", "zero", "negzero") == 1


def test_repro_compare_on_a_nan_is_an_order() -> None:
    """`compare(nan(), 1.0)` and `compare(1.0, nan())` were both `Greater`,
    as was `compare(nan(), nan())`."""
    source = """\
private fn code(@Ordering -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Ordering.0 { Less -> 0, Equal -> 1, Greater -> 2 }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Int = code(compare(nan(), 1.0));
  let @Int = code(compare(1.0, nan()));
  let @Int = code(compare(nan(), nan()));
  IO.print(int_to_string(@Int.2));
  IO.print(int_to_string(@Int.1));
  IO.print(int_to_string(@Int.0));
  IO.print("\\n")
}
"""
    assert pipeline.run(source, file=FILE).stdout == "201\n"


def test_repro_sorting_with_compare_puts_a_nan_last() -> None:
    """`[3.0, nan(), 1.0, 2.0]` sorted to `1.0 2.0 nan 3.0`."""
    source = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Array<Float64> = array_sort_by([3.0, nan(), 1.0, 2.0],
    fn(@Float64, @Float64 -> @Ordering) effects(pure) {
      compare(@Float64.1, @Float64.0)
    });
  IO.print(show(@Array<Float64>.0));
  IO.print("\\n")
}
"""
    assert pipeline.run(source, file=FILE).stdout == "[1.0, 2.0, 3.0, nan]\n"


def test_repro_the_verifier_refutes_the_old_rule() -> None:
    """The verifier modelled the old rule, so it proved that a number
    compared with a NaN is `Greater`; under the new rule that is false, and
    a NaN's `Less` is proved."""
    old = law_program("float_is_nan(@Float64.0)"
                      " ==> compare(@Float64.1, @Float64.0) == Greater")
    assert "E500" in _codes(pipeline.verify(old, file=FILE))
    new = law_program("(float_is_nan(@Float64.0) && !float_is_nan(@Float64.1))"
                      " ==> compare(@Float64.1, @Float64.0) == Less")
    verified = pipeline.verify(new, file=FILE)
    assert not verified.errors
    assert not (_codes(verified) & UNPROVED), sorted(_codes(verified))


# =====================================================================
# 4. The browser host
# =====================================================================

NODE = shutil.which("node")
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"

#: The values the browser program builds, each as the native matrix's.
BROWSER_VALUES = ("zero", "negzero", "pos", "neg", "inf", "neginf", "max",
                  "nan", "negnan")


def _browser_program() -> str:
    lines = []
    for x, y in itertools.product(BROWSER_VALUES, repeat=2):
        a, b = LITERALS[x][1], LITERALS[y][1]
        lines.append(f"  let @Ordering = compare({a}, {b});\n"
                     f"  IO.print(int_to_string(code(@Ordering.0)));\n"
                     f"  IO.print(if hash({a}) == hash({b}) then {{ \"h\" }}"
                     f" else {{ \"-\" }});\n")
    return (
        "private fn code(@Ordering -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        "{\n  match @Ordering.0 { Less -> 0, Equal -> 1, Greater -> 2 }\n}\n\n"
        "public fn main(@Unit -> @Unit)\n"
        "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
        "{\n" + "".join(lines) + "  IO.print(\"\\n\")\n}\n")


def _browser_expected() -> str:
    out = []
    for x, y in itertools.product(BROWSER_VALUES, repeat=2):
        a, b = LITERALS[x][0], LITERALS[y][0]
        expected = order(a, b)
        out.append(f"{expected}{'h' if expected == EQUAL else '-'}")
    return "".join(out) + "\n"


def test_the_native_and_browser_hosts_agree_with_the_rule(
        tmp_path: Path) -> None:
    compiled = pipeline.compile(_browser_program(), file=FILE)
    assert compiled.ok, [(d.error_code, d.description[:100])
                         for d in compiled.errors]
    expected = _browser_expected()
    assert pipeline.run(compiled).stdout == expected
    if NODE is None:
        pytest.skip("Node.js is not installed")
    wasm = tmp_path / "order.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    if proc.returncode != 0 and "exnref" in proc.stderr:
        pytest.skip("Node.js lacks --experimental-wasm-exnref")
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out["error"] is None, out["error"]
    assert out["stdout"] == expected
