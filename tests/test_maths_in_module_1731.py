"""The logarithms and trigonometric functions defined in the module (part of
#1731, spec section 9.6.10).

The class: a maths built-in whose result depends on the host.  Before this
change `log`, `log2`, `log10`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`
and `atan2` were host imports, written once in Python over the C library
(`vera/runtime/math.py`) and once in JavaScript over the engine's `Math`
(`vera/browser/runtime.mjs`), and refused under WASI; the two gave
different last bits for the same call.  Now each is FDLIBM 5.3 ported to
the library's Vera code (`vera/library/math.vera`), one definition in the
module, and no host holds maths code.

The instrument runs one compiled driver per function on the native
runtime, in Node (the browser runtime) and as a WASI 0.2 component, over
generated inputs: every special value, the high words each FDLIBM file
branches on and one ulp either side, powers of two and their neighbours,
subnormals, huge arguments for the trigonometric functions (the
`__kernel_rem_pio2` path, past 2^20 pi and near multiples of pi/2), and a
seeded sweep over bit patterns.  The driver reads each argument as its 64
bits and prints each result as its 64 bits, decoded and encoded by Vera
code in the driver that uses no library function, so every comparison is
of integers, never of printed floats and never with a tolerance.  A `NaN`
is compared as `NaN`: WebAssembly leaves the sign and payload of a `NaN`
an operation produces to the engine, and spec section 9.6.10 says so.

Two oracles, neither of them the library:

- `tests/maths_fdlibm_oracle.py`, FDLIBM's C transliterated into Python
  with `struct` for the words and plain float operations, compared bit for
  bit.  It shares FDLIBM with the port, so it finds a transcription mistake
  in either and no mistake in FDLIBM.
- A reference computed with `decimal` to well past 53 bits, for a sample of
  each function, asserting the port's error is under FDLIBM's stated bound
  of one ulp.  It is independent of FDLIBM and blind to a wrong special
  value (the sample is finite) and to an error under the bound.

The platform's `math` module is no oracle: it is the thing that differs.
"""

from __future__ import annotations

import functools
import json
import os
import random
import re
from decimal import Decimal, localcontext
from pathlib import Path

import pytest

from tests import maths_fdlibm_oracle as fdlibm
from tests import pipeline
from tests.node_helpers import HAS_EXNREF, needs_node, run_harness
from vera.runtime.wasi_host import execute_wasi_p2

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/math.vera",
    "vera/wasm/calls_math.py",
    "vera/builtins.py",
])

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "vera" / "library" / "math.vera"

#: The ten, and how many Float64 arguments each takes.
ARITY = {
    "log": 1, "log2": 1, "log10": 1, "sin": 1, "cos": 1, "tan": 1,
    "asin": 1, "acos": 1, "atan": 1, "atan2": 2,
}

#: Every NaN, as the driver prints it.
NAN_BITS = 0x7FF8000000000000


# ---------------------------------------------------------------------------
# Inputs, as bit patterns
# ---------------------------------------------------------------------------


def _b(x: float) -> int:
    return fdlibm.bits(x)


def _w(hi: int, lo: int = 0) -> int:
    return ((hi & 0xFFFFFFFF) << 32) | (lo & 0xFFFFFFFF)


SIGN = 1 << 63

#: Special values every function is given.
SPECIALS = [
    0, SIGN, _b(float("inf")), _b(float("-inf")), NAN_BITS, 0xFFF8000000000000,
    0x7FF0000000000001, _b(1.0), _b(-1.0), _b(0.5), _b(-0.5), _b(2.0), _b(-2.0),
    1, SIGN | 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF,
    SIGN | 0x7FEFFFFFFFFFFFFF, _b(10.0), _b(1000.0), _b(1e22), _b(1e23),
    _b(3.141592653589793), _b(-3.141592653589793), _b(1.5707963267948966),
    _b(-1.5707963267948966), _b(0.7853981633974483), _b(-0.7853981633974483),
]

#: The high words each FDLIBM file branches on (spec section 9.6.10's
#: files), by the function that reaches the branch.
_LOG_WORDS = [0x00100000, 0x7FF00000, 0x3FF00000, 0x3FE00000]
_TRIG_WORDS = [0x3FE921FB, 0x7FF00000, 0x3E400000, 0x3E300000, 0x3FD33333,
               0x3FE90000, 0x3FE59428, 0x4002D97C, 0x3FF921FB, 0x413921FB,
               *fdlibm.NPIO2_HW]
BREAKPOINTS: dict[str, list[int]] = {
    "log": _LOG_WORDS, "log2": _LOG_WORDS, "log10": _LOG_WORDS,
    "sin": _TRIG_WORDS, "cos": _TRIG_WORDS, "tan": _TRIG_WORDS,
    "asin": [0x3FF00000, 0x3FE00000, 0x3E400000, 0x3FEF3333, 0x3C600000],
    "acos": [0x3FF00000, 0x3FE00000, 0x3E400000, 0x3FEF3333, 0x3C600000],
    "atan": [0x44100000, 0x3FDC0000, 0x3E200000, 0x3FF30000, 0x3FE60000,
             0x40038000, 0x7FF00000],
}

#: The mantissa words `e_log.c` branches on (`hx & 0xfffff`), at a few
#: exponents.
_LOG_MANTISSAS = [0x6147A, 0x6B851, 0x6A09C, 0xFFFFD, 0xFFFFE, 0xFFFFF, 0, 1, 2]
_LOG_EXPONENTS = [0x001, 0x3FE, 0x3FF, 0x400, 0x2FF, 0x7FE]


def _neighbours(b: int) -> list[int]:
    out = [b, b + 1, b - 1, b ^ SIGN, (b + 1) ^ SIGN, (b - 1) ^ SIGN]
    return [v & 0xFFFFFFFFFFFFFFFF for v in out if 0 <= v < (1 << 64)]


def _powers_of_two(name: str) -> list[int]:
    if name == "log2":
        ks = range(-1074, 1024)
    else:
        ks = [*range(-60, 61), *range(-1074, 1024, 37)]
    out = []
    for k in ks:
        p = _b(2.0 ** k) if k >= -1022 else 1 << (k + 1074)
        out.extend([p, p + 1, p - 1] if name != "log2" or k % 7 == 0 else [p])
    return [v for v in out if 0 <= v < (1 << 64)]


def _huge_trig() -> list[int]:
    """The `__kernel_rem_pio2` path and its neighbours: past 2^19 pi/2 (the
    medium path's end), near multiples of pi/2, and the largest values."""
    out = []
    for n in [*range(1, 70), 2 ** 19, 2 ** 20, 2 ** 21, 2 ** 30, 2 ** 40,
              2 ** 52, 2 ** 60, 2 ** 100, 2 ** 500, 2 ** 1000]:
        x = n * 1.5707963267948966
        out.extend(_neighbours(_b(x)))
    for x in (1e22, 1e100, 1e300, 1.7765241907548024e+269,
              6381956970095103.0 * 2.0 ** 797, 2.0 ** 1023 * 1.9999999999999998,
              3.0 * 2.0 ** 20 * 3.141592653589793, 12345678.0, 1e6, 1e9):
        out.extend(_neighbours(_b(x)))
    return out


#: Inputs that tell a hand mutant of the port from the port, found by
#: applying the same mutation to the first oracle and searching: the last
#: digit of `e_log.c`'s Lg2, `e_log.c`'s `0x95f64` (where the high word's
#: low 20 bits are 0x6a09b), and `k_cos.c`'s `0x3FD33333`.  The rest of
#: the generator misses each.
MUTANT_KILLERS: dict[str, list[float]] = {
    "log": [float.fromhex("0x1.672f49fe8746dp-11"), float.fromhex("0x1.7adb9ba0df62cp+0"),
            float.fromhex("0x1.6a09b036e3d73p+3"), float.fromhex("0x1.6a09b4fb1469dp+0"),
            float.fromhex("0x1.6a09b1ace4259p-6")],
    "cos": [float.fromhex("-0x1.33333ab47fda3p-2"), float.fromhex("-0x1.333338486ad57p-2"),
            float.fromhex("-0x1.33333751a1b6cp-2")],
}


def inputs(name: str) -> list[tuple[int, ...]]:
    """The inputs *name* is run on, each a tuple of argument bit patterns,
    the same on every call (a fixed seed)."""
    rng = random.Random(f"maths-{name}")
    if ARITY[name] == 2:
        return _pairs(rng)
    seen: list[int] = []
    seen.extend(SPECIALS)
    seen.extend(_b(x) for x in MUTANT_KILLERS.get(name, ()))
    for word in BREAKPOINTS[name]:
        for lo in (0, 0xFFFFFFFF, 1):
            seen.extend(_neighbours(_w(word, lo)))
    if name.startswith("log"):
        for e in _LOG_EXPONENTS:
            for m in _LOG_MANTISSAS:
                seen.extend(_neighbours(_w((e << 20) | m, 0)))
                seen.append(_w((e << 20) | m, rng.getrandbits(32)))
    seen.extend(_powers_of_two(name))
    seen.extend(rng.getrandbits(52) for _ in range(40))  # subnormals
    if name in ("sin", "cos", "tan"):
        seen.extend(_huge_trig())
    seen.extend(rng.getrandbits(64) for _ in range(400))
    for _ in range(400):
        if name in ("asin", "acos"):
            x = rng.uniform(-1.0, 1.0)
        elif name.startswith("log"):
            x = 2.0 ** rng.uniform(-1070, 1020) * rng.uniform(0.5, 1.0)
        elif name == "atan":
            x = rng.choice([rng.uniform(-3, 3), rng.uniform(-1e20, 1e20)])
        else:
            x = rng.choice([rng.uniform(-10, 10), rng.uniform(-1e6, 1e6),
                            rng.uniform(-1e15, 1e15)])
        seen.append(_b(x))
    return [(b,) for b in dict.fromkeys(seen)]


def _pairs(rng: random.Random) -> list[tuple[int, ...]]:
    """`atan2`'s pairs: every pair of special values, both exponent gaps of
    `e_atan2.c` (60 either way) at a few exponents, x = 1.0, and a sweep."""
    special = [0, SIGN, _b(1.0), _b(-1.0), _b(0.5), _b(-2.0), _b(float("inf")),
               _b(float("-inf")), NAN_BITS, 1, SIGN | 1, 0x7FEFFFFFFFFFFFFF,
               SIGN | 0x7FEFFFFFFFFFFFFF, _b(3.0), _b(-1e-300), _b(1e300)]
    out = [(y, x) for y in special for x in special]
    for a in (-900, -61, -60, -59, 0, 59, 60, 61, 900):
        for base in (0, 3, -400, 400):
            if abs(base + a) > 1020:
                continue
            for sy in (1.0, -1.0):
                for sx in (1.0, -1.0):
                    y = sy * 2.0 ** (base + a) * 1.25
                    x = sx * 2.0 ** base
                    out.extend([(_b(y), _b(x)), (_b(y), _b(x) + 1)])
    for y in special + [_b(0.75), _b(-0.3)]:
        out.append((y, _b(1.0)))
    for _ in range(300):
        out.append((rng.getrandbits(64), rng.getrandbits(64)))
    for _ in range(500):
        out.append((_b(rng.uniform(-10, 10)), _b(rng.uniform(-10, 10))))
    return list(dict.fromkeys(out))


# ---------------------------------------------------------------------------
# The driver: bits in, bits out, in Vera that calls no library function
# ---------------------------------------------------------------------------

_DRIVER = """\
private fn two_to(@Int -> @Float64)
  requires(@Int.0 >= -1074 && @Int.0 <= 1023)
  ensures(true)
  effects(pure)
{
  if @Int.0 >= 0 then {
    up(1.0, nat_or_zero(int_to_nat(@Int.0)))
  } else {
    down(1.0, nat_or_zero(int_to_nat(0 - @Int.0)))
  }
}
where {
  fn nat_or_zero(@Option<Nat> -> @Nat)
    requires(true)
    ensures(true)
    effects(pure)
  {
    match @Option<Nat>.0 {
      Some(@Nat) -> @Nat.0,
      None -> 0
    }
  }

  fn up(@Float64, @Nat -> @Float64)
    requires(true)
    ensures(true)
    decreases(@Nat.0)
    effects(pure)
  {
    if @Nat.0 == 0 then {
      @Float64.0
    } else {
      up(@Float64.0 * 2.0, @Nat.0 - 1)
    }
  }

  fn down(@Float64, @Nat -> @Float64)
    requires(true)
    ensures(true)
    decreases(@Nat.0)
    effects(pure)
  {
    if @Nat.0 == 0 then {
      @Float64.0
    } else {
      down(@Float64.0 * 0.5, @Nat.0 - 1)
    }
  }
}

private fn decode(@Int -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = if @Int.0 < 0 then {
    @Int.0 + 9223372036854775807 + 1
  } else {
    @Int.0
  };
  let @Int = @Int.0 / 4503599627370496;
  let @Int = @Int.1 % 4503599627370496;
  let @Float64 = if @Int.1 == 2047 then {
    if @Int.0 == 0 then {
      infinity()
    } else {
      nan()
    }
  } else {
    if @Int.1 == 0 then {
      int_to_float(@Int.0) * two_to(-1074)
    } else {
      int_to_float(@Int.0 + 4503599627370496) * two_to(@Int.1 - 1075)
    }
  };
  if @Int.3 < 0 then {
    -@Float64.0
  } else {
    @Float64.0
  }
}

private fn encode(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  if float_is_nan(@Float64.0) then {
    9221120237041090560
  } else {
    if @Float64.0 < 0.0 || @Float64.0 == 0.0 && 1.0 / @Float64.0 < 0.0 then {
      magnitude(-@Float64.0) - 9223372036854775807 - 1
    } else {
      magnitude(@Float64.0)
    }
  }
}
where {
  fn magnitude(@Float64 -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    if float_is_infinite(@Float64.0) then {
      9218868437227405312
    } else {
      if @Float64.0 == 0.0 then {
        0
      } else {
        normal(@Float64.0, 0, 2200)
      }
    }
  }

  fn normal(@Float64, @Int, @Nat -> @Int)
    requires(true)
    ensures(true)
    decreases(@Nat.0)
    effects(pure)
  {
    if @Nat.0 == 0 then {
      0
    } else {
      if @Float64.0 >= 2.0 then {
        normal(@Float64.0 * 0.5, @Int.0 + 1, @Nat.0 - 1)
      } else {
        if @Float64.0 < 1.0 then {
          normal(@Float64.0 * 2.0, @Int.0 - 1, @Nat.0 - 1)
        } else {
          if @Int.0 >= -1022 then {
            (@Int.0 + 1023) * 4503599627370496 + float_to_int((@Float64.0 - 1.0) * 4503599627370496.0)
          } else {
            float_to_int(@Float64.0 * two_to(@Int.0 + 1074))
          }
        }
      }
    }
  }
}

private fn read_int(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match IO.read_line(()) {
    Ok(@String) -> match parse_int(@String.0) {
      Ok(@Int) -> @Int.0,
      Err(@String) -> 0
    },
    Err(@String) -> 0
  }
}

private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    let @Float64 = decode(read_int(()));
    let @Float64 = ARG2;
    IO.print(string_concat(int_to_string(encode(CALL)), "\\n"));
    each(@Nat.0 - 1)
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match int_to_nat(read_int(())) {
    Some(@Nat) -> each(@Nat.0),
    None -> ()
  }
}
"""


def driver(name: str) -> str:
    """The driver of *name*: a count, then each argument's bits a line."""
    if ARITY[name] == 2:
        return (_DRIVER.replace("ARG2", "decode(read_int(()))")
                .replace("CALL", f"{name}(@Float64.1, @Float64.0)"))
    return (_DRIVER.replace("ARG2", "0.0")
            .replace("CALL", f"{name}(@Float64.1)"))


def _signed(b: int) -> int:
    return b - (1 << 64) if b >= (1 << 63) else b


def _stdin(cases: list[tuple[int, ...]]) -> str:
    lines = [str(len(cases))]
    for case in cases:
        lines.extend(str(_signed(b)) for b in case)
    return "\n".join(lines) + "\n"


def _read(stdout: str, count: int) -> list[int]:
    got = [int(line) & 0xFFFFFFFFFFFFFFFF for line in stdout.split("\n") if line]
    assert len(got) == count, (len(got), count, stdout[-300:])
    return got


# ---------------------------------------------------------------------------
# The three runtimes
# ---------------------------------------------------------------------------


@functools.cache
def _compiled(name: str):
    compiled = pipeline.compile(driver(name), file=f"maths_{name}.vera")
    assert compiled.ok, compiled
    return compiled.result


def native(name: str, cases: list[tuple[int, ...]]) -> list[int]:
    ran = pipeline.run(_compiled(name), stdin=_stdin(cases), budget_s=600)
    return _read(ran.execution.stdout, len(cases))


def browser(name: str, cases: list[tuple[int, ...]], tmp: Path) -> list[int]:
    wasm = tmp / f"maths_{name}.wasm"
    wasm.write_bytes(_compiled(name).wasm_bytes)
    proc = run_harness(wasm, stdin=_stdin(cases), timeout=600)
    assert proc.returncode == 0, proc.stderr
    result = json.loads(proc.stdout)
    assert not result.get("error"), result
    return _read(result["stdout"], len(cases))


def wasi(name: str, cases: list[tuple[int, ...]]) -> list[int]:
    """The driver as a WASI component under the built-in WASI 0.2 host,
    handed its stdin as bytes (a component left to inherit stdin reads the
    process's descriptor 0, which a test worker holds empty)."""
    ran = execute_wasi_p2(_compiled(name), stdin=_stdin(cases).encode("utf-8"))
    return _read(ran.stdout, len(cases))


def oracle(name: str, case: tuple[int, ...]) -> int:
    """FDLIBM in Python, every NaN as the driver prints one."""
    result = fdlibm.FUNCTIONS[name](*(fdlibm.from_bits(b) for b in case))
    return NAN_BITS if result != result else fdlibm.bits(result)


@functools.cache
def _results(name: str, tmp: str) -> dict[str, list[int]]:
    cases = inputs(name)
    out = {"native": native(name, cases), "wasi": wasi(name, cases)}
    if HAS_EXNREF:
        out["browser"] = browser(name, cases, Path(tmp))
    return out


@pytest.fixture(scope="module")
def results_dir(tmp_path_factory: pytest.TempPathFactory) -> str:
    return str(tmp_path_factory.mktemp("maths_in_module"))


def _differences(name: str, got: list[int]) -> list[str]:
    return [f"{name}{tuple(hex(b) for b in case)}: {g:#x} != {want:#x}"
            for case, g in zip(inputs(name), got, strict=True)
            if g != (want := oracle(name, case))]


@pytest.mark.parametrize("name", sorted(ARITY))
def test_every_host_computes_the_same_bits(name: str, results_dir: str) -> None:
    """The native runtime, the WASI component and (where Node can run the
    harness) the browser runtime agree on every input, as 64 bits."""
    got = _results(name, results_dir)
    native_bits = got["native"]
    for host, bits_ in got.items():
        bad = [i for i, (a, b) in enumerate(zip(native_bits, bits_, strict=True)) if a != b]
        assert not bad, (host, [(inputs(name)[i], native_bits[i], bits_[i]) for i in bad[:5]])


@needs_node
def test_the_browser_leg_ran(results_dir: str) -> None:
    assert all("browser" in _results(n, results_dir) for n in ARITY)


@pytest.mark.parametrize("name", sorted(ARITY))
def test_every_result_is_fdlibm_s(name: str, results_dir: str) -> None:
    """The first oracle: FDLIBM transliterated, bit for bit."""
    bad = _differences(name, _results(name, results_dir)["native"])
    assert not bad, bad[:10]


# ---------------------------------------------------------------------------
# A NaN argument as its own bits
# ---------------------------------------------------------------------------
#
# The driver's `decode` builds a NaN with `nan()`, whatever bits it reads,
# so the functions above only ever see one NaN, whose high word alone says
# NaN.  FDLIBM tells a NaN from an infinity by the low word too (`s_atan.c`
# and `e_atan2.c` test `ix==0x7ff00000 && low!=0`), so these probes take the
# argument as a `Float64` the host passes in with its bits intact: NaNs
# whose only non-zero payload word is the low one, the high one, or both,
# of either sign, in each argument of `atan2` beside a number.

PAYLOAD_NANS = [
    0x7FF0000000000001, 0xFFF0000000000001, 0x7FF00000FFFFFFFF,
    0x7FF0000100000000, 0xFFF8000000000000, 0x7FF8000000000001,
    0x7FFFFFFFFFFFFFFF,
]


def _payload_cases(name: str) -> list[tuple[int, ...]]:
    if ARITY[name] == 1:
        return [(b,) for b in PAYLOAD_NANS]
    others = [_b(1.0), _b(-2.0), 0, SIGN, _b(float("inf")), _b(float("-inf"))]
    return ([(n, o) for n in PAYLOAD_NANS for o in others]
            + [(o, n) for n in PAYLOAD_NANS for o in others]
            + [(n, n) for n in PAYLOAD_NANS])


@functools.cache
def _probes():
    params = {1: "@Float64", 2: "@Float64, @Float64"}
    args = {1: "@Float64.0", 2: "@Float64.1, @Float64.0"}
    source = "\n".join(
        f"public fn probe_{name}({params[n]} -> @Float64)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  {name}({args[n]})\n}}\n"
        for name, n in sorted(ARITY.items()))
    compiled = pipeline.compile(source, file="maths_nan_probes.vera")
    assert compiled.ok, compiled
    return compiled.result


@pytest.mark.parametrize("name", sorted(ARITY))
def test_a_nan_argument_s_own_bits_reach_the_function(name: str) -> None:
    """The first oracle on each payload case, the argument's bits as given:
    a NaN where FDLIBM gives one (any NaN), the same bits elsewhere."""
    bad = []
    for case in _payload_cases(name):
        ran = pipeline.run(_probes(), f"probe_{name}",
                           [fdlibm.from_bits(b) for b in case])
        assert ran.execution is not None, (case, ran)
        value = ran.execution.value
        assert isinstance(value, float)
        got = NAN_BITS if value != value else fdlibm.bits(value)
        if got != oracle(name, case):
            bad.append((tuple(hex(b) for b in case), hex(got)))
    assert not bad, bad


# ---------------------------------------------------------------------------
# The second oracle: decimal, to well past 53 bits
# ---------------------------------------------------------------------------

_PREC = 420  # digits: a reduction of 2^1024 by pi/2 keeps ~110 after it


@functools.cache
def _pi(prec: int) -> Decimal:
    """Pi to *prec* digits (the `decimal` documentation's series)."""
    with localcontext() as ctx:
        ctx.prec = prec + 5
        three = Decimal(3)
        lasts, t, s, n, na, d, da = 0, three, 3, 1, 0, 0, 24
        while s != lasts:
            lasts = s
            n, na = n + na, na + 8
            d, da = d + da, da + 32
            t = (t * n) / d
            s += t
        return +s


def _sin_cos(x: Decimal) -> tuple[Decimal, Decimal]:
    """sin and cos of *x*, reduced by pi/2 with every digit kept."""
    half_pi = _pi(_PREC) / 2
    k = (x / half_pi).to_integral_value()
    r = x - k * half_pi
    term, s, i = r, r, 1
    while abs(term) > Decimal(10) ** -(_PREC):
        term = -term * r * r / ((2 * i) * (2 * i + 1))
        s += term
        i += 1
    term, c, i = Decimal(1), Decimal(1), 1
    while abs(term) > Decimal(10) ** -(_PREC):
        term = -term * r * r / ((2 * i - 1) * (2 * i))
        c += term
        i += 1
    quadrant = int(k % 4)
    return [(s, c), (c, -s), (-s, -c), (-c, s)][quadrant]


def _atan(x: Decimal) -> Decimal:
    """atan of *x*, halving the angle until the series is short."""
    if x < 0:
        return -_atan(-x)
    if x > 1:
        return _pi(_PREC) / 2 - _atan(1 / x)
    halvings = 0
    while x > Decimal("0.01"):
        x = x / (1 + (1 + x * x).sqrt())
        halvings += 1
    term, s, i = x, x, 1
    while abs(term) > Decimal(10) ** -(_PREC):
        term = -term * x * x
        s += term / (2 * i + 1)
        i += 1
    return s * (2 ** halvings)


def reference(name: str, args: tuple[float, ...]) -> Decimal:
    """The exact value of *name* at *args*, to `_PREC` digits."""
    with localcontext() as ctx:
        ctx.prec = _PREC
        x = Decimal(args[0])
        if name == "log":
            return x.ln()
        if name == "log2":
            return x.ln() / Decimal(2).ln()
        if name == "log10":
            return x.log10()
        if name in ("sin", "cos", "tan"):
            s, c = _sin_cos(x)
            return {"sin": s, "cos": c, "tan": s / c if c else Decimal(0)}[name]
        if name == "atan":
            return _atan(x)
        if name in ("asin", "acos"):
            asin = (_pi(_PREC) / 2 * (1 if x > 0 else -1) if abs(x) == 1
                    else _atan(x / (1 - x * x).sqrt()))
            return asin if name == "asin" else _pi(_PREC) / 2 - asin
        # atan2(y, x).  The signs are the sign bits, a zero's included:
        # atan2(-0.0, -1.0) is -pi.
        y, x2 = x, Decimal(args[1])
        y_negative = fdlibm.bits(args[0]) >> 63 == 1
        x_negative = fdlibm.bits(args[1]) >> 63 == 1
        if y == 0:
            return (-_pi(_PREC) if y_negative else _pi(_PREC)) if x_negative else Decimal(0)
        if x2 == 0:
            return _pi(_PREC) / 2 * (-1 if y_negative else 1)
        if not x_negative:
            return _atan(y / x2)
        if not y_negative:
            return _atan(y / x2) + _pi(_PREC)
        return _atan(y / x2) - _pi(_PREC)


def ulps_off(got: float, exact: Decimal) -> Decimal:
    """|got - exact| in units of got's last place (the gap from |got| to the
    next Float64 away from zero, or below it at a power of two)."""
    with localcontext() as ctx:
        ctx.prec = _PREC
        mag = abs(got)
        up = fdlibm.from_bits(fdlibm.bits(mag) + 1)
        gap = Decimal(up) - Decimal(mag)
        if fdlibm.bits(mag) & 0x000FFFFFFFFFFFFF == 0 and mag != 0.0:
            down = fdlibm.from_bits(fdlibm.bits(mag) - 1)
            gap = min(gap, Decimal(mag) - Decimal(down))
        return abs(Decimal(got) - exact) / gap


def _finite_sample(name: str, size: int) -> list[tuple[int, ...]]:
    rng = random.Random(f"reference-{name}")
    finite = []
    for case in inputs(name):
        args = [fdlibm.from_bits(b) for b in case]
        if not all(a == a and abs(a) != float("inf") for a in args):
            continue
        result = fdlibm.FUNCTIONS[name](*args)
        if result != result or abs(result) == float("inf") or result == 0.0:
            continue
        finite.append(case)
    return rng.sample(finite, min(size, len(finite)))


#: The error bound each function is held to, in ulps (spec section 9.6.10).
#: Below one ulp where FDLIBM states it (`log` in `e_log.c`, `tan` in 5.3's
#: release notes, `sin` and `cos` as its aim for its major functions), and
#: for `asin`, `acos` and `atan`, which FDLIBM states nothing for and which
#: measure below one ulp on every input here.  `log10` and `atan2` measure
#: past one ulp (1.24 at `log10(0.9999990463256836)`, 1.11 at
#: `atan2(-6.8992934741827465, -1.670234951629535)`; both FDLIBM's own
#: results, which the first oracle confirms bit for bit), so they and
#: `log2`, whose formula adds two roundings, are held to two.
BOUND = {name: Decimal(1) for name in ARITY} | {
    "log2": Decimal(2), "log10": Decimal(2), "atan2": Decimal(2)}


#: Inputs where FDLIBM is more than one ulp from the exact value, as the
#: spec names them: the port gives FDLIBM's result there, not a better one.
PAST_ONE_ULP = {
    "log10": (0.9999990463256836,),
    "atan2": (-6.8992934741827465, -1.670234951629535),
}


@pytest.mark.parametrize("name", sorted(ARITY))
def test_every_result_is_within_fdlibm_s_bound(name: str, results_dir: str) -> None:
    """The second oracle: a sample of each function's finite results, the
    port's own bits, against the exact value."""
    got = dict(zip(inputs(name), _results(name, results_dir)["native"], strict=True))
    worst = Decimal(0)
    for case in _finite_sample(name, 600):
        value = fdlibm.from_bits(got[case])
        off = ulps_off(value, reference(name, tuple(fdlibm.from_bits(b) for b in case)))
        assert off < BOUND[name], (name, case, value, off)
        worst = max(worst, off)
    assert worst > 0


@pytest.mark.parametrize("name", sorted(PAST_ONE_ULP))
def test_repro_the_port_keeps_fdlibm_s_error_past_one_ulp(name: str) -> None:
    """Where FDLIBM is more than one ulp off, the port gives FDLIBM's bits,
    and they are more than one ulp off: the port is FDLIBM, not a better
    function, which is what makes it one result on every host."""
    args = PAST_ONE_ULP[name]
    case = tuple(fdlibm.bits(a) for a in args)
    [got] = native(name, [case])
    assert got == oracle(name, case)
    off = ulps_off(fdlibm.from_bits(got), reference(name, args))
    assert 1 < off < BOUND[name], off


# ---------------------------------------------------------------------------
# Red first: what main computed, one input per function the hosts split on
# ---------------------------------------------------------------------------

#: For each function the native runtime and Node gave different bits on
#: before this change (spec section 9.6.10), one such input, as bits, and
#: the FDLIBM result every host now gives.
SPLIT_ON_MAIN: dict[str, tuple[tuple[int, ...], int]] = {
    "acos": ((0x3FE0000000000000,), 0x3FF0C152382D7366),
    "asin": ((0x3FE0000000000000,), 0x3FE0C152382D7366),
    "atan": ((0x3FE0000000000000,), 0x3FDDAC670561BB4F),
    "atan2": ((0x4008000000000000, 0xC000000000000000), 0x400145385FA3AF72),
    "cos": ((0x408F400000000000,), 0x3FE1FF026793F1BC),
    "log": ((0x3FE61479FFFFFFFF,), 0xBFD7BF846F0FFCE7),
    "log10": ((0x400921FB54442D18,), 0x3FDFD14DB31BA3BA),
    "log2": ((0x3FE6A09BFFFFFFFF,), 0xBFE00004E5BF0CA3),
    "sin": ((0x4010000000000000,), 0xBFE837B9DDDC1EAE),
    "tan": ((0x3FF0000000000000,), 0x3FF8EB245CBEE3A6),
}


@pytest.mark.parametrize("name", sorted(SPLIT_ON_MAIN))
def test_repro_an_input_the_hosts_split_on_is_one_result(name: str, tmp_path: Path) -> None:
    case, want = SPLIT_ON_MAIN[name]
    assert oracle(name, case) == want
    assert native(name, [case]) == [want]
    assert wasi(name, [case]) == [want]
    if HAS_EXNREF:
        assert browser(name, [case], tmp_path) == [want]


# ---------------------------------------------------------------------------
# log2's powers of two, and log10's powers of ten
# ---------------------------------------------------------------------------


def test_repro_log2_of_every_power_of_two_is_its_exponent(results_dir: str) -> None:
    """Spec section 9.6.10: log2(2^k) == k for every k from -1074 to 1023."""
    got = dict(zip(inputs("log2"), _results("log2", results_dir)["native"], strict=True))
    for k in range(-1074, 1024):
        p = _b(2.0 ** k) if k >= -1022 else 1 << (k + 1074)
        assert got[(p,)] == _b(float(k)), k


def test_repro_log10_of_a_power_of_ten_is_its_exponent() -> None:
    """FDLIBM's stated case: log10(10^n) == n for n from 0 to 22."""
    cases = [(_b(float(10 ** n)),) for n in range(23)]
    assert native("log10", cases) == [_b(float(n)) for n in range(23)]


# ---------------------------------------------------------------------------
# No host maths left
# ---------------------------------------------------------------------------

_ALL_TEN = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(string_concat(float_to_string(log(2.0) + log2(3.0) + log10(4.0) + sin(5.0) + cos(6.0) + tan(7.0) + asin(0.25) + acos(0.5) + atan(8.0) + atan2(1.0, 2.0)), "\\n"));
  ()
}
"""

#: The ten summed in the order `_ALL_TEN` adds them, each FDLIBM's.
_ALL_TEN_ARGS = [("log", 2.0), ("log2", 3.0), ("log10", 4.0), ("sin", 5.0),
                 ("cos", 6.0), ("tan", 7.0), ("asin", 0.25), ("acos", 0.5),
                 ("atan", 8.0)]


def _all_ten_value() -> float:
    total = 0.0
    for name, arg in _ALL_TEN_ARGS:
        total = total + fdlibm.FUNCTIONS[name](arg) if total else fdlibm.FUNCTIONS[name](arg)
    return total + fdlibm.atan2(1.0, 2.0)


def test_repro_a_module_calling_all_ten_imports_no_maths() -> None:
    compiled = pipeline.compile(_ALL_TEN, file="all_ten.vera")
    assert compiled.ok, compiled
    imports = [line for line in compiled.result.wat.splitlines() if "(import " in line]
    named = {name for name in ARITY for line in imports if f'"{name}"' in line}
    assert named == set(), imports
    assert pipeline.run(compiled).execution.stdout == repr(_all_ten_value()) + "\n"


def test_repro_the_wasi_target_compiles_and_runs_all_ten(tmp_path: Path) -> None:
    source = tmp_path / "all_ten.vera"
    source.write_text(_ALL_TEN, encoding="utf-8")
    ran = pipeline.cli("run", "--target", "wasi-p2", source, budget_s=600)
    assert ran.returncode == 0, ran.stderr[-2000:]
    assert ran.stdout == repr(_all_ten_value()) + "\n"


#: FDLIBM's two notices, each line as its files carry it.
_NOTICES = (
    ("Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.",
     "Developed at SunSoft, a Sun Microsystems, Inc. business.",
     "Permission to use, copy, modify, and distribute this",
     "software is freely granted, provided that this notice",
     "is preserved."),
    ("Copyright 2004 Sun Microsystems, Inc.  All Rights Reserved.",
     "Permission to use, copy, modify, and distribute this",
     "software is freely granted, provided that this notice",
     "is preserved."),
)


@pytest.mark.parametrize("path", ["THIRD_PARTY_LICENSES.md", "vera/library/math.vera",
                                  "tests/maths_fdlibm_oracle.py"])
def test_each_file_derived_from_fdlibm_carries_its_notices(path: str) -> None:
    """The port, the oracle and the licence file each carry both notices,
    line for line, in order; and the packaging names the licence file, so
    both archives carry it (`scripts/check_distribution.py` requires it)."""
    import tomllib

    lines = [line.strip().lstrip("-").strip()
             for line in (ROOT / path).read_text(encoding="utf-8").splitlines()]
    lines = [line for line in lines if line]
    for notice in _NOTICES:
        starts = [i for i, line in enumerate(lines) if line == notice[0]]
        assert any(lines[i:i + len(notice)] == list(notice) for i in starts), (path, notice[0])
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    assert "THIRD_PARTY_LICENSES.md" in data["project"]["license-files"]


def test_repro_no_host_binds_a_maths_import() -> None:
    from vera.builtins import HOST_IMPORTS
    assert not [row for row in HOST_IMPORTS if row.name in ARITY]
    runtime = (ROOT / "vera" / "browser" / "runtime.mjs").read_text(encoding="utf-8")
    assert "Math.sin" not in runtime and "Math.log" not in runtime
    assert not (ROOT / "vera" / "runtime" / "math.py").exists()


#: The functions `math.vera` declares at the top level, read off its text.
_MATH_FILE_FNS = frozenset(re.findall(
    r"^(?:private|public) fn (\w+)\(",
    (ROOT / "vera" / "library" / "math.vera").read_text(encoding="utf-8"),
    re.MULTILINE))


def _injected(source: str) -> frozenset[str]:
    """The names of the library functions a program is compiled with."""
    from vera import ast as vast
    from vera.prelude import prelude_declarations

    checked = pipeline.check(source)
    assert checked.ok, [d.description for d in checked.errors]
    decls, _buffer = prelude_declarations(checked.program)
    return frozenset(t.decl.name for t in decls if isinstance(t.decl, vast.FnDecl))


@pytest.mark.parametrize(("body", "ret", "demands"), [
    pytest.param("abs(0 - 3)", "Nat", False, id="no_maths"),
    pytest.param("sin(1.0)", "Float64", True, id="sin"),
    pytest.param("atan2(1.0, 2.0)", "Float64", True, id="atan2"),
    pytest.param("array_length(array_map([1.0], fn(@Float64 -> @Float64) effects(pure)"
                 " { log10(@Float64.0) }))", "Int", True, id="log10_in_a_closure"),
])
def test_repro_only_a_program_that_names_a_maths_function_compiles_the_file(
        body: str, ret: str, demands: bool) -> None:
    """At 8c57b773 every program was compiled with the whole of `math.vera`
    (about 1,500 lines parsed, bound and checked per program, nine times
    the time of a trivial program's compile), because the file had no
    demand gate as `json`, `html` and `markdown` do."""
    source = (f"public fn main(-> @{ret})\n  requires(true)\n  ensures(true)\n"
              f"  effects(pure)\n{{\n  {body}\n}}\n")
    injected = _injected(source)
    assert {"vera_rem_pio2", "vera_k_sin"} <= _MATH_FILE_FNS
    if demands:
        assert _MATH_FILE_FNS <= injected
    else:
        assert not (_MATH_FILE_FNS & injected), sorted(_MATH_FILE_FNS & injected)


# ---------------------------------------------------------------------------
# The library's own names: a program may not reach them
# ---------------------------------------------------------------------------

def _refused(checked: object, name: str) -> None:
    """*checked* is refused with E154 naming *name*, and nothing else."""
    assert not checked.ok  # type: ignore[attr-defined]
    found = [(d.error_code, d.description)
             for d in checked.diagnostics]  # type: ignore[attr-defined]
    assert found == [
        ("E154", f"Function name '{name}' is reserved for the library.")], found


@pytest.mark.parametrize("name", ["vera_float64_bits", "vera_k_sin"])
def test_a_program_cannot_call_a_library_name(name: str) -> None:
    """The bits conversion (a registry row) and a shared helper (a library
    function) are the library's: a program calling either is E154."""
    head = ("public fn f(@Int -> @Int)" if name == "vera_float64_bits"
            else "public fn f(@Int -> @Float64)")
    arg = "1.0" if name == "vera_float64_bits" else "1.0, 0.0, 0"
    source = (f"{head}\n  requires(true)\n  ensures(true)\n"
              f"  effects(pure)\n{{\n  {name}({arg})\n}}\n")
    _refused(pipeline.check(source, file="reach.vera"), name)


@pytest.mark.parametrize(
    "name", ["vera_float64_bits", "vera_k_sin", "vera_not_in_the_library"])
def test_a_program_cannot_declare_a_library_name(name: str) -> None:
    """A registry row's name, a library function's, and a `vera_` name
    nothing holds are each E154 to declare."""
    source = (f"public fn {name}(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
              f"  effects(pure)\n{{\n  @Int.0\n}}\n")
    _refused(pipeline.check(source, file="declare.vera"), name)


def test_the_library_names_are_no_built_ins() -> None:
    """The two bits conversions are registry rows `vera builtins` does
    not list, and the shared helpers are not built-ins at all."""
    from vera.builtins import BUILTINS, listed_builtins
    rows = sorted(n for n in BUILTINS if n.startswith("vera_"))
    assert rows == ["vera_float64_bits", "vera_float64_from_bits"]
    assert not [n for n in listed_builtins() if n.startswith("vera_")]
    assert "vera_k_sin" in _MATH_FILE_FNS


# ---------------------------------------------------------------------------
# Cost: what a call allocates
# ---------------------------------------------------------------------------


def _work(call: str) -> dict[str, int]:
    source = ("public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
              f"  effects(<IO>)\n{{\n  IO.print(float_to_string({call}));\n  ()\n}}\n")
    old = os.environ.get("VERA_WORK_COUNTERS")
    os.environ["VERA_WORK_COUNTERS"] = "1"
    try:
        compiled = pipeline.compile(source, file="work.vera")
    finally:
        if old is None:
            del os.environ["VERA_WORK_COUNTERS"]
        else:
            os.environ["VERA_WORK_COUNTERS"] = old
    assert compiled.ok, compiled
    return pipeline.run(compiled, "main").execution.work


#: What `float_to_string` of the result allocates, measured on a call of
#: no maths function, which every count below includes.
def _baseline() -> int:
    return _work("0.5")["alloc_calls"]


@pytest.mark.parametrize("call", ["log(3.5)", "log2(3.5)", "log10(3.5)", "sin(3.5)",
                                  "cos(3.5)", "tan(3.5)", "asin(0.75)", "acos(0.75)",
                                  "atan(3.5)", "atan2(3.5, 1.5)", "sin(1000000.0)"])
def test_an_ordinary_call_allocates_nothing(call: str) -> None:
    """No path short of `__kernel_rem_pio2` allocates: every working value
    is a local."""
    assert _work(call)["alloc_calls"] == _baseline()


#: The huge-argument path's working arrays, over the baseline: one `sin`,
#: `cos` or `tan` of a value past 2^19 pi/2 builds the argument's 24-bit
#: pieces (`tx`), `iq` term by term as the C fills it, the final `q`
#: reversed, and the result's tuple; `f`, the first `q` and `fq` are
#: functions of their index and allocate nothing.  How many blocks depends
#: on the argument (how many terms `iq` takes, and how many the argument's
#: own pieces are): 1e22 builds 18 blocks (752 bytes), 3e12 builds 13.
HUGE_PATH_ALLOCATIONS: dict[str, int] = {
    "sin(10000000000000000000000.0)": 18,
    "cos(10000000000000000000000.0)": 18,
    "tan(10000000000000000000000.0)": 18,
    "sin(3000000000000.0)": 13,
}


@pytest.mark.parametrize("call", sorted(HUGE_PATH_ALLOCATIONS))
def test_the_huge_argument_path_allocates_what_it_states(call: str) -> None:
    assert _work(call)["alloc_calls"] - _baseline() == HUGE_PATH_ALLOCATIONS[call]
