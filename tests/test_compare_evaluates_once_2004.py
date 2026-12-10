"""The class instrument for #2004: a lowering evaluates each operand once.

`compare(a, b)` was lowered (code generation's Pass 1.6) to an if-chain over
copies of its operand expressions, `if a < b then Less else if a == b then
Equal else Greater`, and #1978 added two tests on `Float64` operands, so an
operand that performs an effect performed it once per test the path reached:
once on `Less`, up to four times on a NaN.  A call evaluates its arguments
once, left to right (spec §4.1, §9.8.3).  `compare` now evaluates `a` into
a local, then `b` into another, and the chain reads the locals
(`CallsHandlersMixin._translate_compare`).

The class is every source-level lowering that places an operand expression
more than once.  Enumerated from the code: Pass 1.6 rewrites two ability
operations, `eq` (to `a == b`, each operand once) and `compare`;
`vera/lowering.py` holds one desugaring, `compare_desugar`; `show` and
`hash` lower at the call, over composites by a walk of the value's layout;
`==` and `!=` over a data type call its derived equality; the ordering
operators over a `String` call a helper; `min`, `max`, `clamp` and
`float_clamp` are inlined.  Each is a cell below whose operands print a
marker: the count of each marker is exactly one and the order is left then
right.  `compare` is crossed with its operand type, its result (the NaN
results on `Float64` among them) and which operand carries the effect.  A
data type has no `Ord` (spec §9.8.1: `compare` on one is E242), so no cell
compares one.

The operands are no longer copied, so they are not re-indexed either: each
is translated in the environment it was written in, and the locals are
bound under names no program spells.  The slot cells prove it with operands
over two slots of the operands' own type, swapped and combined.
"""

from __future__ import annotations

import itertools
import json
import shutil
import subprocess
from pathlib import Path

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/calls_handlers.py",
    "vera/wasm/calls.py",
    "vera/codegen/core.py",
    "vera/lowering.py",
])

FILE = "once.vera"
ROOT = Path(__file__).parent.parent

BYTE = ("private fn byte(@Byte -> @Byte)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        "{\n  @Byte.0\n}\n\n")

CODE = BYTE + ("private fn code(@Ordering -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        "{\n  match @Ordering.0 { Less -> 0, Equal -> 1, Greater -> 2 }\n}\n\n")


def markers(ty: str) -> str:
    """`l` and `r`, each printing its marker and returning its argument."""
    return "".join(
        f"private fn {n}(@{ty} -> @{ty})\n"
        f"  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
        f"{{\n  IO.print(\"{n.upper()}\");\n  @{ty}.0\n}}\n\n"
        for n in ("l", "r"))


def main(body: str) -> str:
    return ("public fn main(@Unit -> @Unit)\n"
            "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
            f"{{\n{body}  IO.print(\"\\n\")\n}}\n")


# =====================================================================
# compare: operand type x result x the operand carrying the effect
# =====================================================================

LESS, EQUAL, GREATER = 0, 1, 2

#: Per type, operand pairs giving each result, as literals.
PAIRS: dict[str, dict[str, tuple[str, str, int]]] = {
    "Int": {"less": ("1", "2", LESS), "equal": ("2", "2", EQUAL),
            "greater": ("3", "2", GREATER)},
    "Nat": {"less": ("1", "2", LESS), "equal": ("2", "2", EQUAL),
            "greater": ("3", "2", GREATER)},
    # A `Byte` literal is written through `byte`, which types it: an `Int`
    # literal beside a `Byte` call's result is refused (E241).
    "Byte": {"less": ("byte(1)", "byte(2)", LESS),
             "equal": ("byte(2)", "byte(2)", EQUAL),
             "greater": ("byte(3)", "byte(2)", GREATER)},
    "String": {"less": ('"a"', '"b"', LESS), "equal": ('"b"', '"b"', EQUAL),
               "greater": ('"c"', '"b"', GREATER)},
    "Float64": {"less": ("1.0", "2.0", LESS), "equal": ("2.0", "-2.0 * -1.0", EQUAL),
                "greater": ("3.0", "2.0", GREATER),
                "zeros": ("0.0", "-0.0", EQUAL),
                "nan-left": ("nan()", "2.0", GREATER),
                "nan-right": ("2.0", "nan()", LESS),
                "nan-both": ("nan()", "-nan()", EQUAL)},
}
CARRIERS = ("left", "right", "both")
CELLS = [(ty, result, carrier)
         for ty, results in PAIRS.items()
         for result in results
         for carrier in CARRIERS]


def compare_program(ty: str, result: str, carrier: str) -> str:
    a, b, _ = PAIRS[ty][result]
    if carrier in ("left", "both"):
        a = f"l({a})"
    if carrier in ("right", "both"):
        b = f"r({b})"
    return markers(ty) + CODE + main(
        f"  let @Ordering = compare({a}, {b});\n"
        f"  IO.print(\"|\");\n"
        f"  IO.print(int_to_string(code(@Ordering.0)));\n")


def expected(ty: str, result: str, carrier: str) -> str:
    marks = {"left": "L", "right": "R", "both": "LR"}[carrier]
    return f"{marks}|{PAIRS[ty][result][2]}\n"


@pytest.mark.parametrize(("ty", "result", "carrier"), CELLS,
                         ids=[f"{t}-{r}-{c}" for t, r, c in CELLS])
def test_compare_evaluates_each_operand_once(
        ty: str, result: str, carrier: str) -> None:
    ran = pipeline.run(compare_program(ty, result, carrier), file=FILE)
    assert ran.stdout == expected(ty, result, carrier)


# =====================================================================
# The other members of the class
# =====================================================================

VALUES = {"Int": "3", "Nat": "4", "Byte": "7", "Float64": "2.5",
          "String": '"x"', "Bool": "true", "Option<Int>": "Some(3)",
          "P": 'P(1, "a")'}

#: Each member, the types it is a member at, and its result type.
MEMBERS: tuple[tuple[str, tuple[str, ...], str], ...] = (
    ("eq(l({v}), r({v}))", tuple(VALUES), "Bool"),
    ("l({v}) == r({v})", tuple(VALUES), "Bool"),
    ("l({v}) != r({v})", tuple(VALUES), "Bool"),
    ("l({v}) < r({v})", ("Int", "Nat", "Byte", "Float64", "String"), "Bool"),
    ("l({v}) <= r({v})", ("Int", "Nat", "Byte", "Float64", "String"), "Bool"),
    ("l({v}) > r({v})", ("Int", "Nat", "Byte", "Float64", "String"), "Bool"),
    ("l({v}) >= r({v})", ("Int", "Nat", "Byte", "Float64", "String"), "Bool"),
    ("show(l({v}))", tuple(VALUES), "String"),
    ("hash(l({v}))", tuple(VALUES), "Int"),
    ("min(l({v}), r({v}))", ("Int",), "Int"),
    ("max(l({v}), r({v}))", ("Int",), "Int"),
    ("clamp(l({v}), r({v}), 9)", ("Int",), "Int"),
    ("float_clamp(l({v}), r({v}), 9.0)", ("Float64",), "Float64"),
)
MEMBER_CELLS = [(expr, ty, rt) for expr, tys, rt in MEMBERS for ty in tys]


@pytest.mark.parametrize(("expr", "ty", "rt"), MEMBER_CELLS,
                         ids=[f"{e.split('(')[0] or e.split()[1]}-{t}"
                              .replace(" ", "")
                              for e, t, _ in MEMBER_CELLS])
def test_every_member_evaluates_each_operand_once(
        expr: str, ty: str, rt: str) -> None:
    text = expr.format(v=VALUES[ty])
    source = ("private data P { P(Int, String) }\n\n" + markers(ty)
              + main(f"  let @{rt} = {text};\n  IO.print(\"|\");\n"))
    ran = pipeline.run(source, file=FILE)
    marks = "LR" if "r(" in expr else "L"
    assert ran.stdout == f"{marks}|\n", (expr, ty)


# =====================================================================
# The operands keep their own slot references
# =====================================================================

SLOT_CASES: tuple[tuple[str, int, int, int], ...] = (
    # (expression over @Int.1 and @Int.0, @Int.1's value, @Int.0's, result)
    ("compare(@Int.1, @Int.0)", 7, 3, GREATER),
    ("compare(@Int.0, @Int.1)", 7, 3, LESS),
    ("compare(@Int.1 - @Int.0, @Int.0)", 7, 3, GREATER),
    ("compare(@Int.0, @Int.1 - @Int.0)", 7, 3, LESS),
    ("compare(@Int.1 - @Int.0, @Int.0 * 2)", 7, 3, LESS),
    ("compare(@Int.0 * 2, @Int.1 - @Int.0)", 7, 3, GREATER),
    ("compare(@Int.1 - @Int.0, @Int.1 - 3)", 7, 3, EQUAL),
    ("compare(code(compare(@Int.1, @Int.0)), @Int.0 - 1)", 7, 3, EQUAL),
    ("compare(@Int.0 - 1, code(compare(@Int.0, @Int.1)))", 7, 3, GREATER),
    ("compare({ let @Int = @Int.1 - @Int.0; @Int.0 + @Int.1 }, @Int.1 + 4)",
     7, 3, LESS),
)


@pytest.mark.parametrize(("expr", "x", "y", "result"), SLOT_CASES,
                         ids=[c[0] for c in SLOT_CASES])
def test_the_operands_read_their_own_slots(
        expr: str, x: int, y: int, result: int) -> None:
    source = CODE + (
        "public fn f(@Int, @Int -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  code({expr})\n}}\n")
    assert pipeline.run(source, "f", [x, y], file=FILE).value == result


def test_a_string_operand_survives_the_other_operands_allocation() -> None:
    """The left operand's `String` is rooted while the right one, which
    allocates, is evaluated (run under eager collection by CI's eager-GC
    job too)."""
    source = CODE + markers("String") + main(
        "  let @Ordering = compare(l(string_concat(\"ab\", \"c\")),"
        " r(string_repeat(\"ab\", 64)));\n"
        "  IO.print(int_to_string(code(@Ordering.0)));\n")
    assert pipeline.run(source, file=FILE).stdout == "LR2\n"


# =====================================================================
# The reported instance
# =====================================================================

REPRO = """\
private fn next(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<State<Int>>)
{
  State.put(State.get(()) + 10);
  State.get(())
}

private fn run(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<State<Int>>)
{
  let @Ordering = compare(next(()), 5);
  State.get(())
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Int = handle[State<Int>](@Int = 0) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) } with @Int = @Int.0
  } in {
    run(())
  };
  IO.print(int_to_string(@Int.0));
  IO.print("\\n")
}
"""


def test_repro_compare_runs_a_state_operand_once() -> None:
    """#2004: `compare(next(()), 5)` left the cell at `20`, two evaluations
    of `next`; one leaves it at `10`."""
    assert pipeline.run(REPRO, file=FILE).stdout == "10\n"


def test_repro_compare_prints_a_greater_operand_once() -> None:
    """`compare(f(5), 3)` printed its marker twice, `compare(f(1), 3)`
    once."""
    for a, out in (("5", "L|2\n"), ("1", "L|0\n")):
        source = markers("Int") + CODE + main(
            f"  let @Ordering = compare(l({a}), 3);\n"
            "  IO.print(\"|\");\n"
            "  IO.print(int_to_string(code(@Ordering.0)));\n")
        assert pipeline.run(source, file=FILE).stdout == out


def nested_compare(ty: str, zero: str, depth: int) -> str:
    """A body whose `compare` operand holds a `compare`, *depth* deep."""
    expr = f"@{ty}.0"
    for _ in range(depth):
        expr = (f"match compare({expr}, {zero}) {{ Less -> 1{zero[1:]}, "
                f"Equal -> 2{zero[1:]}, Greater -> 3{zero[1:]} }}")
    return (f"public fn f(@{ty} -> @{ty})\n"
            f"  requires(true)\n  ensures(@{ty}.result > {zero})\n"
            f"  effects(pure)\n{{\n  {expr}\n}}\n")


@pytest.mark.parametrize("ty, zero", [("Float64", "0.0"), ("Int", "0")])
def test_repro_the_verifier_translates_each_compare_operand_once(
    monkeypatch: pytest.MonkeyPatch, ty: str, zero: str,
) -> None:
    """The verifier's `compare` chain translated a copy of each operand per
    test: a `Float64` left operand five times (twice on `main`, the probe
    for its sort and three times on an `Int`), so an operand holding a
    `compare` cost time exponential in the nesting's depth (6 levels of
    `Float64` took 13 s to verify, 7 more than 60).  Each operand is now
    translated once, as code generation evaluates it once, so the work
    grows by the same count at every level: the `@T` references the
    verifier translates (the parameter at the bottom of the nest and the
    result in the contract) number `4, 6, 8, ...` at depths `1, 2, 3, ...`;
    on the copied chain a `Float64` nest read 20 at depth 1 and 70,310 at
    depth 6, an `Int` nest 12 and 3,642."""
    from vera.smt import SmtContext

    original = SmtContext._translate_slot_ref
    reads: list[str] = []

    def counted(self: SmtContext, ref: object, env: object) -> object:
        if getattr(ref, "type_name", None) == ty:
            reads.append(ty)
        return original(self, ref, env)  # type: ignore[arg-type]

    monkeypatch.setattr(SmtContext, "_translate_slot_ref", counted)
    counts = []
    for depth in (1, 2, 6):
        reads.clear()
        verified = pipeline.verify(nested_compare(ty, zero, depth), file=FILE)
        assert verified.ok, [d.description[:100] for d in verified.errors]
        counts.append(len(reads))
    step = counts[1] - counts[0]
    assert 0 < step <= 2, counts
    assert counts[2] == counts[0] + 5 * step, counts


# =====================================================================
# The browser host
# =====================================================================

NODE = shutil.which("node")
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"


def test_the_browser_host_evaluates_each_operand_once(tmp_path: Path) -> None:
    """One module holding every `Float64` cell, run under Node."""
    body = []
    want = []
    for result, carrier in itertools.product(PAIRS["Float64"], CARRIERS):
        a, b, code = PAIRS["Float64"][result]
        if carrier in ("left", "both"):
            a = f"l({a})"
        if carrier in ("right", "both"):
            b = f"r({b})"
        body.append(f"  let @Ordering = compare({a}, {b});\n"
                    "  IO.print(int_to_string(code(@Ordering.0)));\n")
        want.append({"left": "L", "right": "R", "both": "LR"}[carrier]
                    + str(code))
    source = markers("Float64") + CODE + main("".join(body))
    compiled = pipeline.compile(source, file=FILE)
    assert compiled.ok, [d.description[:100] for d in compiled.errors]
    expected_out = "".join(want) + "\n"
    assert pipeline.run(compiled).stdout == expected_out
    if NODE is None:
        pytest.skip("Node.js is not installed")
    wasm = tmp_path / "once.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    if proc.returncode != 0 and "exnref" in proc.stderr:
        pytest.skip("Node.js lacks --experimental-wasm-exnref")
    assert proc.returncode == 0, proc.stderr
    assert json.loads(proc.stdout)["stdout"] == expected_out
