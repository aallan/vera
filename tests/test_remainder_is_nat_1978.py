"""The class instrument for #1978's typing line: integer `a % b` is a `Nat`.

Spec §4.4: for `b != 0` the Euclidean remainder `a % b` is in `[0, |b|)`
whatever the operands' signs (#1998), so the decision of 10 Dec 2026 gives
`%` on integer operands the type `Nat`, whatever the operands' types.  The
type states what the value already is: no run-time value moves, and the
verifier's fact for the result is `0 <= a % b`, which SMT-LIB's `mod` (the
term `vera/smt.py` states) already gives for a non-zero divisor.

The class is every place the type of an integer `%` is decided or re-derived:

- the checker's typing of the operator (`vera/checker/expressions.py`), a
  literal-only remainder included (spec §4.2);
- the one rule code generation and the verifier read to decide whether a
  value bound into a `@Nat` narrows (`vera/narrowing.py`): a remainder is
  statically non-negative, and a subtraction under one does not reach its
  sign, so `(@Nat.0 - 5) % 3` bound into a `@Nat` is no narrowing and gets
  no guard;
- the verifier's own readings off the spelling (`vera/verifier.py`): a
  remainder is not "plainly `@Int`", so the subtraction of two remainders
  is the one that can trap below zero.

Each cell is checked against an oracle written from the definition (exact
rational arithmetic, `fractions.Fraction`), and is a differential between a
proof and a run: the verifier proves the contract stating the oracle's
value and refutes the one stating any other, and the run returns the
oracle's value with no trap.  The dimensions are the operands' types (`Int`
and `Nat` in each position), the operands' signs and edges (`INT_MIN`,
`-1`, `INT_MAX`, a divisor of `INT_MIN`), and the route the remainder is
computed by: a literal-only expression folded at compile time, a parameter
returned as a `@Nat`, a `let` at `@Nat`, a `let` at `@Int`, an array index
`arr[i % n]` with `n` the array's length.  Over the same pairs, one program
per type pair and route states what the type gives for every input (`0 <=
r < |b|`), which the verifier proves and every run meets.  Those general
cells and the index cells pass before the typing change too (the bound
follows from the divisor through the solver's `mod`): they pin behaviour
kept, not behaviour changed.

What is not a cell, and why:

- A zero divisor has no value: its obligation (E526) and its trap are
  unchanged, and are pinned below, so the `Nat` type is never available to
  the verifier on a path where the divisor check was not discharged or
  checked.
- `Float64` `%` keeps the type `Float64`: one type cell pins it.
"""

from __future__ import annotations

import json
import math
import shutil
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import pytest

from tests import pipeline
from vera.codegen.api import WasmTrapError

pytestmark = pytest.mark.matrix(decides=[
    "vera/checker/expressions.py",
    "vera/narrowing.py",
    "vera/verifier.py",
])

FILE = "remainder_nat.vera"
ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

INT_MIN = -(2 ** 63)
INT_MAX = 2 ** 63 - 1


# =====================================================================
# The oracle
# =====================================================================


def rem(a: int, b: int) -> int:
    """The Euclidean remainder from its definition: `a == q * b + r` with
    `0 <= r < |b|`, so `q * |b|` is the greatest multiple of `|b|` not
    above `a`: `r = a - |b| * floor(a / |b|)`, in exact rationals."""
    m = abs(b)
    return a - m * math.floor(Fraction(a, m))


def lit(v: int) -> str:
    """*v* as a Vera expression of literals (a literal's own range is
    E149's, so `INT_MIN` is written as arithmetic)."""
    if v == INT_MIN:
        return f"(0 - {INT_MAX} - 1)"
    return str(v) if v >= 0 else f"(0 - {-v})"


# =====================================================================
# The cells
# =====================================================================

#: The dividends and the non-zero divisors of an `Int` operand.
INT_A = (INT_MIN, -7, -1, 0, 1, 7, INT_MAX)
INT_B = (INT_MIN, -7, -2, -1, 1, 2, 7, INT_MAX)
#: Those a `Nat` operand holds.
NAT_A = tuple(v for v in INT_A if v >= 0)
NAT_B = tuple(v for v in INT_B if v >= 0)

TYPE_PAIRS = (("Int", "Int"), ("Int", "Nat"), ("Nat", "Int"), ("Nat", "Nat"))

#: The routes a parameter's remainder takes; the literal route has no
#: operand types and is its own set of cells.
SLOT_ROUTES = ("param", "let_nat", "let_int")


def _pairs(ta: str, tb: str) -> list[tuple[int, int]]:
    return [(a, b) for a in (INT_A if ta == "Int" else NAT_A)
            for b in (INT_B if tb == "Int" else NAT_B)]


@dataclass(frozen=True)
class Cell:
    ta: str
    tb: str
    route: str
    a: int
    b: int

    @property
    def id(self) -> str:
        return f"{self.route}-{self.ta}{self.tb}-{self.a}%{self.b}"


def _cells() -> list[Cell]:
    out = [Cell(ta, tb, route, a, b)
           for ta, tb in TYPE_PAIRS for route in SLOT_ROUTES
           for a, b in _pairs(ta, tb)]
    out += [Cell("lit", "lit", "literal", a, b) for a in INT_A for b in INT_B]
    return out


CELLS = _cells()


def _slots(ta: str, tb: str) -> tuple[str, str, str]:
    """The parameter list, and the dividend's and the divisor's slots, of
    `fn(@ta, @tb -> ...)` (`@T.0` is the most recent binding of `T`)."""
    if ta == tb:
        return f"@{ta}, @{tb}", f"@{ta}.1", f"@{tb}.0"
    return f"@{ta}, @{tb}", f"@{ta}.0", f"@{tb}.0"


def _body(cell: Cell, a: str, b: str) -> tuple[str, str, str]:
    """The body computing the remainder by *cell*'s route, the type the
    function returns it at, and the text before the remainder on the
    body's first line."""
    if cell.route == "literal":
        return f"{lit(cell.a)} % {lit(cell.b)}", "Nat", ""
    if cell.route == "param":
        return f"{a} % {b}", "Nat", ""
    if cell.route == "let_nat":
        return f"let @Nat = {a} % {b};\n  @Nat.0", "Nat", "let @Nat = "
    assert cell.route == "let_int"
    return f"let @Int = {a} % {b};\n  @Int.0", "Int", "let @Int = "


#: The line of a function's body in `_fn`'s and `program`'s layout.
BODY_LINE = 6


def program(cell: Cell) -> tuple[str, list[int], tuple[int, int, int, int]]:
    """`f` states the oracle's value of *cell*'s remainder and `g` states
    that the value is anything else: the verifier proves `f` and refutes
    `g`, and a run of `f` returns the value.  The span of `f`'s remainder
    node (line, column, end line, end column) comes with them."""
    value = rem(cell.a, cell.b)
    if cell.route == "literal":
        params, pin, args = "", "true", []
        body, ret, before = _body(cell, "", "")
        expr = f"{lit(cell.a)} % {lit(cell.b)}"
    else:
        params, a, b = _slots(cell.ta, cell.tb)
        pin = f"{a} == {lit(cell.a)} && {b} == {lit(cell.b)}"
        args = [cell.a, cell.b]
        body, ret, before = _body(cell, a, b)
        expr = f"{a} % {b}"
    params = f"{params} -> @{ret}" if params else f"-> @{ret}"
    fns = []
    for name, rel in (("f", "=="), ("g", "!=")):
        fns.append(f"public fn {name}({params})\n"
                   f"  requires({pin})\n"
                   f"  ensures(@{ret}.result {rel} {lit(value)})\n"
                   f"  effects(pure)\n"
                   f"{{\n  {body}\n}}\n")
    col = 3 + len(before)
    return "\n".join(fns), args, (BODY_LINE, col, BODY_LINE, col + len(expr))


def _codes(verified: pipeline.Verified) -> set[str]:
    return {d.error_code for d in (*verified.errors, *verified.warnings)}


def _obligations(verified: pipeline.Verified, fn: str) -> list[tuple[str, str]]:
    return [(o.kind, o.status) for o in verified.obligations
            if o.fn_name == fn]


def _kinds_at(verified: pipeline.Verified, fn: str,
              span: tuple[int, int, int, int]) -> set[str]:
    """The kinds of *fn*'s obligations on the node at *span*."""
    return {o.kind for o in verified.obligations if o.fn_name == fn
            and (o.line, o.column, o.end_line, o.end_column) == span}


def _compiled(source: str) -> pipeline.Compiled:
    compiled = pipeline.compile(source, file=FILE)
    assert compiled.ok, [(d.error_code, d.description[:80])
                         for d in compiled.errors]
    return compiled


@pytest.mark.parametrize("cell", CELLS, ids=[c.id for c in CELLS])
def test_the_type_is_nat_and_the_proof_and_the_run_agree(cell: Cell) -> None:
    source, args, span = program(cell)
    value = rem(cell.a, cell.b)

    # The proof: `f`'s contract stating the value is proved, with no
    # obligation left to the run, `g`'s stating another value refuted.  A
    # remainder binds into a `@Nat` with no narrowing (no `nat_bind`), and
    # carries no overflow obligation (`INT_MIN % -1` is `0`): the node's
    # only obligation is its divisor's, where the divisor is not a literal.
    verified = pipeline.verify(source, file=FILE)
    f_rows = _obligations(verified, "f")
    assert all(status == "verified" for _, status in f_rows), (cell.id, f_rows)
    at = _kinds_at(verified, "f", span)
    assert at <= {"div_zero"}, (cell.id, at, f_rows)
    if cell.route != "literal":
        assert at == {"div_zero"}, (cell.id, at)  # the span is the node's
    assert ("ensures", "violated") in _obligations(verified, "g"), cell.id
    assert {d.error_code for d in verified.errors} == {"E500"}, (
        cell.id, sorted(_codes(verified)))

    # The run: the value, no trap, and no `@Nat` guard planted.
    compiled = _compiled(source)
    assert pipeline.checks(compiled.result, kind="nat_guard") == (), cell.id
    ran = pipeline.run(compiled, "f", args)
    assert ran.trap is None, (cell.id, ran.trap)
    assert ran.value == value, (cell.id, ran.value, value)


# ---------------------------------------------------------------------
# What the type states of every input is true of every run
#
# Behaviour kept, not behaviour changed: these 12 cells pass on the
# compiler before #1978's typing change too, because the bound follows from
# the divisor through the solver's `mod`, whatever the result's type.  They
# pin that the change takes nothing away; they prove nothing about the
# change, and are not counted as red-first cells.
# ---------------------------------------------------------------------


def general_program(ta: str, tb: str, route: str) -> str:
    """A remainder of free operands, a non-zero divisor its only premise,
    stated in `[0, |b|)`: what the `Nat` type and Euclidean `%` give.  The
    upper bound for a negative divisor is written `r + b < 0`, which no
    operand leaves `Int`'s range by."""
    params, a, b = _slots(ta, tb)
    body, ret, _ = _body(Cell(ta, tb, route, 0, 1), a, b)
    r = f"@{ret}.result"
    return (f"public fn h({params} -> @{ret})\n"
            f"  requires({b} != 0)\n"
            f"  ensures({r} >= 0 && ({b} > 0 ==> {r} < {b})"
            f" && ({b} < 0 ==> {r} + {b} < 0))\n"
            f"  effects(pure)\n"
            f"{{\n  {body}\n}}\n")


GENERAL = [(ta, tb, route) for ta, tb in TYPE_PAIRS for route in SLOT_ROUTES]


@pytest.mark.parametrize(("ta", "tb", "route"), GENERAL,
                         ids=[f"{r}-{a}{b}" for a, b, r in GENERAL])
def test_what_the_verifier_states_of_every_input_holds_of_every_run(
        ta: str, tb: str, route: str) -> None:
    source = general_program(ta, tb, route)
    verified = pipeline.verify(source, file=FILE)
    rows = _obligations(verified, "h")
    assert verified.ok and all(s == "verified" for _, s in rows), (
        rows, sorted(_codes(verified)))
    compiled = _compiled(source)
    for a, b in _pairs(ta, tb):
        ran = pipeline.run(compiled, "h", [a, b])
        assert ran.trap is None, (a, b, ran.trap)
        assert ran.value == rem(a, b), (a, b, ran.value)


# ---------------------------------------------------------------------
# The index route: `arr[i % n]` with `n` the array's length
#
# Behaviour kept, not behaviour changed: these 11 cells pass on the
# compiler before #1978's typing change too.  The index is in range by the
# divisor (the solver's `mod` gives `0 <= r < n` for `n > 0`), as it was
# when the remainder was an `Int`; the `Nat` type adds no fact the index
# needed.  They pin that the change takes nothing away, and are not
# counted as red-first cells.
# ---------------------------------------------------------------------

_ARRAY = [100, 101, 102, 103, 104, 105, 106]


def index_program(ta: str) -> str:
    """`arr[i % array_length(arr)]`: in range by the divisor, with no
    premise of its own."""
    elems = ", ".join(str(v) for v in _ARRAY)
    return (f"public fn f(@{ta} -> @Int)\n"
            f"  requires(true)\n"
            f"  ensures(true)\n"
            f"  effects(pure)\n"
            f"{{\n  let @Array<Int> = [{elems}];\n"
            f"  @Array<Int>.0[@{ta}.0 % array_length(@Array<Int>.0)]\n}}\n")


INDEX_CELLS = [(ta, a) for ta in ("Int", "Nat")
               for a in (INT_A if ta == "Int" else NAT_A)]


@pytest.mark.parametrize(("ta", "a"), INDEX_CELLS,
                         ids=[f"{t}-{a}" for t, a in INDEX_CELLS])
def test_an_index_by_a_remainder_is_in_range_by_its_divisor(ta: str, a: int) -> None:
    general = pipeline.verify(index_program(ta), file=FILE)
    rows = _obligations(general, "f")
    assert ("index_bounds", "verified") in rows, rows
    assert all(s == "verified" for _, s in rows), rows
    expected = _ARRAY[rem(a, len(_ARRAY))]
    ran = pipeline.run(_compiled(index_program(ta)), "f", [a])
    assert ran.trap is None and ran.value == expected, (ta, a, ran.value)


# ---------------------------------------------------------------------
# The type of every operand pair, by the checker
# ---------------------------------------------------------------------

#: An operand of each kind: a slot of each integer type and a literal.
_OPERANDS = {"Int": "@Int.0", "Nat": "@Nat.0", "lit": "7", "neg": "(0 - 7)"}

TYPE_CELLS = [(x, y) for x in _OPERANDS for y in _OPERANDS]


def _type_of(expr: str, slot: str = "Int") -> str | None:
    """The checker's type of *expr*, a tuple component bound at *slot* in a
    function with an `@Int` and a `@Nat` parameter, from the table the
    checker records."""
    source = ("public fn f(@Int, @Nat -> @Int)\n"
              "  requires(@Int.0 != 0 && @Nat.0 != 0)\n"
              "  ensures(true)\n"
              "  effects(pure)\n"
              f"{{\n  let Tuple<@Int, @{slot}> = Tuple(0, {expr});\n"
              "  @Int.0\n}\n")
    checked = pipeline.check(source, file=FILE)
    assert checked.ok, [d.error_code for d in checked.errors]
    col = len(f"  let Tuple<@Int, @{slot}> = Tuple(0, ") + 1
    return checked.artifacts.expr_types[(6, col, 6, col + len(expr))]


@pytest.mark.parametrize(("x", "y"), TYPE_CELLS,
                         ids=[f"{x}%{y}" for x, y in TYPE_CELLS])
def test_an_integer_remainder_is_a_nat(x: str, y: str) -> None:
    assert _type_of(f"{_OPERANDS[x]} % {_OPERANDS[y]}") == "Nat"


# =====================================================================
# The reported instances, and the edges as unparametrised tests
# =====================================================================


def _fn(params: str, ret: str, body: str, requires: str = "true",
        ensures: str = "true", name: str = "f") -> str:
    return (f"public fn {name}({params} -> @{ret})\n"
            f"  requires({requires})\n"
            f"  ensures({ensures})\n"
            f"  effects(pure)\n"
            f"{{\n  {body}\n}}\n")


def test_repro_a_remainder_binds_into_a_nat_with_no_narrowing() -> None:
    """#1978's decision: `let @Nat = a % b` type-checks where it was an
    `Int` narrowed into the `@Nat` binding, obligated and guarded, and an
    `@Int` binding of it still checks by the `Nat` to `Int` widening."""
    nat = _fn("@Int, @Int", "Nat", "let @Nat = @Int.1 % @Int.0;\n  @Nat.0",
              requires="@Int.0 != 0")
    verified = pipeline.verify(nat, file=FILE)
    assert verified.ok, sorted(_codes(verified))
    assert "nat_bind" not in {k for k, _ in _obligations(verified, "f")}
    compiled = _compiled(nat)
    assert pipeline.checks(compiled.result, kind="nat_guard") == ()
    assert pipeline.run(compiled, "f", [-7, 2]).value == 1
    assert pipeline.run(compiled, "f", [-7, -2]).value == 1
    widened = _fn("@Int, @Int", "Int", "let @Int = @Int.1 % @Int.0;\n  @Int.0",
                  requires="@Int.0 != 0")
    assert pipeline.verify(widened, file=FILE).ok
    assert pipeline.run(_compiled(widened), "f", [-7, 2]).value == 1


def test_repro_int_mod_int_and_mixed_operands_are_nat() -> None:
    assert _type_of("@Int.0 % @Int.0") == "Nat"
    assert _type_of("@Int.0 % @Nat.0") == "Nat"
    assert _type_of("@Nat.0 % @Int.0") == "Nat"
    assert _type_of("(0 - 7) % 2") == "Nat"


def test_repro_division_and_float_remainder_keep_their_types() -> None:
    """Only the integer `%` is a `Nat`: `Int / Nat` is the join, `Int`, and
    `Float64` `%` is a `Float64`."""
    assert _type_of("@Int.0 / @Nat.0") == "Int"
    assert _type_of("@Int.0 - @Nat.0") == "Int"
    assert _type_of("int_to_float(@Int.0) % 2.0", "Float64") == "Float64"


def test_repro_index_by_a_remainder_needs_no_lower_bound_premise() -> None:
    """The decision's example: `i % n` is in range of an array of length
    `n` by the divisor.  Behaviour kept: the compiler before the typing
    change proves it too."""
    verified = pipeline.verify(index_program("Int"), file=FILE)
    assert ("index_bounds", "verified") in _obligations(verified, "f")
    assert verified.ok
    assert pipeline.run(_compiled(index_program("Int")), "f",
                        [-1]).value == 106


def test_repro_int_min_mod_minus_one_is_zero_with_no_overflow_obligation() -> None:
    """`INT_MIN % -1` is `0` and does not trap; typing `%` a `Nat` attaches
    no overflow obligation to it (`INT_MIN / -1` keeps E528)."""
    src = _fn("@Int, @Int", "Nat", "@Int.1 % @Int.0",
              requires=f"@Int.1 == {lit(INT_MIN)} && @Int.0 == 0 - 1",
              ensures="@Nat.result == 0")
    verified = pipeline.verify(src, file=FILE)
    span = (BODY_LINE, 3, BODY_LINE, 3 + len("@Int.1 % @Int.0"))
    assert verified.ok, sorted(_codes(verified))
    assert _kinds_at(verified, "f", span) == {"div_zero"}
    ran = pipeline.run(_compiled(src), "f", [INT_MIN, -1])
    assert ran.trap is None and ran.value == 0


def test_repro_a_divisor_of_minus_one_and_of_int_min() -> None:
    src = _fn("@Int, @Int", "Nat", "@Int.1 % @Int.0", requires="@Int.0 != 0")
    compiled = _compiled(src)
    for a, b in ((-7, -1), (INT_MIN, INT_MIN), (-7, INT_MIN), (INT_MAX, INT_MIN)):
        ran = pipeline.run(compiled, "f", [a, b])
        assert ran.trap is None and ran.value == rem(a, b), (a, b, ran.value)
    general = pipeline.verify(general_program("Int", "Int", "param"), file=FILE)
    assert general.ok, sorted(_codes(general))


def test_repro_a_zero_divisor_is_refused_before_the_type_is_used() -> None:
    """The `Nat` type is never available where the divisor check was not
    discharged: a program whose only proof of `result >= 0` would be
    `x % 0 >= 0` does not verify (E526), with a literal divisor or a free
    one, and a run of it traps where it divides."""
    for body, args in (("@Int.0 % 0", [7]), ("@Int.1 % @Int.0", [7, 0])):
        params = "@Int" if len(args) == 1 else "@Int, @Int"
        for ret, tail in (("Nat", body),
                          ("Int", f"let @Nat = {body};\n  @Nat.0")):
            src = _fn(params, ret, tail, ensures=f"@{ret}.result >= 0")
            verified = pipeline.verify(src, file=FILE)
            assert not verified.ok and "E526" in _codes(verified), (
                body, ret, sorted(_codes(verified)))
            trap = pipeline.run(_compiled(src), "f", args).trap
            assert isinstance(trap, WasmTrapError), (body, ret)
            assert trap.kind == "divide_by_zero", trap.kind


def test_repro_a_literal_remainder_by_zero_is_refused() -> None:
    src = _fn("@Unit", "Nat", "7 % 0", ensures="@Nat.result >= 0")
    assert "E526" in {d.error_code for d in pipeline.verify(src, file=FILE).errors}


def test_repro_the_subtraction_of_two_remainders_is_a_nat_subtraction() -> None:
    """The consequence the decision names: `a % b - c % d` is a `Nat`
    subtraction, with its underflow obligation (E502) and run-time check,
    where it was an `Int` subtraction.  Binding one operand as an `@Int`
    makes it an `Int` subtraction again, as it was."""
    nat_sub = _fn("@Int, @Int", "Int", "@Int.1 % 3 - @Int.0 % 5")
    verified = pipeline.verify(nat_sub, file=FILE)
    assert ("nat_sub", "violated") in _obligations(verified, "f")
    assert "E502" in {d.error_code for d in verified.errors}
    ran = pipeline.run(_compiled(nat_sub), "f", [0, 1])
    assert isinstance(ran.trap, WasmTrapError)
    assert ran.trap.kind == "nat_underflow", ran.trap.kind
    assert pipeline.run(_compiled(nat_sub), "f", [2, 1]).value == 1

    fixed = _fn("@Int, @Int", "Int",
                "let @Int = @Int.1 % 3;\n  @Int.0 - @Int.1 % 5")
    verified = pipeline.verify(fixed, file=FILE)
    assert verified.ok, sorted(_codes(verified))
    assert "nat_sub" not in {k for k, _ in _obligations(verified, "f")}
    assert pipeline.run(_compiled(fixed), "f", [0, 1]).value == -1

    proved = _fn("@Int, @Int", "Nat", "@Int.1 % 3 - @Int.0 % 5",
                 requires="@Int.1 % 3 >= @Int.0 % 5")
    verified = pipeline.verify(proved, file=FILE)
    assert verified.ok, sorted(_codes(verified))
    assert ("nat_sub", "verified") in _obligations(verified, "f")


def _refused_and_traps(source: str, code: str, fn: str, args: list[int]) -> None:
    """*source* is refused with *code* and a run of *fn* on *args* traps."""
    verified = pipeline.verify(source, file=FILE)
    assert code in {d.error_code for d in verified.errors}, sorted(_codes(verified))
    ran = pipeline.run(_compiled(source), fn, args)
    assert isinstance(ran.trap, WasmTrapError), (ran.value, ran.trap)


def _verifies_and_returns(source: str, fn: str, args: list[int], value: int) -> None:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ok, sorted(_codes(verified))
    ran = pipeline.run(_compiled(source), fn, args)
    assert ran.trap is None and ran.value == value, (ran.value, ran.trap)


def test_repro_an_array_literal_holding_a_remainder_is_an_array_of_nat() -> None:
    """The upgrade note's first shape.  Where the array's type is declared,
    each element is checked against it (#1952), so a remainder in an
    `@Array<Int>` literal changes nothing, in either order.  Where nothing
    declares it, the remainder is the literal's one element with a declared
    type, so the literal is an `Array<Nat>` in either order and a negative
    literal beside it a narrowing: as `array_append`'s argument,
    `[@Int.0 % 2, 3 * -3 * 3]` returned `-27` from index 1 before the
    change, and is now refused (E503) and traps.  `nat_to_int` on the
    remainder keeps the `Int` element.  An appended negative value is the
    same narrowing."""
    declared = "let @Array<Int> = [{}];\n  @Array<Int>.0[{}]"
    for elements, index in (("@Int.0 % 2, 3 * -3 * 3", 1), ("3 * -3 * 3, @Int.0 % 2", 0)):
        _verifies_and_returns(
            _fn("@Int", "Int", declared.format(elements, index)), "f", [1], -27)
    joined = "let @Array<Int> = array_append([{}], 0);\n  @Array<Int>.0[{}]"
    for elements, index in (("@Int.0 % 2, 3 * -3 * 3", 1), ("3 * -3 * 3, @Int.0 % 2", 0)):
        _refused_and_traps(
            _fn("@Int", "Int", joined.format(elements, index)), "E503", "f", [1])
    for elements, index in (("nat_to_int(@Int.0 % 2), 3 * -3 * 3", 1),
                            ("3 * -3 * 3, nat_to_int(@Int.0 % 2)", 0)):
        _verifies_and_returns(
            _fn("@Int", "Int", joined.format(elements, index)), "f", [1], -27)
    append = "let @Array<Int> = array_append([{}], 0 - 5);\n  @Array<Int>.0[1]"
    _refused_and_traps(_fn("@Int", "Int", append.format("@Int.0 % 3")), "E503", "f", [1])
    _verifies_and_returns(
        _fn("@Int", "Int", append.format("nat_to_int(@Int.0 % 3)")), "f", [1], -5)


def test_repro_a_contract_subtracting_two_remainders_is_a_nat_subtraction() -> None:
    """The upgrade note's second shape.  A `let` cannot be written in a
    contract; `nat_to_int` can, and makes the subtraction an `Int` one."""
    body = "let @Int = @Int.1 % 3;\n  @Int.0 - @Int.1 % 5"
    _refused_and_traps(
        _fn("@Int, @Int", "Int", body, ensures="@Int.result == @Int.1 % 3 - @Int.0 % 5"),
        "E502", "f", [1, 4])
    _verifies_and_returns(
        _fn("@Int, @Int", "Int", body,
            ensures="@Int.result == nat_to_int(@Int.1 % 3) - @Int.0 % 5"),
        "f", [1, 4], -3)


def test_repro_a_refinement_subtracting_two_remainders_is_a_nat_subtraction() -> None:
    """The upgrade note's third shape: a refinement predicate is a contract
    of its type, and `nat_to_int` is its rewrite too."""
    def program(predicate: str) -> str:
        return (f"type P = {{ @Int | {predicate} < 100 }};\n\n"
                + _fn("@Int", "Int", "let @P = @Int.0;\n  @P.0"))
    _refused_and_traps(program("@Int.0 % 3 - @Int.0 % 5"), "E502", "f", [4])
    _verifies_and_returns(program("nat_to_int(@Int.0 % 3) - @Int.0 % 5"), "f", [4], 4)


_ID = ("private forall<T> fn id(@T -> @T)\n  requires(true)\n"
       "  ensures(@T.result == @T.0)\n  effects(pure)\n{\n  @T.0\n}\n\n")


def test_repro_a_literal_remainder_as_a_generic_argument_is_read_by_its_value() -> None:
    """Spec §4.2: a literal-only remainder is a `Nat`, but as a generic
    call's argument it is read by its value, and where nothing else fixes
    the type argument it is `Int`.  So `id(1 % 3) - id(2 % 3)` is an `Int`
    subtraction and returns `-1`, where `1 % 3 - 2 % 3` is a `Nat` one,
    refused (E502) and a trap.  A remainder with a slot operand fixes `T`
    at `Nat`: `id(@Int.0 % 3) - id((@Int.0 + 1) % 3)` is a `Nat`
    subtraction the verifier leaves to the run (the calls' values are
    stand-ins), which stops at `1`; `nat_to_int` inside the call keeps it
    an `Int` one."""
    lits = _ID + _fn("@Unit", "Int", "id(1 % 3) - id(2 % 3)")
    _verifies_and_returns(lits, "f", [], -1)
    _refused_and_traps(_fn("@Unit", "Int", "1 % 3 - 2 % 3"), "E502", "f", [])
    slots = _ID + _fn("@Int", "Int", "id(@Int.0 % 3) - id((@Int.0 + 1) % 3)",
                      requires="@Int.0 < 100")
    verified = pipeline.verify(slots, file=FILE)
    assert verified.ok and ("nat_sub", "tier3") in _obligations(verified, "f"), (
        _obligations(verified, "f"))
    ran = pipeline.run(_compiled(slots), "f", [1])
    assert isinstance(ran.trap, WasmTrapError) and ran.trap.kind == "nat_underflow", ran
    fixed = _ID + _fn("@Int", "Int",
                      "id(nat_to_int(@Int.0 % 3)) - id(nat_to_int((@Int.0 + 1) % 3))",
                      requires="@Int.0 < 100")
    _verifies_and_returns(fixed, "f", [1], -1)


def test_repro_a_subtraction_under_a_remainder_does_not_reach_its_sign() -> None:
    """`(@Nat.0 - 5) % 3` is never negative, whatever the `Int` subtraction
    inside it gives, so binding it into a `@Nat` is no narrowing: no
    `nat_bind` obligation and no `@Nat` guard, where one was planted."""
    src = _fn("@Nat", "Nat", "(@Nat.0 - 5) % 3", ensures="@Nat.result < 3")
    verified = pipeline.verify(src, file=FILE)
    rows = _obligations(verified, "f")
    assert verified.ok and "nat_bind" not in {k for k, _ in rows}, rows
    compiled = _compiled(src)
    assert pipeline.checks(compiled.result, kind="nat_guard") == ()
    for n in (0, 1, 4, 5, 6, 7, 100):
        ran = pipeline.run(compiled, "f", [n])
        assert ran.trap is None and ran.value == rem(n - 5, 3), (n, ran.value)


def test_repro_a_join_with_a_remainder_arm_is_a_nat() -> None:
    """An `if` whose arms are a `@Nat` and `@Int.0 % 3 + 1` (an `Int`, never
    negative) is read as a `Nat` (spec §4.8), by the rule code generation's
    guard reads."""
    src = _fn("@Int, @Nat", "Nat",
              "if @Nat.0 > 3 then { @Nat.0 } else { @Int.0 % 3 + 1 }")
    verified = pipeline.verify(src, file=FILE)
    assert verified.ok, sorted(_codes(verified))
    compiled = _compiled(src)
    assert pipeline.checks(compiled.result, kind="nat_guard") == ()
    assert pipeline.run(compiled, "f", [-7, 0]).value == 3


def test_repro_a_remainder_is_not_plainly_int() -> None:
    """The verifier's reading of a type off the spelling, which decides
    whether a subtraction in a clause it offers can trap below zero: a
    remainder is a `@Nat`, so `@Int.0 % 3 - @Int.1 % 5` is held to its
    operands' order where `@Int.0 - @Int.1` is not."""
    from vera.verifier import _plainly_int

    def tail(expr: str) -> object:
        program = pipeline.parse(_fn("@Int, @Int", "Int", expr),
                                 file=FILE).program
        return program.declarations[0].decl.body.expr

    assert _plainly_int(tail("@Int.0 + 1"))
    assert _plainly_int(tail("@Int.0 / 3"))
    assert not _plainly_int(tail("@Int.0 % 3"))
    assert not _plainly_int(tail("(0 - 7) % 2"))


def _e526_fix(source: str) -> str:
    verified = pipeline.verify(source, file=FILE)
    fixes = [d.fix or "" for d in verified.errors if d.error_code == "E526"]
    assert len(fixes) == 1, sorted(_codes(verified))
    return fixes[0]


def test_repro_a_fix_does_not_offer_a_clause_whose_remainders_cross() -> None:
    """`_plainly_int` seen from the surface.  The divisor
    `@Int.1 % 3 - @Int.0 % 5` is a `Nat` subtraction, safe under the `if`
    that orders its operands; read at the entry, where nothing orders them,
    `requires(@Int.1 % 3 - @Int.0 % 5 != 0)` would trap below zero on
    `(0, 1)`, so the E526 fix does not offer it.  Where the entry's own
    `requires` orders them, the same clause is offered.  A remainder read as
    plainly `@Int` offers it in both."""
    clause = "requires(@Int.1 % 3 - @Int.0 % 5 != 0)"
    guarded = _fn("@Int, @Int", "Int",
                  "if @Int.1 % 3 >= @Int.0 % 5 then {\n"
                  "    10 / (@Int.1 % 3 - @Int.0 % 5)\n  } else {\n    0\n  }")
    assert clause not in _e526_fix(guarded)
    ordered = _fn("@Int, @Int", "Int", "10 / (@Int.1 % 3 - @Int.0 % 5)",
                  requires="@Int.1 % 3 >= @Int.0 % 5")
    assert clause in _e526_fix(ordered)


def test_repro_a_literal_remainder_is_a_nat_and_folds_by_the_rule() -> None:
    """A literal-only remainder (spec §4.2) is a `Nat`, binds into a `@Nat`
    with no narrowing, and is the value the run computes."""
    src = _fn("@Unit", "Nat", "let @Nat = (0 - 7) % 2;\n  @Nat.0",
              ensures="@Nat.result == 1")
    verified = pipeline.verify(src, file=FILE)
    assert verified.ok and "nat_bind" not in {
        k for k, _ in _obligations(verified, "f")}
    assert pipeline.run(_compiled(src), "f", []).value == 1


# =====================================================================
# Under the browser runtime
# =====================================================================

_needs_node = pytest.mark.skipif(NODE is None, reason="Node.js not available")


@_needs_node
def test_the_browser_runtime_computes_the_same_remainders(tmp_path: Path) -> None:
    pairs = _pairs("Int", "Int")
    calls = "\n".join(
        f'  IO.print(string_concat(nat_to_string(r({lit(a)}, {lit(b)})), "\\n"));'
        for a, b in pairs)
    src = (_fn("@Int, @Int", "Nat", "@Int.1 % @Int.0", name="r")
           + "\npublic fn main(@Unit -> @Unit)\n  requires(true)\n"
             "  ensures(true)\n  effects(<IO>)\n{\n" + calls + "\n  ()\n}\n")
    compiled = _compiled(src)
    wasm = tmp_path / "remainder_nat.wasm"
    wasm.write_bytes(compiled.wasm_bytes)
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert proc.returncode == 0, proc.stderr
    browser = str(json.loads(proc.stdout)["stdout"]).splitlines()
    native = pipeline.run(compiled).stdout.splitlines()
    expected = [str(rem(a, b)) for a, b in pairs]
    assert native == expected
    assert browser == expected
