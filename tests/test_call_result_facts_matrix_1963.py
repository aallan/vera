"""The class instrument for #1963: every obligation that reads a call's result.

The rule (spec §6.4.3): a value a call returns is a value of the callee's
declared return type, so an obligation evaluated after the call has returned
may rest on what that type states of the result, and one evaluated at or
before the call (an earlier statement, an earlier operand, the call's own
argument, its own precondition, the other branch of an `if`) may not.

Each cell is a program whose callee `r` takes `x` and ties its result to it
(`ensures(result == x)`, or `x * 2` for an unrefined `Int`, whose range is
what the type states), so the result's declared type bounds `x` exactly when
the call has returned.  The row reads `x` (or the result in place) and holds
only under that bound.  Axes:

- the return type: `Int`, `Nat`, a refined `Int` (`Le7`), a refined `Nat`
  (`Small`), an alias of each, and a refinement inside a tuple component
  (`Tuple<Small, Bool>`, read by a destructure after the call; it has no
  tie, so it has the positions after the call alone);
- the row kind: `div_zero`, `int_overflow`, `index_bounds`, `nat_bind`,
  `refine_bind`, `call_pre`, `assert`, each where the type's bound decides
  it (an `Int`'s range decides only an `int_overflow`); a `@Nat`
  subtraction over the result is pinned in `test_call_result_facts_1963.py`,
  a `decreases` measure and a function's `ensures` (which run after the body
  and read every fact) in `test_per_point_facts_1925.py`;
- where the row sits: an earlier statement, an earlier operand, the call's
  own argument, the call's own precondition, the other branch of an `if`,
  after an `if` that calls on one branch (all forbidden); a later operand,
  a later statement, after an `if` that calls on both branches, the
  result's own operand in place (allowed); a closure applied after the call
  (its body is read under a fresh scope, so the compiler does not reach the
  bound there: a cell whose row is never `verified`);
- how the argument is formed: a parameter, a literal, another call's result
  bound by a `let`, another call's result in place (the result-in-place
  position).

The oracle runs the program both ways.  A forbidden row is not `verified`
(over a literal it is, and holds by the literal alone), and at its violating
input the run stops at that row's own check.  An allowed row is `verified`,
and at every boundary input the run either completes or stops inside the
callee, never at a check of the row's kind in `top`.
"""

from __future__ import annotations

import itertools
from typing import NamedTuple

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/verifier.py"])

FILE = "cell.vera"
INT_MAX = 2**63 - 1
INT_MIN = -(2**63)
_BOUNDARIES = (INT_MIN, -1, 0, 7, 8, 2**62, INT_MAX)


class Ret(NamedTuple):
    """A return type: its spelling, how its result reads as an `Int`, the
    tie of its result to `x`, a body returning it, the fact class."""
    te: str
    read: str
    tie: str
    body: str
    fact: str


def _ret(te: str, nat: bool, fact: str) -> Ret:
    read = "nat_to_int({})" if nat else "{}"
    res = read.format(f"@{te}.result")
    return Ret(te, read, f"{res} == @Int.0",
               f"let @{te} = @Int.0;\n  @{te}.0", fact)


_RETS = {
    "Int": Ret("Int", "{}", "@Int.result == @Int.0 * 2", "@Int.0 * 2",
               "range"),
    "Nat": _ret("Nat", True, "ge0"),
    "Le7": _ret("Le7", False, "le7"),
    "Small": _ret("Small", True, "small"),
    "AInt": Ret("AInt", "{}", "@AInt.result == @Int.0 * 2", "@Int.0 * 2",
                "range"),
    "ANat": _ret("ANat", True, "ge0"),
    "ALe7": _ret("ALe7", False, "le7"),
    "ASmall": _ret("ASmall", True, "small"),
    "Field": Ret("Tuple<Small, Bool>", "", "", "", "small"),
}

_DECLS = """\
type Le7 = { @Int | @Int.0 <= 7 };
type Small = { @Nat | @Nat.0 <= 7 };
type NonNeg = { @Int | @Int.0 >= 0 };
type AInt = Int;
type ANat = Nat;
type ALe7 = Le7;
type ASmall = Small;
"""


class Row(NamedTuple):
    """A row over a value `{v}`: a statement (`S`) or an expression (`E`),
    the precondition `need` carries, the input that violates it, the trap
    text of its check."""
    form: str
    text: str
    need: str
    violating: int
    trap: str


_GE0 = "@Int.0 >= 0"
_LE7 = "@Int.0 <= 7"
_ROWS: dict[str, dict[str, Row]] = {
    "ge0": {
        "nat_bind": Row("S", "let @Nat = {v};", _GE0, -1, "nat"),
        "refine_bind": Row("S", "let @NonNeg = {v};", _GE0, -1, "refinement"),
        "assert": Row("S", "assert({v} >= 0);", _GE0, -1, "assert"),
        "call_pre": Row("E", "need({v})", _GE0, -1, "precondition"),
        "div_zero": Row("E", "100 / ({v} + 1)", _GE0, -1, "division"),
        "int_overflow": Row("E", "{v} * -1", _GE0, INT_MIN, "overflow"),
    },
    "le7": {
        "refine_bind": Row("S", "let @Le7 = {v};", _LE7, 8, "refinement"),
        "assert": Row("S", "assert({v} <= 7);", _LE7, 8, "assert"),
        "call_pre": Row("E", "need({v})", _LE7, 8, "precondition"),
        "div_zero": Row("E", "100 / ({v} - 8)", _LE7, 8, "division"),
        "int_overflow": Row("E", "{v} + 9223372036854775800", _LE7, 8,
                            "overflow"),
    },
    "small": {
        "index_bounds": Row("E", "[0, 1, 2, 3, 4, 5, 6, 7][{v}]",
                            f"{_GE0} && {_LE7}", 8, "bounds"),
        "nat_bind": Row("S", "let @Nat = {v};", _GE0, -1, "nat"),
        "assert": Row("S", "assert({v} <= 7);", _LE7, 8, "assert"),
        "call_pre": Row("E", "need({v})", _LE7, 8, "precondition"),
        "div_zero": Row("E", "100 / ({v} - 8)", _LE7, 8, "division"),
        "int_overflow": Row("E", "{v} + 9223372036854775800", _LE7, 8,
                            "overflow"),
    },
    "range": {
        "int_overflow": Row("E", "{v} * 2", "true", 2**62, "overflow"),
    },
}

#: Where the row sits: allowed (after the call returned) or not, and the
#: row forms it takes.
_FORBIDDEN = ("earlier_stmt", "earlier_operand", "own_argument",
              "own_precondition", "other_branch", "after_if_one")
_ALLOWED = ("later_operand", "later_stmt", "after_if_both", "in_place")
_UNREACHED = ("closure",)
#: Cells after the call whose row the compiler does not prove, with why:
#: the row reads a binder a destructure bound from the result, and over that
#: binder a call's precondition and an overflow are not discharged where an
#: `assert` and a division are (the same at 0.2.9; not this mechanism).
_NOT_REACHED = {
    ("Field", "call_pre"): "a destructured component, at a call",
    ("Field", "int_overflow"): "a destructured component, at an overflow",
}
_POSITIONS = _FORBIDDEN + _ALLOWED + _UNREACHED
_ARGS = ("param", "literal", "let_call", "call")


def _applies(rname: str, kind: str, row: Row, pos: str, arg: str) -> bool:
    if rname == "Field":
        # No tie: only a row over the result after the call reads its bound.
        return pos in ("later_stmt",) and arg in ("param", "let_call")
    if (pos == "in_place") != (arg == "call"):
        # A call in place is the row's own operand; the others read `x`.
        return False
    if pos == "own_precondition":
        return kind == "call_pre" and arg == "param"
    if kind == "nat_bind" and arg == "literal":
        # A non-negative literal bound into a `@Nat` slot has no row.
        return False
    if pos in ("earlier_operand", "own_argument", "later_operand",
               "closure") and row.form == "S":
        return False
    return True


def _cells() -> list[tuple[str, str, str, str]]:
    return [(rname, kind, pos, arg)
            for rname, ret in _RETS.items()
            for kind, row in _ROWS[ret.fact].items()
            for pos, arg in itertools.product(_POSITIONS, _ARGS)
            if _applies(rname, kind, row, pos, arg)]


def _program(rname: str, kind: str, pos: str, arg: str) -> str:
    ret = _RETS[rname]
    row = _ROWS[ret.fact][kind]
    te = ret.te
    prefix = "let @Int = i0(@Int.0);\n  " if arg == "let_call" else ""
    x = "5" if arg == "literal" else "@Int.0"
    fns = [_DECLS,
           "private fn i0(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
           "  effects(pure)\n{\n  @Int.0\n}\n",
           f"private fn need(@Int -> @Int)\n  requires({row.need})\n"
           "  ensures(true)\n  effects(pure)\n{\n  0\n}\n"]
    if rname == "Field":
        fns.append(
            "private fn r(@Int -> @Tuple<Small, Bool>)\n  requires(true)\n"
            "  ensures(true)\n  effects(pure)\n{\n  let @Small = 3;\n"
            "  Tuple(@Small.0, true)\n}\n")
        reader = row.text.format(v="nat_to_int(@Small.0)")
        stmt = reader if row.form == "S" else f"let @Bool = {reader} > 0;"
        body = (f"{prefix}let Tuple<@Small, @Bool> = r({x});\n  {stmt}\n  0")
        return "\n".join(fns) + _top(body)
    fns.append(
        f"private fn r(@Int -> @{te})\n  requires(true)\n  ensures({ret.tie})\n"
        f"  effects(pure)\n{{\n  {ret.body}\n}}\n")
    fns.append(
        f"private fn r2(@Int, @Int -> @{te})\n  requires(true)\n"
        f"  ensures({ret.tie})\n  effects(pure)\n{{\n  {ret.body}\n}}\n")
    fns.append(
        f"private fn rp(@Int -> @{te})\n  requires({row.need})\n"
        f"  ensures({ret.tie})\n  effects(pure)\n{{\n  {ret.body}\n}}\n")
    call = ret.read.format(f"r({x})")
    if pos == "in_place":
        call = ret.read.format("r(i0(@Int.0))")
    # In place the row reads the result through `+ 0`, an `Int` operation,
    # so a binding of it into its own refinement is still a narrowing.
    v = f"({call} + 0)" if pos == "in_place" else x
    rowtext = row.text.format(v=v)
    if pos == "in_place" and ret.fact == "range":
        # An `Int`'s range decides the result's own `+ 0`, nothing over it.
        rowtext = f"{call} + 0"
    then = rowtext if row.form == "S" else f"let @Bool = ({rowtext}) > 0;"
    body = {
        "earlier_stmt": f"{then}\n  {call}",
        "earlier_operand": f"({rowtext}) * 0 + {call}",
        "own_argument": ret.read.format(f"r2({rowtext}, {x})"),
        "own_precondition": ret.read.format(f"rp({x})"),
        "other_branch": (f"if @Bool.0 then {{ {call} }} else {{ {rowtext} }}"
                         if row.form == "E" else
                         f"if @Bool.0 then {{ {call} }} else {{ {then} 0 }}"),
        "after_if_one": (f"let @Bool = if @Bool.0 then {{ {call} > 0 }} "
                         f"else {{ true }};\n  {then}\n  0"),
        "later_operand": f"{call} * 0 + ({rowtext})",
        "later_stmt": f"let @Bool = {call} > 0;\n  {then}\n  0",
        "after_if_both": (f"let @Bool = if @Bool.0 then {{ {call} > 0 }} "
                          f"else {{ {call} < 0 }};\n  {then}\n  0"),
        "in_place": f"{then}\n  0",
        "closure": (f"let @Bool = {call} > 0;\n  apply_fn(fn(@Int -> @Int) "
                    f"effects(pure) {{ {row.text.format(v='@Int.0')} }}, {x})"),
    }[pos]
    return "\n".join(fns) + _top(prefix + body)


def _top(body: str) -> str:
    return ("\npublic fn top(@Bool, @Int -> @Int)\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}\n")


_CELLS = _cells()


def test_the_matrix_spans_every_product() -> None:
    """Every return type, every kind its bound decides, every position and
    argument form that apply to it: a regenerated count, so an axis value
    dropped from a table is noticed."""
    assert len(_CELLS) == 838, len(_CELLS)
    assert {c[2] for c in _CELLS} == set(_POSITIONS)
    assert {c[3] for c in _CELLS} == set(_ARGS)
    assert {c[0] for c in _CELLS} == set(_RETS)


def _row_status(verified: pipeline.Verified, cell: tuple[str, ...]) -> str:
    """The status of the cell's row: the one obligation of its kind in
    `top`, or for an `int_overflow` the shortest whose text ends with the
    row's own operation (an operand of the row, `r(..) + 0`, and the sums
    the positions build are rows of their own)."""
    rname, kind, _pos, _arg = cell
    rows = [o for o in verified.obligations
            if o.fn_name == "top" and o.kind == kind]
    if kind == "int_overflow":
        tail = _ROWS[_RETS[rname].fact][kind].text.split("{v}")[-1].strip()
        if _pos == "in_place" and _RETS[rname].fact == "range":
            tail = "+ 0"
        rows = [o for o in rows if o.expr_text.rstrip(")").endswith(tail)]
        rows = [o for o in rows
                if len(o.expr_text) == min(len(r.expr_text) for r in rows)]
    assert len(rows) == 1, (cell, [(o.fn_name, o.kind, o.expr_text, o.status)
                                   for o in verified.obligations])
    return str(rows[0].status)


def _traps_at_the_row(ran: pipeline.Ran, cell: tuple[str, ...],
                      text: str) -> bool:
    """Whether the run stopped at a check of the row's kind where code
    generation puts it: in `top`, and a call's precondition in its
    callee's prologue (`need`'s, `rp`'s)."""
    trap = ran.trap
    if trap is None or not trap.frames:
        return False
    where = "top"
    if cell[1] == "call_pre":
        where = "rp" if cell[2] == "own_precondition" else "need"
    return trap.frames[0].func == where and text in str(trap).lower()


@pytest.mark.parametrize(
    "cell", [pytest.param(c, id=".".join(c)) for c in _CELLS])
def test_a_call_result_bounds_only_the_rows_after_the_call(
        cell: tuple[str, str, str, str]) -> None:
    rname, kind, pos, arg = cell
    row = _ROWS[_RETS[rname].fact][kind]
    source = _program(*cell)
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    status = _row_status(verified, cell)
    if pos in _FORBIDDEN:
        if arg == "literal":
            # True by the literal alone: no input violates it.
            assert status == "verified", (cell, status)
            return
        assert status != "verified", (cell, status)
        # The branch that does not call `r`, where the row is on that path.
        flag = pos not in ("other_branch", "after_if_one")
        ran = pipeline.run(source, "top", [flag, row.violating], file=FILE)
        assert _traps_at_the_row(ran, cell, row.trap), (cell, ran.trap)
        return
    if pos in _UNREACHED or (rname, kind) in _NOT_REACHED:
        assert status != "verified", (cell, status)
    else:
        assert status == "verified", (cell, status)
    for x, flag in itertools.product(_BOUNDARIES, (True, False)):
        ran = pipeline.run(source, "top", [flag, x], file=FILE)
        # A cell code generation refuses ran nothing, so no trap is no
        # evidence: the run must have a module.
        assert ran.module is not None, (cell, x, ran.compiled)
        assert not _traps_at_the_row(ran, cell, row.trap), (cell, x, ran.trap)
