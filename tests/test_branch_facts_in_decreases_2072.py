"""Class instrument for #2072's first half: the `decreases` walk reads a
fact only on the path that learned it.

The verifier walks a body once more to find its recursive calls and compare
each with the measure.  That walk kept a branch's condition in a record of
its own, which the facts learned under the branch were not held under
(`SmtContext._guard_fact` reads the path conditions the context holds), so a
callee's `ensures` met in one branch was assumed bare and a recursive call
in a later branch was proved to decrease from it.  The condition now has one
home, the context's path conditions, for every walk of a body.

The class: every pairing of a branch that learns a fact with a recursive
call on another path.  The matrix crosses

- the branch (`SHAPES`): each branch of an `if`, each arm of a `match`, and
  the right operand of `&&`, `||` and `==>`;
- how the fact is learned (`LEARNERS`): a callee's `ensures`, its return
  type, an `assert`, and an array read;
- what reads it (`READERS`): the termination proof (`decreases`), and the
  measure's own operations where a tail call evaluates it (`div_zero`).

Each cell is written twice.  Where the call stands on the path that learned
the fact its row is ``verified``, so withholding every fact fails here too;
where it stands on the other path, the row is never ``verified``.
"""

from __future__ import annotations

from dataclasses import dataclass

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/verifier.py"])

FILE = "cell.vera"


# =====================================================================
# The reported program, and the readers beside it
# =====================================================================

_CHK = """\
private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result >= 0)
  effects(<Exn<Int>>)
{
  if @Int.0 < 0 then { throw(0) } else { @Int.0 }
}

"""

_REPORTED = _CHK + """\
public fn f(@Bool, @Int, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Exn<Int>>)
{
  if @Bool.0 then {
    let @Int = chk(@Int.0);
    1
  } else {
    if @Nat.0 == 0 then {
      0
    } else {
      1 + f(@Bool.0, @Int.0, if @Int.0 >= 0 then { @Nat.0 - 1 } else { @Nat.0 })
    }
  }
}
"""


def _statuses(source: str, kind: str, fn: str = "f") -> list[str]:
    verified = pipeline.verify(source, file=FILE)
    assert verified.checked.ok, [
        d.format() for d in verified.checked.diagnostics]
    return [o.status for o in verified.obligations
            if o.fn_name == fn and o.kind == kind]


def test_repro_a_decrease_is_not_proved_from_the_other_branch() -> None:
    """`f(false, -5, 3)` calls itself on the same arguments until the stack
    is gone, and its measure was proved to decrease from `chk`'s promise in
    the branch that run does not take."""
    assert _statuses(_REPORTED, "decreases") == ["tier3_unguarded"]
    ran = pipeline.run(_REPORTED, "f", [0, -5, 3], file=FILE)
    assert ran.trap is not None
    assert pipeline.run(_REPORTED, "f", [0, 5, 3], file=FILE).value == 3


#: The branches learn facts no one path holds together.
_TWO_PROMISES = """\
private fn low(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(pure)
{
  0
}

private fn high(@Int -> @Int)
  requires(true)
  ensures(@Int.0 >= 8)
  effects(pure)
{
  0
}

public fn f(@Bool, @Int, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Diverge>)
{
  if @Nat.0 == 0 then {
    0
  } else {
    if @Bool.0 then {
      let @Int = low(@Int.0);
      f(false, @Int.1, @Nat.0 - 1)
    } else {
      let @Int = high(@Int.0);
      f(<bool>, @Int.1, <measure>)
    }
  }
}
"""


def test_repro_two_branches_facts_do_not_meet_in_a_later_query() -> None:
    """Assumed bare, the two promises contradict each other, and every
    decrease follows from a contradiction."""
    source = _TWO_PROMISES.replace("<bool>", "@Bool.0").replace(
        "<measure>", "@Nat.0")
    assert "verified" not in _statuses(source, "decreases")


def test_repro_two_branches_facts_do_not_contradict_the_premises() -> None:
    """The premise screen reads the whole context, so facts of two branches
    held bare refused a program whose every run is sound (E539)."""
    source = _TWO_PROMISES.replace("<bool>", "true").replace(
        "<measure>", "@Nat.0 - 1")
    verified = pipeline.verify(source, file=FILE)
    codes = {d.error_code for d in verified.diagnostics}
    assert "E539" not in codes, codes
    assert _statuses(source, "decreases") == ["verified"]


# A clause and a closure body are read with none of the conditions around
# them: a closure can be applied in another activation than the one that
# built it.
@pytest.mark.parametrize("apart", [
    "handle[Exn<Int>] { throw(@Int) -> { f(0) } } in { throw(1) }",
    "apply_fn(fn(@Int -> @Int) effects(<Diverge>) { f(0) }, 1)",
], ids=["clause", "closure"])
def test_repro_a_call_set_apart_is_not_proved_from_around_it(
        apart: str) -> None:
    source = """\
public fn f(@Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Diverge>)
{
  if @Nat.0 > 0 then { <apart> } else { 0 }
}
""".replace("<apart>", apart)
    assert "verified" not in _statuses(source, "decreases")


# =====================================================================
# The matrix
# =====================================================================

_PRELUDE = """\
type Got = { @Int | true };
type Flag = { @Bool | true };
type Div = { @Int | true };
type Low = { @Int | @Int.0 <= 7 };

private fn bnd(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(pure)
{
  0
}

private fn low(@Int -> @Low)
  requires(true)
  ensures(@Low.result == @Int.0)
  effects(pure)
{
  @Int.0
}

"""


@dataclass(frozen=True)
class Learner:
    """How a branch learns that `@Int.0` is below `top`."""

    #: Statements that learn it, and a `Bool` expression that learns it
    #: before it evaluates `<then>`.
    stmts: str
    expr: str
    top: str = "8"


LEARNERS = {
    "ensures": Learner("let @Got = bnd(@Int.0);", "(bnd(@Int.0) <= 99 && <then>)"),
    "return_type": Learner("let @Got = low(@Int.0);", "(low(@Int.0) <= 99 && <then>)"),
    "assert": Learner("assert(@Int.0 < 8);", "{ assert(@Int.0 < 8); <then> }"),
    # An element's fact, its index in range, is read by a query that holds
    # the element, which the assertion is there for.
    "array_read": Learner(
        "let @Flag = @Array<Bool>.0[@Int.0]; assert(@Flag.0 || !@Flag.0);",
        "((@Array<Bool>.0[@Int.0] || !@Array<Bool>.0[@Int.0]) && <then>)",
        "array_length(@Array<Bool>.0)"),
}

#: Each shape's two programs: the call where the fact was learned, and on
#: the other path.
SHAPES = {
    "if_then": ("if @Bool.0 then { <learn> <call> } else { 0 }",
                "if @Bool.0 then { <learn> 0 } else { <call> }"),
    "if_else": ("if @Bool.0 then { 0 } else { <learn> <call> }",
                "if @Bool.0 then { <call> } else { <learn> 0 }"),
    "match_first": (
        "match @Bool.0 { true -> { <learn> <call> }, false -> 0 }",
        "match @Bool.0 { true -> { <learn> 0 }, false -> <call> }"),
    "match_last": (
        "match @Bool.0 { true -> 0, false -> { <learn> <call> } }",
        "match @Bool.0 { true -> <call>, false -> { <learn> 0 } }"),
    "and": ("let @Flag = @Bool.0 && <expr>; 0",
            "let @Flag = @Bool.0 && <expr>; <call>"),
    "or": ("let @Flag = @Bool.0 || <expr>; 0",
           "let @Flag = @Bool.0 || <expr>; <call>"),
    "implies": ("let @Flag = @Bool.0 ==> <expr>; 0",
                "let @Flag = @Bool.0 ==> <expr>; <call>"),
}

#: Each reader's call, with the kind of its row.  `tail` hands the measure a
#: divisor that is zero where the fact fails.
READERS = {
    "decreases": ("decreases", "(1 + f(@Array<Bool>.0, @Bool.0, 0, @Int.0, "
                  "if @Int.0 < <top> then { @Nat.0 - 1 } else { @Nat.0 }))"),
    "tail": ("div_zero",
             "f(@Array<Bool>.0, @Bool.0, @Int.0, @Int.0, @Nat.0 - 1)"),
}


def _cell(shape: str, learner: str, reader: str, own: bool) -> str:
    how = LEARNERS[learner]
    measure = ("@Nat.0" if reader == "decreases"
               else f"@Nat.0 / ({how.top} - @Div.0)")
    requires = "true" if reader == "decreases" else f"@Div.0 < {how.top}"
    body = (SHAPES[shape][0 if own else 1]
            .replace("<learn>", how.stmts).replace("<expr>", how.expr)
            .replace("<then>", "<call> >= 0" if own else "true")
            .replace("<call>", READERS[reader][1])
            .replace("<top>", how.top))
    return _PRELUDE + f"""\
public fn f(@Array<Bool>, @Bool, @Div, @Int, @Nat -> @Int)
  requires({requires})
  ensures(true)
  decreases({measure})
  effects(<Diverge>)
{{
  if @Nat.0 == 0 then {{
    0
  }} else {{
    {body}
  }}
}}
"""


def _row(shape: str, learner: str, reader: str, own: bool) -> str:
    kind = READERS[reader][0]
    source = _cell(shape, learner, reader, own)
    if reader == "decreases":
        [status] = _statuses(source, kind)
        return status
    # The entry's row and the tail call's are one record, the worse of the
    # two, and the entry's holds by the `requires`.
    [status] = [o.status for o in pipeline.verify(
                    source, file=FILE).obligations
                if o.fn_name == "f" and o.kind == kind]
    return status


_CELLS = [(s, k, r) for s in SHAPES for k in LEARNERS for r in READERS]


@pytest.mark.parametrize("shape,learner,reader", _CELLS)
def test_the_other_path_proves_nothing(
        shape: str, learner: str, reader: str) -> None:
    assert _row(shape, learner, reader, own=False) != "verified"


@pytest.mark.parametrize("shape,learner,reader", [
    c for c in _CELLS
    # A call inside an operand is in no tail position.
    if not (c[2] == "tail" and c[0] in {"and", "or", "implies"})])
def test_its_own_path_proves_the_row(
        shape: str, learner: str, reader: str) -> None:
    assert _row(shape, learner, reader, own=True) == "verified"
