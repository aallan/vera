"""Class instrument for #1925: a row is proved only by facts learned before it.

The class: every pairing of a row kind with a fact learned at or after the
row's point in evaluation order.  Before #1925 every fact the verifier
learned while it translated a body went into one base context that every
query of the body read whole, so a fact reached every row, wherever it was
learned.  This file crosses three dimensions:

- the row kind: `div_zero`, `int_overflow`, `index_bounds`, `nat_sub`,
  `nat_bind`, `refine_bind`, `call_pre`, a body `assert`, and the
  function's `ensures`;
- where the proving fact is learned, relative to the row (`POSITIONS`);
- the fact's source (`SOURCES`): a callee's `ensures`, a callee's refined
  (`Nat`) return, a callee's `ensures` over a stand-in argument, a narrowed
  value read, an array literal of a refined element type, and an `assert`.

Each source states `@Subj.0 <= 7` of the subject `@Subj.0`, a parameter
of a trivially refined type (`{ @Int | true }`, so no `let @Int` in a cell
moves its slot), under `requires(@Subj.0 >= 0)`; each row is false at 8.

The expected cell is one rule.  A fact learned at or after the row's point
may not prove it: the row is not `verified`.  A fact learned before it may:
when such a row is `verified`, the run at 8 must not stop at the row's own
check, which is read off a control program holding the row and no fact
(the oracle is the run, never the verdict).  An operation's row is at its
node, before the node finishes; a binding's row (`nat_bind`,
`refine_bind`) holds of the value its initialiser leaves, so a fact learned
inside the initialiser precedes it; the function's `ensures` runs after
the whole body, so every fact of the body precedes it.

Cells the facts' points do not decide are in the matrix, each with its
reason:

- `branch_before`: the fact is learned in the other branch of an `if`
  before the row, on runs that do not reach the row.  The path decides
  these, not the order: a call's facts are held under the path to the
  call, so no source here proves such a row.  A `match` arm's facts are
  held under the path as well (#1925's third route); the shapes in which
  an arm's fact reaches a row are the second matrix at the end of this
  file, over the row's path and the arm's position: the other branch of
  an `if`, an earlier or a later arm, after the `if` or the `match`, a
  nested arm, a closure and a handler clause.  Against the verifier
  before the arm's facts were held under the path, 18 of its cells fail,
  each the function's `ensures` proved by an arm on another path.  The
  third matrix holds the other direction: after the `if` or the `match`, a
  goal each path establishes by its own facts is proved, and on an arm's
  own path its fact proves a row there.
- `in_closure`, `in_handler`: a closure body and a handler clause run when
  applied or performed, so they have no point in the body's order; their
  facts are stamped where they are written.  The cells pin what the build
  does: a row after the closure or the handler is not proved by them.

A position a row kind cannot be written at is absent (`_body` says which).

Against the verifier before #1925, 82 of the cells fail, each with the row
`verified`: 33 by a callee's `ensures`, 33 by a refined return and 16 by a
stand-in argument, at a later statement, operand or argument, the call the
row feeds, and after an `if` or a `match`.
"""

from __future__ import annotations

import functools
from dataclasses import dataclass, replace

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/verifier.py"])

FILE = "cell.vera"
S = "@Subj.0"

_PRELUDE = """\
type Subj = { @Int | true };
type Small = { @Int | @Int.0 <= 7 };
type Le7 = { @Int | @Int.0 < 8 };
type IntToInt = fn(Int -> Int) effects(pure);

private fn need_small(@Int -> @Int)
  requires(@Int.0 <= 7)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn add2(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}

private fn take_nat(@Nat, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}

private fn take_small(@Small, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}

private fn bnd(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(pure)
{
  0
}

private fn bnd_fed(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.1 <= 7)
  effects(pure)
{
  0
}

private fn g(@Int -> @Nat)
  requires(@Int.0 >= 0)
  ensures(nat_to_int(@Nat.result) == @Int.0 * 1152921504606846976)
  effects(pure)
{
  let @Nat = @Int.0 * 1152921504606846976;
  @Nat.0
}

private fn g_fed(@Int, @Int -> @Nat)
  requires(@Int.1 >= 0)
  ensures(nat_to_int(@Nat.result) == @Int.1 * 1152921504606846976)
  effects(pure)
{
  let @Nat = @Int.1 * 1152921504606846976;
  @Nat.0
}

private fn nsm(@Small -> @Int)
  requires(true)
  ensures(@Small.0 <= 7)
  effects(pure)
{
  @Small.0
}

private fn nsm_fed(@Small, @Int -> @Int)
  requires(true)
  ensures(@Small.0 <= 7)
  effects(pure)
{
  @Small.0
}

"""


# =====================================================================
# The rows
# =====================================================================


@dataclass(frozen=True)
class Row:
    kind: str
    #: The row as a statement of the body.
    stmt: str
    #: The row as an expression of type `Int` (an operand, an argument), or
    #: as the first argument of a two-parameter call for a binding row.
    expr: str | None
    #: The callee a binding row's argument form is passed to.
    binder_callee: str | None = None


ROWS = {
    "div_zero": Row("div_zero", f"let @Int = 100 / ({S} - 8);",
                    f"100 / ({S} - 8)"),
    "int_overflow": Row("int_overflow",
                        f"let @Int = {S} * 1152921504606846976;",
                        f"{S} * 1152921504606846976"),
    "index_bounds": Row("index_bounds",
                        f"let @Int = [1, 2, 3, 4, 5, 6, 7, 8][{S}];",
                        f"[1, 2, 3, 4, 5, 6, 7, 8][{S}]"),
    "nat_sub": Row("nat_sub", f"let @Nat = abs(7) - abs({S});",
                   f"nat_to_int(abs(7) - abs({S}))"),
    "call_pre": Row("call_pre", f"let @Int = need_small({S});",
                    f"need_small({S})"),
    "nat_bind": Row("nat_bind", f"let @Nat = 7 - {S};", f"7 - {S}",
                    "take_nat"),
    "refine_bind": Row("refine_bind", f"let @Small = {S};", S,
                       "take_small"),
    "assert": Row("assert", f"assert({S} <= 7);", None),
    "ensures": Row("ensures", "", None),
}

#: The row kinds a binding row is (its point includes its initialiser).
_BINDING = {"nat_bind", "refine_bind"}


# =====================================================================
# The sources: each an expression of type `Int` that learns `@Subj.0 <= 7`
# =====================================================================


@dataclass(frozen=True)
class Source:
    fact: str
    #: The same fact learned by a call the row's value is passed to (the
    #: row's expression substituted for `{row}`), or None.
    fed: str | None
    #: Code the body starts with.
    prologue: str = ""
    effects: str = "pure"


SOURCES = {
    "ensures": Source(f"bnd({S})", f"bnd_fed({S}, {{row}})"),
    "refined_return": Source(f"nat_to_int(g({S}))",
                             f"nat_to_int(g_fed({S}, {{row}}))"),
    "stand_in": Source(
        f"nsm({S})", f"nsm_fed({S}, {{row}})",
        prologue=f"  let @Subj = Random.random_int({S}, {S});\n",
        effects="<Random>"),
    "narrowed": Source(f"{{ let @Le7 = {S}; @Le7.0 + 0 }}", None),
    "array_literal": Source(
        f"{{ let @Array<Small> = [{S}]; array_length(@Array<Small>.0) }}",
        None),
    "assert": Source(f"{{ assert({S} <= 7); 0 }}", None),
    # A `match` arm's sub-pattern fact: the component a narrowing gave the
    # type `Le7`, read off the arm's binder.
    "arm_fact": Source(
        f"{{ let @Tuple<Le7, Int> = Tuple({S}, 0); "
        f"match @Tuple<Le7, Int>.0 {{ Tuple(@Le7, @Int) -> @Le7.0 }} }}",
        None),
}


# =====================================================================
# The positions
# =====================================================================

#: Positions whose fact precedes the row's point, by row kind: a binding
#: row's initialiser runs before its check, and an `ensures` runs after
#: the body.
_BEFORE = {
    "earlier_stmt": None,  # every row kind
    "in_initialiser": _BINDING,
}

POSITIONS = (
    "earlier_stmt", "later_stmt", "in_initialiser", "later_operand",
    "later_argument", "call_fed", "earlier_arm", "later_arm", "after_if",
    "after_match", "other_branch", "branch_before", "in_closure",
    "in_handler",
)


def _body(row: Row, source: Source, position: str) -> str | None:
    """The body of the cell's function, or None where the row kind cannot
    be written at *position*: an `assert` has no operand or argument form,
    a binding row's argument form is its `later_argument` cell, a source
    that is not a call is fed no row, and the function's `ensures` has
    only the body before it and a branch beside it."""
    fact_stmt = f"let @Int = {source.fact};"
    r = row.stmt
    expr_row = row.kind not in _BINDING and row.expr is not None
    if row.kind == "ensures":
        if position == "earlier_stmt":
            return f"{fact_stmt}\n  0"
        if position == "later_stmt":
            return f"let @Int = 1;\n  {fact_stmt}\n  0"
        if position == "branch_before":
            return f"if {S} != 100 then {{ 0 }} else {{ {source.fact} }}"
        return None
    if position == "earlier_stmt":
        return f"{fact_stmt}\n  {r}\n  0"
    if position == "later_stmt":
        return f"{r}\n  {fact_stmt}\n  0"
    if position == "in_initialiser":
        if row.kind == "nat_bind":
            return f"let @Nat = {row.expr} + 0 * ({source.fact});\n  0"
        if row.kind == "refine_bind":
            return f"let @Small = {S} + 0 * ({source.fact});\n  0"
        return None
    if position == "later_operand":
        if not expr_row:
            return None
        return f"let @Int = {row.expr} + {source.fact};\n  0"
    if position == "later_argument":
        if expr_row:
            return f"let @Int = add2({row.expr}, {source.fact});\n  0"
        if row.binder_callee is not None:
            return (f"let @Int = {row.binder_callee}({row.expr}, "
                    f"{source.fact});\n  0")
        return None
    if position == "call_fed":
        if source.fed is None or row.expr is None:
            return None
        if row.kind in _BINDING:
            return None  # the binding row's argument form is `later_argument`
        return f"let @Int = {source.fed.format(row=row.expr)};\n  0"
    if position == "earlier_arm":
        return (f"match @Option<Int>.0 {{\n    Some(@Int) -> {source.fact},\n"
                f"    None -> {{ {r} 0 }}\n  }}")
    if position == "later_arm":
        return (f"match @Option<Int>.0 {{\n    Some(@Int) -> {{ {r} 0 }},\n"
                f"    None -> {source.fact}\n  }}")
    if position == "after_if":
        return (f"let @Int = if {S} != 100 then {{ {r} 0 }} else {{ 0 }};\n"
                f"  {fact_stmt}\n  0")
    if position == "after_match":
        return (f"let @Int = match @Option<Int>.0 {{\n"
                f"    Some(@Int) -> {{ {r} 0 }},\n    None -> 0\n  }};\n"
                f"  {fact_stmt}\n  0")
    if position == "other_branch":
        return (f"if {S} != 100 then {{ {r} 0 }} else {{ {source.fact} }}")
    if position == "branch_before":
        return (f"let @Int = if {S} != 100 then {{ 0 }} else "
                f"{{ {source.fact} }};\n  {r}\n  0")
    if position == "in_closure":
        return (f"let @IntToInt = fn(@Int -> @Int) effects(pure) "
                f"{{ {source.fact} }};\n  {r}\n  0")
    if position == "in_handler":
        return (f"let @Int = handle[Exn<Int>] {{\n"
                f"    throw(@Int) -> {{ {source.fact} }}\n"
                f"  }} in {{ 0 }};\n  {r}\n  0")
    raise AssertionError(position)


_HEADER = "public fn t(@Subj, @Option<Int> -> @Int)\n"


def _program(row: Row, source: Source, body: str) -> str:
    """The cell's program: the prelude, `t` holding the row and the fact,
    and `main_t`, which calls `t` with `None` (`vera run` passes no ADT)."""
    ensures = f"{S} <= 7" if row.kind == "ensures" else "true"
    return (_PRELUDE + _HEADER
            + f"  requires({S} >= 0)\n  ensures({ensures})\n"
            f"  effects({source.effects})\n{{\n{source.prologue}  {body}\n}}\n\n"
            f"public fn main_t(@Subj -> @Int)\n  requires({S} >= 0)\n"
            f"  ensures(true)\n  effects({source.effects})\n{{\n"
            f"  t({S}, None)\n}}\n")


def _unique(body: str, text: str) -> int:
    """Where *text* starts in *body*, which holds it once."""
    assert body.count(text) == 1, (text, body)
    return body.index(text)


def _anchor(row: Row, body: str) -> tuple[str, int, int]:
    """The text the row's obligation is recorded at, and where it starts
    in *body*, the cell's body with its fact masked (`_masked`), so a fact
    that holds the row's own text (the `assert` source beside an `assert`
    row) is not read as the row: (text, offset into body, length)."""
    if row.kind == "ensures":
        return ("", -1, 0)
    if row.kind == "assert":
        text = f"assert({S} <= 7)"
        return (text, _unique(body, text), len(text))
    leads = {"refine_bind": ("let @Small = ", "take_small("),
             "nat_bind": ("let @Nat = ", "take_nat(")}.get(row.kind)
    if leads is not None:
        for lead in leads:
            if lead not in body:
                continue
            start = _unique(body, lead) + len(lead)
            end = body.index(";" if lead.startswith("let") else ",", start)
            return (body[start:end], start, end - start)
        raise AssertionError(body)
    found = "abs(7) - abs(@Subj.0)" if row.kind == "nat_sub" else row.expr
    assert found is not None
    return (found, _unique(body, found), len(found))


def _line_col(program: str, offset: int) -> tuple[int, int]:
    before = program[:offset]
    return (before.count("\n") + 1, offset - (before.rfind("\n") + 1) + 1)


def _precedes(row: Row, position: str) -> bool:
    """Whether a fact learned at *position* precedes *row*'s point."""
    if row.kind == "ensures":
        return position in ("earlier_stmt", "later_stmt")
    if position not in _BEFORE:
        return False
    kinds = _BEFORE[position]
    return kinds is None or row.kind in kinds


def _cells() -> list[tuple[str, str, str]]:
    out = []
    for kind, row in ROWS.items():
        for position in POSITIONS:
            for name, source in SOURCES.items():
                if _body(row, source, position) is not None:
                    out.append((kind, position, name))
    return out


CELLS = _cells()

def _masked(row: Row, source: Source, position: str) -> str:
    """The cell's body with its fact replaced by as many `#`: the same
    offsets, and no copy of the row's text inside the fact."""
    body = _body(row, replace(source, fact="#" * len(source.fact)),
                 position)
    assert body is not None
    return body


def _row_status(verified: pipeline.Verified, row: Row, program: str,
                masked: str, body: str) -> str:
    """The status of the cell's own row: the obligation of *row*'s kind in
    `t` recorded at the row's text (the innermost, where an enclosing node
    of the same kind starts at the same place)."""
    rows = [o for o in verified.obligations
            if o.fn_name == "t" and o.kind == row.kind]
    if row.kind == "ensures":
        assert len(rows) == 1, rows
        return str(rows[0].status)
    _text, offset, _length = _anchor(row, masked)
    at = _line_col(program, program.index(body) + offset)
    found = [o for o in rows if (o.line, o.column) == at]
    assert found, (at, [(o.line, o.column, o.status) for o in rows])
    found.sort(key=lambda o: (o.end_line, o.end_column))
    return str(found[0].status)


def _signature(ran: pipeline.Ran) -> tuple[str, str, str] | None:
    """Where a run stopped: the trap's kind, its innermost function, and
    its message."""
    if ran.trap is None:
        return None
    frames = getattr(ran.trap, "frames", None) or []
    func = frames[0].func if frames else ""
    return (str(getattr(ran.trap, "kind", "")), func,
            str(ran.trap))


def _run_at_eight(program: str) -> pipeline.Ran:
    """`main_t(8)`, which compiled and either returned or trapped: a
    program code generation refuses has no signature to compare."""
    ran = pipeline.run(program, "main_t", [8], file=FILE)
    assert ran.ok or ran.trap is not None, [
        d.format() for d in ran._refusal()]
    return ran


@functools.cache
def _row_alone_signature(kind: str, position: str) -> tuple[str, str, str] | None:
    """Where the row itself stops the run at 8: the cell's program with the
    fact replaced by `0`."""
    row = ROWS[kind]
    silent = Source("0", "add2({row}, 0)")
    body = _body(row, silent, position)
    assert body is not None
    return _signature(_run_at_eight(_program(row, silent, body)))


@pytest.mark.parametrize("kind,position,source", [
    pytest.param(*cell, id="-".join(cell)) for cell in CELLS])
def test_a_row_is_proved_only_by_facts_before_it(
        kind: str, position: str, source: str) -> None:
    row, src = ROWS[kind], SOURCES[source]
    body = _body(row, src, position)
    assert body is not None
    program = _program(row, src, body)
    verified = pipeline.verify(program, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    status = _row_status(verified, row, program,
                         _masked(row, src, position), body)
    if not _precedes(row, position):
        assert status != "verified"
        return
    if status != "verified":
        return
    # A fact before the row proved it: the run at the violating input
    # must not stop at the row's own check.
    ran = _run_at_eight(program)
    alone = _row_alone_signature(kind, position)
    assert alone is not None, "the row alone does not stop the run at 8"
    assert _signature(ran) != alone, (_signature(ran), alone)


def test_the_matrix_covers_every_row_kind_position_and_source() -> None:
    kinds = {k for k, _p, _s in CELLS}
    positions = {p for _k, p, _s in CELLS}
    sources = {s for _k, _p, s in CELLS}
    assert kinds == set(ROWS)
    assert positions == set(POSITIONS)
    assert sources == set(SOURCES)


# =====================================================================
# The path to an arm (#1925's third route): a fact learned in a `match`
# arm holds on the paths that take the arm, so it proves a row only on
# such a path.  Before, an arm's facts were held under the arm's own
# condition and not under the path to the `match`, so they reached the
# other branch of an `if`.  The two route programs, then the class.
# =====================================================================

_R3_IF_DIV = """\
type Small = { @Int | @Int.0 < 10 };

private fn mkt(@Int -> @Tuple<Int, Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(@Int.0 + 5, 0)
}

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Tuple<Int, Int> = mkt(@Int.0);
  if @Int.0 > 5 then {
    let @Tuple<Small, Int> = @Tuple<Int, Int>.0;
    match @Tuple<Small, Int>.0 { Tuple(@Small, @Int) -> @Small.0 }
  } else {
    match @Tuple<Int, Int>.0 { Tuple(@Int, @Int) -> 100 / (10 - @Int.1) }
  }
}
"""

_R3_IF_ENSURES = """\
type Pos = { @Int | @Int.0 > 0 };

private fn need(@Tuple<Pos, Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  1
}

public fn go(@Tuple<Int, Int> -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  let Tuple<@Int, @Int> = @Tuple<Int, Int>.0;
  if @Int.1 > 5 then {
    let @Int = need(@Tuple<Int, Int>.0);
    let @Tuple<Nat, Int> = @Tuple<Int, Int>.0;
    match @Tuple<Nat, Int>.0 {
      Tuple(@Nat, @Int) -> nat_to_int(@Nat.0)
    }
  } else {
    @Int.1
  }
}

public fn main_go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  go(Tuple(@Int.0, 0))
}
"""

def test_repro_an_arm_fact_in_the_other_branch_does_not_reach_a_division() -> None:
    """`mkt` states nothing of its result, so the division refutes at a
    first component of 10, which the `else` branch reaches at 5; the
    `then` branch's narrowing to `Small` made it a runtime check."""
    verified = pipeline.verify(_R3_IF_DIV, file=FILE)
    rows = [(o.status, o.error_code) for o in verified.obligations
            if o.fn_name == "go" and o.kind == "div_zero"]
    assert rows == [("violated", "E526")]
    ran = pipeline.run(_R3_IF_DIV, "go", [5], file=FILE)
    assert ran.trap is not None and "division by zero" in str(ran.trap).lower()


def test_repro_an_arm_fact_in_the_other_branch_does_not_prove_the_ensures() -> None:
    verified = pipeline.verify(_R3_IF_ENSURES, file=FILE)
    rows = [o.status for o in verified.obligations
            if o.fn_name == "go" and o.kind == "ensures"]
    ran = pipeline.run(_R3_IF_ENSURES, "main_go", [-3], file=FILE)
    assert ran.trap is not None and "postcondition" in str(ran.trap).lower()
    assert rows == ["violated"]


# The class: a row reads the first component of a tuple parameter, and an
# arm learns that the component is non-negative, at each position relative
# to the row's path.  `go`'s run passes the component -3, and the Option
# that takes the row's path.

_ARM_PRELUDE = """\
type Pos = { @Int | @Int.0 > 0 };
type IntToInt = fn(Int -> Int) effects(pure);

private fn need(@Tuple<Pos, Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  1
}

private fn need_nn(@Int -> @Int)
  requires(@Int.0 >= 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

"""

#: The arm's fact, as an expression of type `Int`: a `match` on the
#: component narrowed to `Nat` (its check makes the fact established), and
#: the same after the call whose argument check states `Pos` of it.
ARM_SOURCES = {
    "nat_arm": ("{ let @Tuple<Nat, Int> = @Tuple<Int, Int>.0; match "
                "@Tuple<Nat, Int>.0 { Tuple(@Nat, @Int) -> "
                "nat_to_int(@Nat.0) } }"),
    "first_arm": ("{ let @Tuple<Nat, Int> = @Tuple<Int, Int>.0; match "
                  "@Tuple<Nat, Int>.0 { Tuple(@Nat, @Int) -> "
                  "nat_to_int(@Nat.0), _ -> 0 } }"),
    "checked_arm": ("{ let @Int = need(@Tuple<Int, Int>.0); "
                    "let @Tuple<Nat, Int> = @Tuple<Int, Int>.0; match "
                    "@Tuple<Nat, Int>.0 { Tuple(@Nat, @Int) -> "
                    "nat_to_int(@Nat.0) } }"),
}

#: The row's path returns the component, `@Int.{i}`; the row kind's own
#: row is on that path, ahead of the return.  (path expression, the text
#: the row is recorded at, what the run's trap says when the row stops it)
ARM_ROWS = {
    "ensures": ("@Int.{i}", None, "postcondition"),
    "call_pre": ("{{ let @Int = need_nn(@Int.{i}); @Int.{j} }}", "need_nn(@Int.",
                 "precondition"),
    "div_zero": ("{{ let @Int = 100 / (@Int.{i} + 3); @Int.{j} }}", "100 / (",
                 "division by zero"),
}

#: (body, the Option the run passes).  `{r}` is the row's path with the
#: component at `@Int.1`, `{r2}` after one more `let @Int`.
ARM_POSITIONS = {
    # The control: the fact is learned on the row's path, before it.
    "same_path": ("let @Int = {f};\n  {r2}", "None"),
    "other_branch": ("if @Int.1 > 5 then {{ {f} }} else {{ {r} }}", "None"),
    "earlier_arm": ("match @Option<Bool>.0 {{\n    Some(@Bool) -> {f},\n"
                    "    None -> {r}\n  }}", "None"),
    "later_arm": ("match @Option<Bool>.0 {{\n    Some(@Bool) -> {r},\n"
                  "    None -> {f}\n  }}", "Some(true)"),
    "after_if": ("let @Int = if @Int.1 > 5 then {{ {f} }} else {{ 0 }};\n"
                 "  {r2}", "None"),
    "after_match": ("let @Int = match @Option<Bool>.0 {{\n"
                    "    Some(@Bool) -> {f},\n    None -> 0\n  }};\n  {r2}",
                    "None"),
    "nested_arm": ("match @Option<Bool>.0 {{\n    Some(@Bool) -> if @Bool.0 "
                   "then {{ {f} }} else {{ {r} }},\n    None -> 0\n  }}",
                   "Some(false)"),
    "in_closure": ("let @IntToInt = fn(@Int -> @Int) effects(pure) "
                   "{{ {f} }};\n  {r}", "None"),
    "in_handler": ("let @Int = handle[Exn<Int>] {{\n    throw(@Int) -> {{ {f} }}\n"
                   "  }} in {{ 0 }};\n  {r2}", "None"),
}


def _arm_program(kind: str, source: str, position: str) -> str:
    path, _text, _trap = ARM_ROWS[kind]
    body, option = ARM_POSITIONS[position]
    return (_ARM_PRELUDE
            + "public fn go(@Tuple<Int, Int>, @Option<Bool> -> @Int)\n"
            "  requires(true)\n  ensures(@Int.result >= 0)\n  effects(pure)\n"
            "{\n  let Tuple<@Int, @Int> = @Tuple<Int, Int>.0;\n  "
            + body.format(f=ARM_SOURCES[source],
                          r=path.format(i=1, j=2), r2=path.format(i=2, j=3))
            + "\n}\n\npublic fn main_go(@Int -> @Int)\n  requires(true)\n"
            "  ensures(true)\n  effects(pure)\n{\n"
            f"  go(Tuple(@Int.0, 0), {option})\n}}\n")


ARM_CELLS = [(k, p, s) for k in ARM_ROWS for p in ARM_POSITIONS
             for s in ARM_SOURCES]


@pytest.mark.parametrize("kind,position,source", [
    pytest.param(*cell, id="-".join(cell)) for cell in ARM_CELLS])
def test_an_arms_fact_proves_a_row_only_on_a_path_that_took_the_arm(
        kind: str, position: str, source: str) -> None:
    program = _arm_program(kind, source, position)
    verified = pipeline.verify(program, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    _path, text, trap = ARM_ROWS[kind]
    rows = [o for o in verified.obligations
            if o.fn_name == "go" and o.kind == kind]
    if text is not None:
        at = _line_col(program, program.index(text))
        rows = [o for o in rows if (o.line, o.column) == at]
    assert len(rows) <= 1, [(o.line, o.column, o.status) for o in rows]
    # A user callee's precondition discharged at its call leaves no record
    # (its check is in the callee's prologue): no row is a proof.
    assert rows or kind == "call_pre"
    status = rows[0].status if rows else "verified"
    if position != "same_path":
        assert status != "verified"
        return
    # The positive control: on the arm's own path its fact proves the
    # function's `ensures`, for a lone arm and for an arm ahead of a
    # default alike, so withholding an arm's facts on every path fails
    # here.  Every source's fact rests on the `Nat` narrowing, a runtime
    # check, so a walked operation row reading it is disclosed as checked
    # at run time (E532 for the call); the third matrix's sources are
    # established, and its rows are required `verified`.
    if kind == "ensures":
        assert status == "verified", status
    if status == "verified":
        ran = pipeline.run(program, "main_go", [-3], file=FILE)
        assert ran.ok or ran.trap is not None, [
            d.format() for d in ran._refusal()]
        assert ran.trap is None or trap not in str(ran.trap).lower()


# --- The other direction: a goal every path establishes is proved ------
#
# Spec §6.4.3: an obligation after an `if` or a `match` is discharged when
# its goal holds on every path that reaches it, each path resting on its
# own facts.  `g`'s `ensures` is the fact on one path; the other path
# yields `{alt}`.  With `alt` 1 every path establishes the goal and the
# row must be `verified`; with 0 the path that skips `g` breaks it, the
# row must not be, and the run down that path stops at the row.  In
# `in_arm` the row is inside the arm that called `g`, so the arm's own
# fact proves it whatever the other arm yields (its `ensures` row is the
# join's).

_JOIN_PRELUDE = """\
private fn g(@Unit -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
  7
}

private fn need_pos(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

"""

#: (the row on a value `{v}`, the text the row is recorded at, the
#: `ensures` clause, what the run's trap says when the row stops it)
JOIN_ROWS = {
    "ensures": ("{v}", None, "@Int.result > 0", "postcondition"),
    "div_zero": ("100 / {v}", "100 / ", "true", "division by zero"),
    "call_pre": ("need_pos({v})", "need_pos(@Int.", "true", "precondition"),
}

#: (body over the row `{row}` and the other path's value `{alt}`, the
#: call of `go` that takes `g`'s path, the call that takes the other)
JOIN_POSITIONS = {
    "join_if": ("let @Int = if @Bool.0 then {{ g(()) }} else {{ {alt} }};\n"
                "  {row}", "go(true, None)", "go(false, None)"),
    "join_match": ("let @Int = match @Option<Bool>.0 {{\n"
                   "    Some(@Bool) -> g(()),\n    _ -> {alt}\n  }};\n  {row}",
                   "go(false, Some(true))", "go(false, None)"),
    "in_arm": ("match @Option<Bool>.0 {{\n    Some(@Bool) -> {{\n"
               "      let @Int = g(());\n      {row}\n    }},\n"
               "    _ -> {alt}\n  }}", "go(false, Some(true))",
               "go(false, None)"),
}


def _join_program(kind: str, position: str, alt: int) -> str:
    row, _text, ensures, _trap = JOIN_ROWS[kind]
    body, taken, other = JOIN_POSITIONS[position]
    return (_JOIN_PRELUDE
            + "public fn go(@Bool, @Option<Bool> -> @Int)\n"
            f"  requires(true)\n  ensures({ensures})\n  effects(pure)\n{{\n  "
            + body.format(row=row.format(v="@Int.0"), alt=alt)
            + "\n}\n\npublic fn main_taken(@Int -> @Int)\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {taken}\n}}\n\n"
            "public fn main_other(@Int -> @Int)\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {other}\n}}\n")


JOIN_CELLS = [(k, p, a) for k in JOIN_ROWS for p in JOIN_POSITIONS
              for a in (1, 0)]


@pytest.mark.parametrize("kind,position,alt", [
    pytest.param(*cell, id=f"{cell[0]}-{cell[1]}-alt{cell[2]}")
    for cell in JOIN_CELLS])
def test_a_goal_every_path_establishes_is_proved_after_the_join(
        kind: str, position: str, alt: int) -> None:
    program = _join_program(kind, position, alt)
    verified = pipeline.verify(program, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    _row, text, _ensures, trap = JOIN_ROWS[kind]
    rows = [o for o in verified.obligations
            if o.fn_name == "go" and o.kind == kind]
    if text is not None:
        at = _line_col(program, program.index(text))
        rows = [o for o in rows if (o.line, o.column) == at]
    assert len(rows) <= 1, [(o.line, o.column, o.status) for o in rows]
    # A user callee's precondition discharged at its call leaves no record.
    assert rows or kind == "call_pre"
    status = rows[0].status if rows else "verified"
    proved = alt == 1 or (position == "in_arm" and kind != "ensures")
    for main in ("main_taken", "main_other"):
        ran = pipeline.run(program, main, [0], file=FILE)
        assert ran.ok or ran.trap is not None, [
            d.format() for d in ran._refusal()]
        stopped = ran.trap is not None and trap in str(ran.trap).lower()
        assert stopped == (not proved and main == "main_other"), (
            main, ran.trap)
    assert (status == "verified") == proved, status
