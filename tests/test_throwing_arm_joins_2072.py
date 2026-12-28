"""Class instrument for #2072: an arm that ends the run contributes no value
to an `if` or a `match`.

A `throw` and an `IO.exit` are of type `Never`, which has no term, and one
such arm made the whole join an unknown: a path only the unknown reaches was
a violation, and valid programs were refused.  The join now has two things:
the other arms' value, and the fact that no arm that ends the run was taken,
learned at the join's exit (`SmtContext._completed`).

The class: every join with such an arm, against every reader of its value or
of that fact.

- Precision (`test_the_join_is_its_other_arms`): each place the arm can stand
  (`JOINS`), each way it ends the run (`ENDS`), each reader (`READERS`).
  Every row is ``verified``, and so is the control's, where the arm holds a
  value.  A row over the condition alone is the completion fact's, which the
  control does not have.
- Soundness (`test_nothing_a_throw_reaches_reads_the_join`): the same joins in
  a handled body (`BODIES`), against what a run that threw goes on to
  (`REACHED`): the clause, the code after the `handle`, the `ensures`, an
  outer body round an inner handler, an outer clause.  Each program is run on
  both outcomes, and no obligation the run breaks is ``verified``.
"""

from __future__ import annotations

import functools

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/types.py"])

FILE = "cell.vera"

_EXITS = """\
public fn exits(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.exit(3)
}
"""


@functools.cache
def _exit_domain() -> str:
    """The precondition of `IO.exit`, as its row states it.  A program here
    that exits has that row beside the ones its cell is about (#1502)."""
    verified = pipeline.verify(_EXITS, file=FILE)
    [row] = [o for o in verified.obligations if o.kind == "call_pre"]
    assert row.status == "verified", row
    return row.expr_text


def _rows(source: str, kind: str, fn: str = "f") -> list[str]:
    """The statuses of *fn*'s rows of one kind, apart from a trivial clause's
    and from `IO.exit`'s own precondition."""
    verified = pipeline.verify(source, file=FILE)
    assert verified.checked.ok, [
        d.format() for d in verified.checked.diagnostics]
    apart = {"true", _exit_domain()} if kind == "call_pre" else {"true"}
    return [o.status for o in verified.obligations
            if o.fn_name == fn and o.kind == kind and o.expr_text not in apart]


# =====================================================================
# The reported programs
# =====================================================================

_REPORTED = """\
private fn g(@Bool -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  let @Int = <join>;
  if -9 >= @Int.0 then {
    <read>
    -7
  } else {
    5
  }
}
"""

_REPORTED_IF = "if @Bool.0 then { throw(0) } else { 0 }"
_REPORTED_MATCH = "match @Bool.0 { true -> throw(0), false -> 0 }"


def _reported(join: str, read: str) -> str:
    return _REPORTED.replace("<join>", join).replace("<read>", read)


def test_repro_a_narrowing_after_an_if_that_throws() -> None:
    """Refused E503 on a path no run takes."""
    source = _reported(_REPORTED_IF, "let @Nat = @Int.0;")
    assert _rows(source, "nat_bind", "g") == ["verified"]


def test_repro_a_narrowing_after_a_match_that_throws() -> None:
    source = _reported(_REPORTED_MATCH, "let @Nat = @Int.0;")
    assert _rows(source, "nat_bind", "g") == ["verified"]


def test_repro_an_assert_after_an_if_that_throws() -> None:
    """Refused E507."""
    source = _reported(_REPORTED_IF, "assert(false);")
    assert _rows(source, "assert", "g") == ["verified"]


#: Found by the program generator, seed 8000205: the same path in a handler.
_GENERATED = """\
private data Gauge {
  Echo,
  Foxtrot,
  Golf
}

private fn f3(@Gauge, @Bool -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] {
    throw(@Int) -> { 0 }
  } in {
    let @Int = if @Bool.0 then {
      throw(0)
    } else {
      0
    };
    if -9 >= @Int.0 then {
      let @Nat = @Int.0;
      -7
    } else {
      5
    }
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  ()
}
"""


def test_repro_the_generators_program_verifies() -> None:
    assert _rows(_GENERATED, "nat_bind", "f3") == ["verified"]
    assert pipeline.verify(_GENERATED, file=FILE).ok


_HANDLED_NAT = """\
public fn f(@Bool, @Int -> @Int)
  requires(true)
  ensures(<ensures>)
  effects(pure)
{
  handle[Exn<Int>] {
    throw(@Int) -> { <clause>7 }
  } in {
    let @Nat = if @Bool.0 then { throw(0) } else { @Int.0 };
    1
  }
}
"""


def test_repro_an_ensures_is_not_proved_from_a_handled_join() -> None:
    """`f(true, -5)` throws, the clause answers 7, and `@Int.0 >= 0` is
    false: the narrowing the join feeds never ran."""
    source = (_HANDLED_NAT.replace("<ensures>", "@Int.0 >= 0")
              .replace("<clause>", ""))
    assert "verified" not in _rows(source, "ensures")
    ran = pipeline.run(source.replace("@Int.0 >= 0", "true").replace(
        "let @Nat = if @Bool.0 then { throw(0) } else { @Int.0 };",
        "let @Int = if @Bool.0 then { throw(0) } else { @Int.0 };"),
        "f", [1, -5], file=FILE)
    assert ran.value == 7


def test_repro_a_clause_is_not_proved_from_its_handled_join() -> None:
    source = (_HANDLED_NAT.replace("<ensures>", "true")
              .replace("<clause>", "let @Nat = @Int.1; "))
    # The body's narrowing, then the clause's.
    assert _rows(source, "nat_bind").count("verified") == 0


# =====================================================================
# Precision
# =====================================================================

_PRELUDE = """\
type Pos = { @Int | @Int.0 > 0 };

private data Side {
  One,
  Low,
  High
}

private fn side(@Int -> @Side)
  requires(true)
  ensures((@Side.result == Low) == (@Int.0 <= 0))
  effects(pure)
{
  if @Int.0 <= 0 then { Low } else { if @Int.0 == 1 then { One } else { High } }
}

private fn pos(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.0 > 0)
  effects(<Exn<Int>>)
{
  if @Int.0 > 0 then { @Int.0 } else { throw(0) }
}

"""

_FN = """\
public fn f(@Bool, @Int -> @Int)
  requires(true)
  ensures(<ensures>)
  effects(<<effects>>)
{
  <body>
}
"""

#: Where the arm stands.  `<end>` is taken where `@Int.0 <= 0`, and every
#: other arm's value is above 0.
JOINS = {
    "if_then": "if @Int.0 <= 0 then { <end> } else { <value> }",
    "if_else": "if @Int.0 > 0 then { <value> } else { <end> }",
    "match_first": "match side(@Int.0) "
                   "{ Low -> { <end> }, One -> <one>, High -> { <value> } }",
    "match_middle": "match side(@Int.0) "
                    "{ One -> <one>, Low -> { <end> }, High -> { <value> } }",
    "match_last": "match side(@Int.0) "
                  "{ One -> <one>, High -> { <value> }, Low -> { <end> } }",
    "match_default": "match side(@Int.0) "
                     "{ One -> <one>, High -> { <value> }, _ -> { <end> } }",
    "match_two": "match (if @Int.0 < 0 then { Low } else { "
                 "if @Int.0 == 0 then { One } else { High } }) "
                 "{ Low -> { <end> }, One -> { <end> }, High -> { <value> } }",
    "nested": "match @Int.0 { 0 -> { <end> }, 1 -> <one>, "
              "_ -> if @Int.0 < 0 then { <end> } else { <value> } }",
}

#: How the arm ends the run.
ENDS = {
    "throw": "throw(0)",
    "exit": "IO.exit(3)",
    "block": 'IO.print("x"); throw(0)',
    "nested_if": "if @Bool.0 then { throw(0) } else { IO.exit(3) }",
    "nested_match": "match @Bool.0 { true -> IO.exit(3), false -> throw(0) }",
    "thrown_again": "handle[Exn<Int>] { throw(@Int) -> { throw(0) } } "
                    "in { throw(0) }",
}

#: What reads the join: the body past `let @Int = <join>;`, its row's kind,
#: and whether it reads the value (else the condition alone).
READERS = {
    "nat": ("let @Nat = @Int.0; 3", "nat_bind", True),
    "refined": ("let @Pos = @Int.0; 3", "refine_bind", True),
    "assert": ("assert(@Int.0 > 0); 3", "assert", True),
    "div": ("100 / @Int.0", "div_zero", True),
    "call": ("pos(@Int.0)", "call_pre", True),
    "condition": ("assert(@Int.1 > 0); 3", "assert", False),
}


def _program(body: str, ensures: str = "true",
             effects: str = "Exn<Int>, IO") -> str:
    return _PRELUDE + (_FN.replace("<body>", body)
                       .replace("<ensures>", ensures)
                       .replace("<<effects>>", f"<{effects}>"))


def _join(place: str, end: str, value: str = "@Int.0", one: str = "1") -> str:
    return (JOINS[place].replace("<end>", end).replace("<value>", value)
            .replace("<one>", one))


@pytest.mark.parametrize("reader", READERS)
@pytest.mark.parametrize("end", ENDS)
@pytest.mark.parametrize("place", JOINS)
def test_the_join_is_its_other_arms(place: str, end: str, reader: str) -> None:
    read, kind, of_value = READERS[reader]
    source = _program(f"let @Int = {_join(place, ENDS[end])}; {read}")
    assert _rows(source, kind) == ["verified"]
    # The control's arm holds a value, so a run through it goes on.
    control = _program(f"let @Int = {_join(place, '1')}; {read}")
    assert _rows(control, kind) == [
        "verified" if of_value else "tier3"]


@pytest.mark.parametrize("end", ENDS)
@pytest.mark.parametrize("place", JOINS)
def test_the_functions_own_ensures_reads_a_tail_join(
        place: str, end: str) -> None:
    """A run that threw or exited never reaches the `ensures`."""
    source = _program(_join(place, ENDS[end]),
                      "@Int.result > 0 && @Int.0 > 0")
    assert _rows(source, "ensures") == ["verified"]


@pytest.mark.parametrize("end", ENDS)
@pytest.mark.parametrize("place", JOINS)
def test_a_join_with_no_value_still_guards_what_follows(
        place: str, end: str) -> None:
    """A guard statement's value is a `()`, which has no term."""
    guard = _join(place, ENDS[end], "()", "()")
    assert _rows(_program(f"{guard}; 100 / @Int.0"), "div_zero") == [
        "verified"]


@pytest.mark.parametrize("join", [
    "if @Bool.0 then { throw(1) } else { IO.exit(2) }",
    "match @Bool.0 { true -> throw(1), false -> throw(2) }",
], ids=["if", "match"])
def test_a_join_whose_every_arm_ends_the_run_learns_nothing(
        join: str) -> None:
    """Both arms' conditions false is a contradiction, which proves
    anything, and which the premise screen would report."""
    verified = pipeline.verify(
        _program(join, "@Int.result == 7"), file=FILE)
    assert [d.error_code for d in verified.diagnostics] == ["E522"]
    for claim in ("@Int.0 == 7", "@Bool.0", "!@Bool.0"):
        after = _program(f"let @Int = {join}; assert({claim}); 3")
        assert _rows(after, "assert") == ["tier3"], claim


# =====================================================================
# Soundness
# =====================================================================

#: What the handled body does with the join, `<value>` its value arms'.
BODIES = {
    "let": ("let @Int = <join>;", "@Int.0"),
    "nat": ("let @Nat = <join>;", "@Int.0"),
    "refined": ("let @Pos = <join>;", "@Int.0"),
    "call": ("let @Int = <join>;", "chk(@Int.0)"),
    "statement": ("<join>;", "()"),
}


def _handle(body: str, clause: str = "7") -> str:
    return (f"handle[Exn<Int>] {{ throw(@Int) -> {{ {clause} }} }} "
            f"in {{ {body} 1 }}")


#: What a run that threw reaches: the body and `ensures` of `f` round a
#: handled body, and the kind of the row that is false on such a run.
REACHED = {
    "clause": (lambda b: _handle(b, "assert(@Int.1 > 0); 7"), "true",
               "assert"),
    "clause_div": (lambda b: _handle(b, "100 / (if @Int.1 > 0 then { 1 } "
                                        "else { 0 })"), "true", "div_zero"),
    "after": (lambda b: f"let @Int = {_handle(b)}; assert(@Int.1 > 0); 3",
              "true", "assert"),
    "ensures": (_handle, "@Int.0 > 0", "ensures"),
    "outer_body": (
        lambda b: _handle(f"let @Int = {_handle(b)}; assert(@Int.1 > 0);"),
        "true", "assert"),
    "outer_clause": (
        lambda b: _handle(f"let @Int = {_handle(b, 'throw(9)')};",
                          "assert(@Int.1 > 0); 7"), "true", "assert"),
    "after_rethrow": (
        lambda b: "let @Int = " + _handle(
            f"let @Int = {_handle(b, 'throw(9)')};")
        + "; assert(@Int.1 > 0); 3", "true", "assert"),
}

_THROWS = [end for end in ENDS if end not in {"exit", "nested_match"}]


@pytest.mark.parametrize("reached", REACHED)
@pytest.mark.parametrize("body", BODIES)
@pytest.mark.parametrize("end", _THROWS)
@pytest.mark.parametrize("place", JOINS)
def test_nothing_a_throw_reaches_reads_the_join(
        place: str, end: str, body: str, reached: str) -> None:
    handled, value = BODIES[body]
    around, ensures, kind = REACHED[reached]
    join = _join(place, ENDS[end], value, "()" if value == "()" else "1")
    source = _program(around(handled.replace("<join>", join)), ensures, "IO")
    rows = _rows(source, kind)
    assert rows and "verified" not in rows, rows
    if not pipeline.verify(source, file=FILE).ok:
        return  # refused, so no run of it is to be believed
    # `@Bool.0` true: every arm of `_THROWS` throws.
    assert pipeline.run(source, "f", [1, -4], file=FILE).trap is not None
    assert pipeline.run(source, "f", [1, 5], file=FILE).trap is None


# =====================================================================
# What the fact may not say
# =====================================================================

@pytest.mark.parametrize("arm,rest", [
    ("()", 'IO.print("x")'),
    ("let @Map<Int, Int> = map_new(); @Map<Int, Int>.0", "map_new()"),
], ids=["unit", "map"])
@pytest.mark.parametrize("place", ["if_then", "if_else"])
def test_an_arm_with_no_term_is_not_one_that_ends_the_run(
        place: str, arm: str, rest: str) -> None:
    """The arm runs and the code after the join does too."""
    bound = "let @Map<Int, Int> = " if "map" in arm else ""
    source = _program(
        f"{bound}{_join(place, arm, rest)}; assert(@Int.0 > 0); 3")
    assert _rows(source, "assert") == ["tier3"]
    ran = pipeline.run(source, "f", [1, -4], file=FILE)
    assert ran.trap is not None


@pytest.mark.parametrize("place", JOINS)
def test_a_throw_caught_in_its_arm_does_not_end_the_run(place: str) -> None:
    caught = "handle[Exn<Int>] { throw(@Int) -> { 1 } } in { throw(0) }"
    source = _program(
        f"let @Int = {_join(place, caught)}; assert(@Int.1 > 0); 3")
    assert _rows(source, "assert") == ["tier3"]
    assert pipeline.run(source, "f", [1, -4], file=FILE).trap is not None


@pytest.mark.parametrize("join", [
    "if <c> then { throw(0) } else { @Int.0 }",
    "match <c> { true -> throw(0), false -> @Int.0 }",
], ids=["if", "match"])
@pytest.mark.parametrize("read,kind", [
    ("let @Nat = 4 - @Int.0; 3", "nat_bind"),
    ("100 / (@Int.0 - 7)", "div_zero"),
], ids=["nat", "div"])
def test_a_condition_the_solver_chooses_refutes_nothing(
        join: str, read: str, kind: str) -> None:
    """The closure's answer is a stand-in (#1696).  Taken as false past the
    join, it would let the solver pass 9 through, which no run does, and
    refuse a valid program."""
    opaque = ("apply_fn(fn(@Int -> @Bool) effects(pure) { @Int.0 >= 5 }, "
              "@Int.0)")
    source = _program(f"let @Int = {join.replace('<c>', opaque)}; {read}")
    assert _rows(source, kind) == ["tier3"]
    assert pipeline.run(source, "f", [1, 0], file=FILE).trap is None


def test_a_condition_over_an_unread_component_refutes_nothing() -> None:
    """The same, over the placeholder a destructure binds where its source
    has no term."""
    pair = ("apply_fn(fn(@Int -> @Tuple<Int, Int>) effects(pure) "
            "{ Tuple(@Int.0, @Int.0) }, @Int.0)")
    source = _program(
        f"let Tuple<@Int, @Int> = {pair}; let @Int = if @Int.0 >= 5 "
        "then { throw(0) } else { @Int.2 }; 100 / (@Int.0 - 7)")
    assert _rows(source, "div_zero") == ["tier3"]
    assert pipeline.run(source, "f", [1, 0], file=FILE).trap is None


@pytest.mark.parametrize("join", [
    "if @Int.0 == 0 then { let @Int = 100 / @Int.0; throw(@Int.0) } "
    "else { 1 }",
    "if 100 / @Int.0 == 5 || @Int.0 == 0 then { throw(0) } else { 1 }",
    "match @Int.0 { 0 -> { let @Int = 100 / @Int.0; throw(@Int.0) }, "
    "_ -> 1 }",
], ids=["if_arm", "if_condition", "match_arm"])
def test_repro_a_row_inside_the_join_is_not_proved_by_its_exit(
        join: str) -> None:
    """The fact is learned where the join ends.  Read inside the arm, it
    would contradict the arm's own condition, which proves anything."""
    source = _program(f"let @Int = {join}; 3")
    assert _rows(source, "div_zero") == ["violated"]


def test_a_condition_a_callee_leaves_unsaid_is_asked_as_ever() -> None:
    """A call's result is no stand-in: its callee's `ensures` is what is
    known of it, here nothing, and the row is refused as it is with a value
    in the arm and with the narrowing in the branch."""
    vague = _PRELUDE + """\
private fn vague(@Int -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 >= 5
}

"""
    for body in (
            "let @Int = if vague(@Int.0) then { throw(0) } else { @Int.0 }; "
            "let @Nat = 4 - @Int.0; 3",
            "let @Int = if vague(@Int.0) then { 0 } else { @Int.0 }; "
            "let @Nat = 4 - @Int.0; 3",
            "if vague(@Int.0) then { throw(0) } "
            "else { let @Nat = 4 - @Int.0; 3 }"):
        source = vague + _program(body)[len(_PRELUDE):]
        assert _rows(source, "nat_bind") == ["violated"]


def test_a_join_in_another_branch_teaches_this_one_nothing() -> None:
    source = _program(
        "let @Int = if @Bool.0 then { if @Int.0 <= 0 then { throw(0) } "
        "else { 2 } } else { 3 }; assert(@Int.1 > 0); 3")
    assert _rows(source, "assert") == ["tier3"]
    assert pipeline.run(source, "f", [0, -4], file=FILE).trap is not None


@pytest.mark.parametrize("op", ["&&", "||", "==>"])
def test_a_join_in_a_right_operand_teaches_nothing_after_it(op: str) -> None:
    source = _program(
        f"let @Bool = @Bool.0 {op} (if @Int.0 <= 0 then {{ throw(0) }} "
        "else { true }); assert(@Int.0 > 0); 3")
    assert _rows(source, "assert") == ["tier3"]
    skipped = 1 if op == "||" else 0
    assert pipeline.run(
        source, "f", [skipped, -4], file=FILE).trap is not None
