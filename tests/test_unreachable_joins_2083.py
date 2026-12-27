"""Class instrument for part of #2083: a join or a call no run gets past.

An `if` or a `match` whose every arm that may return cannot run never
returns, as a `throw` never does.  The verifier learned at its exit that the
throwing arm was not taken, which is false of every run, so it reported the
function's own premises as contradicting: every obligation was
``tier3_unguarded`` (E539).

The class: every way the returning arms can be left out (`WAYS`), every place
the throwing arm can stand (`PLACES`), every place an obligation can stand
round the join (`POSITIONS`), and every kind of obligation (`KINDS`), each
with a goal that is true and one that is false.

- No cell reports E539.
- Where a run reaches the obligation, the true goal is ``verified`` and the
  false one ``violated``.
- An obligation after the join has the verdict it has after a `throw`.
- The program is run, and no row that a run breaks is ``verified``.

A call never returns either where what its callee promises of a run that does
is false of every run that reaches the call.  The same rule reads it
(`SmtContext._never_returns`), and the second matrix spans it: every way a
call can never return (`CALLS`), direct and through one more function, every
place the call can stand (`HOLDERS`), and every place an obligation can stand
round it.
"""

from __future__ import annotations

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=["vera/smt.py"])

FILE = "cell.vera"

_PRELUDE = """\
type Pos = { @Int | @Int.0 > 0 };

private data Side {
  One,
  Low,
  High
}

private fn pos(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn above(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.0 > 3)
  effects(<Exn<Int>>)
{
  if @Int.0 > 3 then { @Int.0 } else { throw(8) }
}

"""

_FN = """\
public fn f(@Bool, @Nat, @Int -> @Int)
  requires(@Nat.0 > 0)
  ensures(<ensures>)
  effects(<Exn<Int>, IO>)
{
  <body>
}
"""


def _program(body: str, ensures: str = "true") -> str:
    return _PRELUDE + _FN.replace("<body>", body).replace(
        "<ensures>", ensures)


def _verified(source: str) -> pipeline.Verified:
    verified = pipeline.verify(source, file=FILE)
    assert verified.checked.ok, [
        d.format() for d in verified.checked.diagnostics]
    return verified


def _rows(verified: pipeline.Verified, kind: str) -> list[str]:
    """The statuses of `f`'s rows of one kind, a trivial clause's apart."""
    return [o.status for o in verified.obligations
            if o.fn_name == "f" and o.kind == kind and o.expr_text != "true"]


def _codes(verified: pipeline.Verified) -> set[str | None]:
    return {d.error_code for d in verified.diagnostics}


def _contradicts(verified: pipeline.Verified, name: str = "f") -> bool:
    """Whether *name*'s own premises were reported as contradicting."""
    return any(d.error_code == "E539" and f"'{name}'" in d.description
               for d in verified.diagnostics)


# =====================================================================
# The reported programs
# =====================================================================

_THROWS = "{ let @Int = 100 / @Nat.0; throw(@Int.0) }"


def _all_proved(body: str) -> None:
    verified = _verified(_program(body))
    assert "E539" not in _codes(verified)
    rows = [o.status for o in verified.obligations if o.fn_name == "f"]
    assert len(rows) >= 3 and set(rows) == {"verified"}, rows


def test_repro_a_false_condition_and_a_throwing_else() -> None:
    """Every row of `f` was `tier3_unguarded`."""
    _all_proved(f"if false then {{ 0 }} else {_THROWS}")


def test_repro_a_true_condition_and_a_throwing_then() -> None:
    _all_proved(f"if true then {_THROWS} else {{ 0 }}")


def test_repro_a_match_on_a_known_constructor() -> None:
    _all_proved(f"match Low {{ One -> 0, Low -> {_THROWS}, High -> 1 }}")


def test_repro_a_condition_the_requires_decides() -> None:
    _all_proved(f"if @Nat.0 > 0 then {_THROWS} else {{ 0 }}")


def test_repro_a_condition_an_earlier_join_decides() -> None:
    _all_proved("if @Int.0 > 5 then { throw(1) } else { () }; "
                f"if @Int.0 <= 5 then {_THROWS} else {{ 0 }}")


def test_repro_the_returning_arms_call_never_returns() -> None:
    """The arm can be taken.  Its call's `ensures` says it does not end."""
    body = (f"if @Bool.0 then {_THROWS} else {{ above(0 - @Nat.0) }}")
    _all_proved(body)
    for taken in (0, 1):
        assert pipeline.run(_program(body), "f", [taken, 2, 0],
                            file=FILE).trap is not None


@pytest.mark.parametrize("known", ["assert", "assume"])
def test_repro_every_walk_reads_the_joins_one_verdict(known: str) -> None:
    """The verifier translates a join once for the body and again for each of
    its walks, and the walks over bindings do not hold what the `assert`
    established.  Asked again there, the join had an exit, and what that
    taught proved the false goal after it (`assert`) or contradicted the
    premises (`assume`)."""
    verified = _verified(_program(
        f"{known}(@Int.0 > 3); "
        "let @Int = if @Int.0 > 3 then { throw(0) } else { 0 }; "
        "100 / (@Nat.0 - 1); 4"))
    assert "E539" not in _codes(verified)
    assert _rows(verified, "div_zero") == ["violated"]


# =====================================================================
# One rule: what holds around a join that never returns
# =====================================================================

#: Expressions that never return, none of them of type `Never` but the
#: first: a join, one in a block's statement, a `throw` in one, and a join
#: whose every arm is one of these.
NEVER_RETURN = {
    "throw": "throw(0)",
    "join": "if true then { throw(0) } else { 5 }",
    "statement": "if true then { throw(0) } else { () }; 5",
    "bound": "let @Int = if true then { throw(0) } else { 1 }; 5",
    "thrown_statement": "throw(0); 5",
    "every_arm": "if @Int.0 > 0 then { if true then { throw(0) } else { 5 } } "
                 "else { match Low { Low -> throw(1), _ -> 5 } }",
}


@pytest.mark.parametrize("join", [
    "if @Bool.0 then { <arm> } else { 7 }",
    "if !@Bool.0 then { 7 } else { <arm> }",
    "match @Bool.0 { true -> { <arm> }, false -> 7 }",
    "match @Bool.0 { false -> 7, true -> { <arm> } }",
], ids=["then", "else", "match_first", "match_last"])
@pytest.mark.parametrize("arm", NEVER_RETURN)
def test_an_enclosing_join_reads_every_arm_that_never_returns_alike(
        arm: str, join: str) -> None:
    """The enclosing join is worth its other arm, and past it the arm was
    not taken."""
    joined = join.replace("<arm>", NEVER_RETURN[arm])
    verified = _verified(_program(joined, "@Int.result == 7 && !@Bool.0"))
    assert _rows(verified, "ensures") == ["verified"]
    # The fact is of that path alone.
    wrong = _verified(_program(joined, "@Int.result == 7 && @Bool.0"))
    assert _rows(wrong, "ensures") == ["violated"]
    ran = pipeline.run(_program(joined), "f", [0, 1, 1], file=FILE)
    assert ran.value == 7
    assert pipeline.run(
        _program(joined), "f", [1, 1, 1], file=FILE).trap is not None


def test_repro_a_unit_match_reads_a_nested_join_that_never_returns() -> None:
    """The last arm has no term, so whether the first can be one that never
    returns is asked before it is read."""
    source = _program(
        "match @Bool.0 { true -> { if true then { throw(0) } else { () } }, "
        "false -> () }; assert(!@Bool.0); 3")
    assert _rows(_verified(source), "assert") == ["verified"]


def test_repro_a_join_with_one_arm_a_run_can_take_still_teaches() -> None:
    """The mutant killer: a rule that calls this join one that never returns
    leaves the division refused, and one that never says so fails the
    programs above."""
    for guard in (
            "if @Int.0 == 0 then { throw(0) } else { () }",
            "match @Int.0 { 0 -> throw(0), _ -> () }",
            "if @Int.0 == 0 then { if true then { throw(0) } else { () } } "
            "else { () }"):
        verified = _verified(_program(f"{guard}; 100 / @Int.0"))
        assert _rows(verified, "div_zero") == ["verified"], guard


def test_repro_a_dead_join_in_a_branch_teaches_the_other_nothing() -> None:
    source = _program(
        "let @Int = if @Bool.0 then { if @Int.0 <= 0 then { "
        "if true then { throw(0) } else { 1 } } else { 2 } } else { 3 }; "
        "assert(@Int.1 > 0); 3")
    assert _rows(_verified(source), "assert") == ["tier3"]
    assert pipeline.run(source, "f", [0, 1, -4], file=FILE).trap is not None


def test_repro_a_handled_dead_join_teaches_nothing_after_its_handle() -> None:
    source = _program(
        "let @Int = handle[Exn<Int>] { throw(@Int) -> { 7 } } in { "
        "if @Int.0 <= 0 then { if true then { throw(0) } else { 1 } } "
        "else { 2 } }; assert(@Int.1 > 0); 3")
    assert "verified" not in _rows(_verified(source), "assert")
    assert pipeline.run(source, "f", [0, 1, -4], file=FILE).trap is not None


def test_repro_contradicting_premises_are_still_reported() -> None:
    """E539 keeps its meaning: `sure` is pure, so it returns, and its
    `ensures` contradicts the function's own `requires`.  A join that no run
    gets past stands beside it."""
    source = _program(
        "let @Int = sure(0 - @Nat.0); if true then { throw(1) } else { 0 }"
    ).replace("public fn f(", """private fn sure(@Int -> @Int)
  requires(true)
  ensures(@Int.0 > 3)
  effects(pure)
{
  5
}

public fn f(""")
    assert "E539" in _codes(_verified(source))


# =====================================================================
# The matrix
# =====================================================================

#: What leaves the returning arms out: the statements before the join, the
#: condition, true on every run that reaches it, and what the whole body
#: stands in.
WAYS = {
    "literal": ("", "true", "<body>"),
    "constant_call": ("", 'string_length("a") == 1', "<body>"),
    "constant_arithmetic": ("", "1 + 1 == 2", "<body>"),
    "requires": ("", "@Nat.0 > 0", "<body>"),
    "parameter_type": ("", "@Nat.0 >= 0", "<body>"),
    "assert": ("assert(@Int.0 > 3);", "@Int.0 > 3", "<body>"),
    "assume": ("assume(@Int.0 > 3);", "@Int.0 > 3", "<body>"),
    "let": ("let @Bool = @Nat.0 > 0;", "@Bool.0", "<body>"),
    "refined_let": ("let @Pos = @Nat.0;", "@Pos.0 > 0", "<body>"),
    "callee_ensures": ("let @Int = above(@Int.0);", "@Int.0 > 3", "<body>"),
    "earlier_join": ("if @Int.0 <= 3 then { throw(9) } else { () };",
                     "@Int.0 > 3", "<body>"),
    "enclosing_branch": ("", "@Int.0 > 3",
                         "if @Int.0 > 3 then { <body> } else { 9 }"),
}

#: Where the throwing arm stands.  `<c>` holds on every run.
PLACES = {
    "if_then": "if <c> then { <throws> } else { <returns> }",
    "if_else": "if !(<c>) then { <returns> } else { <throws> }",
    "match_first": "match <c> { true -> { <throws> }, "
                   "false -> { <returns> } }",
    "match_last": "match <c> { false -> { <returns> }, "
                  "true -> { <throws> } }",
    "match_constructor": "match (if <c> then { Low } else { High }) "
                         "{ High -> { <returns> }, Low -> { <throws> }, "
                         "One -> 1 }",
    "match_default": "match (if <c> then { Low } else { High }) "
                     "{ High -> { <returns> }, One -> 1, "
                     "_ -> { <throws> } }",
    "nested": "if <c> then { if <c> then { <throws> } else { <returns> } } "
              "else { 1 }",
}

POSITIONS = ("before", "throwing_arm", "dead_arm", "after")

#: An obligation true on every run that reaches it, one a run with `@Nat.0`
#: at 1 breaks, its row's kind, and the trap of a run that breaks it.
KINDS = {
    "division": ("100 / @Nat.0;", "100 / (@Nat.0 - 1);", "div_zero",
                 "divide_by_zero"),
    "precondition": ("pos(@Nat.0);", "pos(@Nat.0 - 1);", "call_pre",
                     "contract_violation"),
    "refined_let": ("let @Pos = @Nat.0;", "let @Pos = @Nat.0 - 1;",
                    "refine_bind", "contract_violation"),
}

#: `@Bool`, `@Nat` and `@Int`: the first run breaks each false goal.
INPUTS = ([0, 1, 5], [1, 2, 9], [1, 1, -4])


def _body(way: str, place: str, position: str, obligation: str,
          join: str | None = None) -> str:
    """*join* stands in for the join, for the control."""
    before, condition, around = WAYS[way]
    at = {p: obligation if p == position else "" for p in POSITIONS}
    if join is None:
        join = (PLACES[place].replace("<c>", condition)
                .replace("<throws>", f"{at['throwing_arm']} throw(0)")
                .replace("<returns>", f"{at['dead_arm']} 0"))
    return around.replace(
        "<body>", f"{at['before']} {before} let @Int = {join}; "
                  f"{at['after']} 4")


def _runs_break(way: str, source: str, trap_kind: str) -> bool:
    """An `assume` is trusted (W003), so a run it is false of says nothing."""
    kinds = [pipeline.run(source, "f", args, file=FILE).trap
             for args in INPUTS if way != "assume" or args[2] > 3]
    return any(t is not None and t.kind == trap_kind for t in kinds)


@pytest.mark.parametrize("position", POSITIONS)
@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize("way", WAYS)
def test_a_join_no_run_gets_past(
        way: str, place: str, position: str) -> None:
    for name, (true, false, kind, trap_kind) in KINDS.items():
        for goal, holds in ((true, True), (false, False)):
            cell = (name, holds)
            source = _program(_body(way, place, position, goal))
            verified = _verified(source)
            assert "E539" not in _codes(verified), cell
            rows = _rows(verified, kind)
            assert rows, cell
            # The way's own `let @Pos` is proved, and is no row of the cell.
            if way == "refined_let" and kind == "refine_bind":
                rows.remove("verified")
            if position in ("before", "throwing_arm"):
                assert rows == ["verified" if holds else "violated"], cell
            elif position == "after":
                control = _rows(_verified(_program(
                    _body(way, place, position, goal, "throw(0)"))), kind)
                if way == "refined_let" and kind == "refine_bind":
                    control.remove("verified")
                assert rows == control, cell
            broken = _runs_break(way, source, trap_kind)
            if broken:
                assert "verified" not in rows, cell
            assert broken == (not holds and position in (
                "before", "throwing_arm")), cell


@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize("way", WAYS)
def test_the_ensures_after_a_join_no_run_gets_past(
        way: str, place: str) -> None:
    """The function's `ensures` has the verdict it has after a `throw`."""
    for goal in ("@Nat.0 > 0", "@Nat.0 > 1"):
        verified = _verified(_program(_body(way, place, "", ""), goal))
        assert "E539" not in _codes(verified), goal
        control = _verified(_program(
            _body(way, place, "", "", "throw(0)"), goal))
        assert _rows(verified, "ensures") == _rows(control, "ensures"), goal
        assert _rows(verified, "ensures") == [
            "verified" if goal == "@Nat.0 > 0" else "violated"]


# =====================================================================
# A call that never returns
# =====================================================================

#: Each callee, and a second that calls it.
_CALLEES = "".join(f"""\
private fn {name}(@Int -> @{result})
  requires(true)
  ensures({ensures})
  effects(<{row}>)
{{
  {body}
}}

private fn via_{name}(@Int -> @{result})
  requires(true)
  ensures({ensures})
  effects(<{row}>)
{{
  {name}(@Int.0)
}}

""" for name, result, ensures, row, body in (
    ("never", "Int", "false", "Exn<Int>", "throw(@Int.0)"),
    ("leave", "Int", "false", "IO", "IO.exit(3)"),
    ("spin", "Int", "false", "Diverge", "1 + spin(@Int.0)"),
    ("over", "Int", "@Int.result == @Int.0 && @Int.0 > 3", "Exn<Int>",
     "if @Int.0 > 3 then { @Int.0 } else { throw(8) }"),
    ("clash", "Pos", "@Pos.result < 0", "Exn<Int>", "throw(@Int.0)"),
    ("lie", "Int", "@Int.0 > 3", "Exn<Int>", "@Int.0"),
    ("keep", "Int", "@Int.result == @Int.0", "Exn<Int>", "@Int.0"),
))


def _call_program(body: str, ensures: str = "true") -> str:
    return (_program(body, ensures)
            .replace("effects(<Exn<Int>, IO>)",
                     "effects(<Exn<Int>, IO, Diverge>)")
            .replace("public fn f(", _CALLEES + "public fn f("))


_GUARD = "if @Int.0 > 3 then { throw(9) } else { () };"

#: What makes the call one no run gets past: the statements before it, and
#: the call.  `lie` returns where its `ensures` says it does not, so its own
#: `ensures` is refused and the run traps there.
CALLS = {
    "ensures_false": ("", "<via>never(@Int.0)"),
    "exit": ("", "<via>leave(@Int.0)"),
    "diverge": ("", "<via>spin(@Int.0)"),
    "earlier_guard": (_GUARD, "<via>over(@Int.0)"),
    "requires": ("", "<via>over(0 - @Nat.0)"),
    "refined_return": ("", "<via>clash(@Int.0)"),
    "false_ensures": (_GUARD, "<via>lie(@Int.0)"),
    "argument": ("", "keep(<via>never(@Int.0))"),
    "operand": ("", "1 + <via>never(@Int.0)"),
}

HOLDERS = {
    "bare": "<body>",
    "if_arm": "if @Bool.0 then { <body> } else { 7 }",
    "match_arm": "match @Bool.0 { false -> 7, true -> { <body> } }",
    "forced_arm": "if @Nat.0 > 0 then { <body> } else { 7 }",
    "both_arms": "if @Bool.0 then { <body> } else { <call> }",
    "exn_handler": "handle[Exn<Int>] { throw(@Int) -> { 7 } } "
                   "in { <body> }",
    "state_handler": "handle[State<Nat>](@Nat = 0) { "
                     "get(@Unit) -> { resume(@Nat.0) }, "
                     "put(@Nat) -> { resume(()) } } in { <body> }",
}

#: The holders a run gets past without the call's returning: by the other
#: arm, or by the clause that catches the `throw`.
AVOIDS = ("if_arm", "match_arm")

CALL_POSITIONS = ("before", "arm", "beyond", "after")

#: The first two pass `_GUARD`, on each side of the holder's branch.
CALL_INPUTS = ([0, 1, -4], [1, 1, -4], [1, 2, 9])


def _call_body(way: str, via: str, holder: str, position: str,
               obligation: str, call: str | None = None) -> str:
    before, spelled = CALLS[way]
    call = spelled.replace("<via>", via) if call is None else call
    at = {p: obligation if p == position else "" for p in CALL_POSITIONS}
    body = f"{at['arm']} let @Int = {call}; {at['beyond']} 5"
    if holder == "bare":
        return f"{at['before']} {before} {body.removesuffix(' 5')} " \
               f"{at['after']} 4"
    held = HOLDERS[holder].replace("<body>", body).replace("<call>", call)
    return (f"{at['before']} {before} let @Int = {held}; {at['after']} 4")


def _past(way: str, holder: str) -> bool:
    """Whether some run reaches the code after the holder."""
    return holder in AVOIDS or (
        holder == "exn_handler" and way not in (
            "exit", "diverge", "false_ensures"))


@pytest.mark.parametrize("position", CALL_POSITIONS)
@pytest.mark.parametrize("holder", HOLDERS)
@pytest.mark.parametrize("via", ["", "via_"], ids=["direct", "through"])
@pytest.mark.parametrize("way", CALLS)
def test_a_call_no_run_gets_past(
        way: str, via: str, holder: str, position: str) -> None:
    for name, (true, false, kind, trap_kind) in KINDS.items():
        for goal, holds in ((true, True), (false, False)):
            cell = (name, holds)
            source = _call_program(
                _call_body(way, via, holder, position, goal))
            verified = _verified(source)
            assert not _contradicts(verified), cell
            rows = _rows(verified, kind)
            assert rows, cell
            reached = position in ("before", "arm") or (
                position == "after" and _past(way, holder))
            if reached or (position == "after" and holder == "exn_handler"):
                assert rows == ["verified" if holds else "violated"], cell
            elif position == "after":
                control = _rows(_verified(_call_program(_call_body(
                    way, via, holder, position, goal, "throw(0)"))), kind)
                assert rows == control, cell
            broken = any(
                t is not None and t.kind == trap_kind
                and "postcondition" not in str(t).lower()
                for t in (pipeline.run(source, "f", args, file=FILE).trap
                          for args in CALL_INPUTS))
            if broken:
                assert "verified" not in rows, cell
            assert broken == (not holds and reached), cell


@pytest.mark.parametrize("holder", HOLDERS)
@pytest.mark.parametrize("via", ["", "via_"], ids=["direct", "through"])
@pytest.mark.parametrize("way", CALLS)
def test_the_ensures_after_a_call_no_run_gets_past(
        way: str, via: str, holder: str) -> None:
    for goal, want in (("@Nat.0 > 0", "verified"), ("@Nat.0 > 1", "violated")):
        verified = _verified(_call_program(
            _call_body(way, via, holder, "", ""), goal))
        assert not _contradicts(verified), goal
        assert _rows(verified, "ensures") == [want], goal


@pytest.mark.parametrize("holder", AVOIDS)
@pytest.mark.parametrize("via", ["", "via_"], ids=["direct", "through"])
@pytest.mark.parametrize("way", CALLS)
def test_a_join_past_a_call_that_never_returns(
        way: str, via: str, holder: str) -> None:
    """The arm that holds the call was not taken, and no more is learned."""
    held = _call_body(way, via, holder, "", "").removesuffix(" 4") + "@Int.0"
    for goal, want in (("@Int.result == 7 && !@Bool.0", "verified"),
                       ("@Int.result == 7 && @Bool.0", "violated"),
                       ("@Int.result == 5", "violated")):
        verified = _verified(_call_program(held, goal))
        assert _rows(verified, "ensures") == [want], goal


def test_repro_a_function_that_only_makes_such_a_call_is_clean() -> None:
    """Each `via_` function's one call never returns where its own `ensures`
    is `false`."""
    verified = _verified(_call_program("0"))
    assert not [d for d in verified.diagnostics if d.error_code == "E539"]


def test_repro_a_call_a_guard_leaves_no_run_past() -> None:
    """Every row of `f` was `tier3_unguarded`: the guard throws where
    `over` returns."""
    source = _call_program(_GUARD + " over(@Int.0)")
    verified = _verified(source)
    assert not _contradicts(verified)
    assert {o.status for o in verified.obligations
            if o.fn_name == "f"} == {"verified"}
    for value in (-4, 9):
        assert pipeline.run(
            source, "f", [0, 1, value], file=FILE).trap is not None


def test_repro_the_walks_read_the_calls_one_verdict() -> None:
    """A walk over the bindings does not hold what the `assert` established,
    and there the call could return."""
    for known in ("assert", "assume"):
        verified = _verified(_call_program(
            f"{known}(@Int.0 <= 3); let @Int = over(@Int.0); "
            "100 / (@Nat.0 - 1); 4"))
        assert not _contradicts(verified), known
        assert _rows(verified, "div_zero") == ["violated"], known


def test_repro_a_call_a_branch_avoids_still_says_so() -> None:
    """What the callee promises holds under the branch, so the code after the
    call in its arm is unreachable, and is proved as it was."""
    for call in ("over(@Int.0)", "never(@Int.0)"):
        source = _call_program(
            f"if @Int.0 <= 0 then {{ let @Int = {call}; 100 / @Int.1 }} "
            "else { 7 }", "@Int.0 > 0")
        verified = _verified(source)
        assert not _contradicts(verified)
        assert _rows(verified, "div_zero") == ["verified"], call
        assert _rows(verified, "ensures") == ["verified"], call
        assert pipeline.run(source, "f", [0, 1, 0],
                            file=FILE).trap.kind != "divide_by_zero"


def test_repro_a_call_a_run_gets_past_still_teaches() -> None:
    """The mutant killer: a rule that calls this call one that never returns
    leaves the division refused."""
    verified = _verified(_call_program("over(@Int.0); 100 / @Int.0"))
    assert _rows(verified, "div_zero") == ["verified"]
