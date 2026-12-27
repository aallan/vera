"""The class instrument for #509's rule on a goal the premises prove in code
a known value shows is never reached (spec §6.4.2).

A known call's value can prove a goal.  It cannot excuse a wrong one by
making its code unreachable.  The class is every goal such code holds:

- the kind of obligation (:data:`KINDS`), a built-in call's precondition
  among them;
- what the goal says (:data:`KINDS` again): right wherever its guard holds,
  wrong whatever the known calls return, or wrong under the guard and right
  at the value they do return;
- the guard it stands under (:data:`GUARDS`);
- where the guard's value comes from (:data:`SOURCES`), and so whether the
  code is reached, is unreachable through a known call, or is unreachable
  through a literal.

What each cell is, the generator knows as it writes it.  :func:`_expected`
is the rule's table over those facts, and nothing asks the verifier, or an
earlier one, what to expect.  A run is the second oracle: a cell that is
reached stops exactly where the table refuses it, and nothing a run breaks
is proved.
"""

from __future__ import annotations

from typing import Any, NamedTuple

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/evaluate.py"])

HELPERS = '''\
type Pos = { @Int | @Int.0 > 0 };
private fn needs_pos(@Int -> @Int) requires(@Int.0 > 0) ensures(true) effects(pure) { @Int.0 }
private fn take(@Nat -> @Int) requires(true) ensures(true) effects(pure) { nat_to_int(@Nat.0) }
'''


class Goal(NamedTuple):
    """An expression of type `Int`, and whether its one obligation of the
    kind is false wherever its guard holds, whatever the known calls return
    (*whatever*), and false at the value 0, which they do return where the
    guard does not hold (*at_value*)."""

    text: str
    whatever: bool
    at_value: bool


LARGEST = "9223372036854775807"

#: Each kind by its row's kind, its code, and its goals.  `@Int.0` and
#: `@Nat.0` are the source's value: 0 where the guard, `0 < @Int.0 < 9`,
#: does not hold, and 3 where it does.  `@Nat.1` is 1.
KINDS: dict[str, tuple[str, str, dict[str, Goal]]] = {
    "div": ("div_zero", "E526", {
        "right": Goal("100 / @Int.0", False, True),
        "wrong": Goal("100 / (@Int.0 - @Int.0)", True, True)}),
    "rem": ("div_zero", "E526", {
        "right": Goal("100 % @Int.0", False, True),
        "wrong": Goal("100 % (@Int.0 - @Int.0)", True, True)}),
    "index": ("index_bounds", "E527", {
        "right": Goal("@Array<Int>.0[@Int.0 - 1]", False, True),
        "wrong": Goal("@Array<Int>.0[0 - @Int.0 - 1]", True, True),
        "wrong_under_guard": Goal("@Array<Int>.0[0 - @Int.0]", True, False)}),
    "nat_sub": ("nat_sub", "E502", {
        "right": Goal("take(@Nat.0 - @Nat.1)", False, True),
        "wrong": Goal("take(@Nat.1 - (@Nat.1 + @Nat.1 + @Nat.0))", True, True),
        "wrong_under_guard": Goal(
            "take(@Nat.1 - (@Nat.1 + @Nat.0))", True, False)}),
    "nat_bind": ("nat_bind", "E503", {
        "right": Goal("take(@Nat.0 - 1)", False, True),
        "wrong": Goal("take(0 - (@Nat.0 + 1))", True, True)}),
    "overflow": ("int_overflow", "E528", {
        "right": Goal(f"{LARGEST} + (1 - @Int.0)", False, True),
        "wrong": Goal(f"{LARGEST} + (@Int.0 + 1)", True, True),
        "wrong_under_guard": Goal(f"{LARGEST} + @Int.0", True, False)}),
    "user_call": ("call_pre", "E501", {
        "right": Goal("needs_pos(@Int.0)", False, True),
        "wrong": Goal("needs_pos(0 - @Int.0)", True, True)}),
    "assert": ("assert", "E507", {
        "right": Goal("{ assert(@Int.0 > 0); 1 }", False, True),
        "wrong": Goal("{ assert(@Int.0 != @Int.0); 1 }", True, True)}),
    "narrow": ("refine_bind", "E505", {
        "right": Goal("{ let @Pos = @Int.0; 1 }", False, True),
        "wrong": Goal("{ let @Pos = 0 - @Int.0; 1 }", True, True)}),
    "built_in": ("call_pre", "E501", {
        "right": Goal('string_char_code("abcdefgh", @Int.0 - 1)', False, True),
        "wrong": Goal(
            'string_char_code("abcdefgh", 0 - @Int.0 - 1)', True, True),
        "wrong_under_guard": Goal(
            'string_char_code("abcdefgh", 0 - @Int.0)', True, False)}),
}

#: Each source by the `let` of the value the guard reads, and what shows
#: that the guard fails: nothing (it holds), a known call, or a literal.
SOURCES: dict[str, tuple[str, str]] = {
    "text_let": ('let @String = ""; let @Nat = string_length(@String.0);',
                 "known"),
    "one_call": ('let @Nat = string_length(string_lower(""));', "known"),
    "call_of_call": (
        'let @Nat = string_length(string_concat(string_lower(""), ""));',
        "known"),
    "literal": ("let @Nat = 0;", "literal"),
    "reached": ('let @Nat = string_length(string_lower("abc"));', "reached"),
}

HOLDS = "@Int.0 > 0 && @Int.0 < 9"
GUARDS: dict[str, str] = {
    "if": "if {g} then {{ {e} }} else {{ 1 }}",
    "match": "match {g} {{ true -> {e}, false -> 1 }}",
    "and": "if ({g}) && {{ let @Int = {e}; true }} then {{ 1 }} else {{ 1 }}",
    "or": "if !({g}) || {{ let @Int = {e}; true }} then {{ 1 }} else {{ 1 }}",
    "nested": "if @Bool.0 then {{ if {g} then {{ {e} }} else {{ 1 }} }} "
              "else {{ 1 }}",
    "assert": "assert({g}); {e}",
}

Cell = tuple[str, str, str, str]  # kind, goal, source, guard


def _cells(kind: str) -> list[Cell]:
    return [(kind, goal, source, guard) for goal in KINDS[kind][2]
            for source in SOURCES for guard in GUARDS]


def _program(cells: list[Cell]) -> str:
    lines = []
    for k, (kind, goal, source, guard) in enumerate(cells):
        body = GUARDS[guard].format(g=HOLDS, e=KINDS[kind][2][goal].text)
        lines.append(
            f"public fn f{k}(@Bool -> @Int) requires(true) ensures(true) "
            "effects(pure) { let @Array<Int> = [1, 2, 3, 4, 5, 6, 7, 8]; "
            "let @Nat = 1; "
            f"{SOURCES[source][0]} let @Int = nat_to_int(@Nat.0); {body} }}\n")
    return HELPERS + "".join(lines)


def _expected(kind: str, goal: Goal, shown_by: str) -> bool:
    """The rule's table: whether the goal is refused.

    Many it refuses return on every input: no run reaches them.  The rule is
    that a goal wrong whatever the known calls return is refused there too,
    and so is a built-in's call that is wrong at the values it is given."""
    if shown_by == "reached":
        # The guard holds, so a goal wrong under the guard is wrong.
        return goal.whatever
    if shown_by == "literal":
        # No known call shows the code unreachable: the proof stands, as it
        # does over any plain condition.
        return False
    if kind == "built_in":
        return goal.at_value
    return goal.whatever and goal.at_value


def _status_of(cell: Cell, rows: list[tuple[str, str, str]]) -> str:
    """The status of the cell's own row: of its kind and, where the line
    holds several, the one the goal's text writes."""
    own = [r for r in rows if r[0] == KINDS[cell[0]][0]]
    if cell[0] == "overflow":
        own = [r for r in own if r[2].startswith(LARGEST)]
    if cell[0] == "assert":
        own = [r for r in own if "&&" not in r[2]]
    assert len({r[1] for r in own}) == 1, (cell, rows)
    return own[0][1]


@pytest.mark.parametrize("kind", KINDS)
def test_a_goal_no_run_reaches_is_judged_by_the_rule(kind: str) -> None:
    cells = _cells(kind)
    source = _program(cells)
    verified = pipeline.verify(source)
    module = pipeline.compile(source).result
    first = HELPERS.count("\n") + 1
    rows: dict[int, list[tuple[str, str, str]]] = {}
    for o in verified.envelope()["obligations"]:
        rows.setdefault(o["location"]["line"] - first, []).append(
            (o["kind"], o["status"], o["description"]))
    codes: dict[int, set[str]] = {}
    for d in verified.errors:
        codes.setdefault(d.location.line - first, set()).add(d.error_code)
    broken = []
    for k, cell in enumerate(cells):
        goal, shown_by = KINDS[kind][2][cell[1]], SOURCES[cell[2]][1]
        status = _status_of(cell, rows[k])
        refused = _expected(kind, goal, shown_by)
        if status != ("violated" if refused else "verified"):
            broken.append(f"{cell}: {status}, and refused is {refused}")
        elif (refused != (KINDS[kind][1] in codes.get(k, set()))
              and (kind, cell[3]) != ("assert", "assert")):
            # (That guard is an `assert` itself, refused where it fails.)
            broken.append(f"{cell}: codes {codes.get(k)}")
        stops = pipeline.run(module, f"f{k}", [1]).trap is not None
        if shown_by == "reached" and stops != goal.whatever:
            broken.append(f"{cell}: the generator is wrong of the run")
        if stops and not codes.get(k):
            broken.append(f"{cell}: a run stops, and nothing is refused")
    assert not broken, f"{len(broken)} of {len(cells)}:\n" + "\n".join(broken)


# =====================================================================
# Named programs, run on every pull request
# =====================================================================

NEEDS = ("private fn needs_pos(@Int -> @Int) requires(@Int.0 > 0) "
         "ensures(true) effects(pure) { @Int.0 }\n")
POS = "type Pos = { @Int | @Int.0 > 0 };\n"


def _fn(body: str, param: str = "Unit", ty: str = "Int") -> str:
    return (NEEDS + POS + f"public fn f(@{param} -> @{ty}) requires(true) "
            f"ensures(true) effects(pure) {{ {body} }}\n")


def _errors(source: str) -> list[Any]:
    return list(pipeline.verify(source).errors)


ZERO = 'let @Int = nat_to_int(string_length(string_lower(""))); '
EMPTY = 'let @String = ""; let @Nat = string_length(@String.0); '


@pytest.mark.parametrize("body", [
    # guards_clean
    EMPTY + "if @Nat.0 > 0 then { 100 / @Nat.0 } else { 0 }",
    EMPTY + "if @Nat.0 > 0 then { needs_pos(@Nat.0) } else { 0 }",
    'let @String = "abc"; let @Array<Int> = [1, 2]; '
    "let @Nat = string_length(@String.0); "
    "if @Nat.0 < 2 then { @Array<Int>.0[@Nat.0] } else { 0 }",
    # e526_fix: what E526 says to write
    EMPTY + "if @Nat.0 == 0 then { 0 } else { 100 / @Nat.0 }",
    # dead3
    ZERO + "if @Int.0 > 0 then { let @Pos = @Int.0; @Pos.0 } else { 0 }",
    ZERO + "assert(@Int.0 == 0 || needs_pos(@Int.0) == needs_pos(@Int.0)); 0",
    ZERO + "match @Int.0 { 0 -> 0, _ -> needs_pos(@Int.0 * @Int.0) }",
    ZERO + "if @Int.0 > 0 then { assert(@Int.0 >= 1); @Int.0 } else { 0 }",
    # dead_guards: a branch's own condition asserted in it
    'if string_upper("a") == "B" then { assert(string_upper("a") == "B"); 1 } '
    "else { 0 }",
])
def test_repro_guarded_code_a_known_value_makes_unreachable_verifies(
    body: str,
) -> None:
    source = _fn(body)
    proved = pipeline.verify(source)
    assert not proved.errors
    assert {o.status for o in proved.obligations} == {"verified"}
    assert pipeline.run(source, "f", []).value == 0


@pytest.mark.parametrize("call", [
    'needs_pos(nat_to_int(string_length(string_lower(""))))',
    '100 / nat_to_int(string_length(string_lower("")))',
    '{ assert(string_upper("c") == "D"); 1 }',
    '{ let @Pos = nat_to_int(string_length(string_lower(""))); @Pos.0 }',
    'let @Array<Int> = [1, 2]; @Array<Int>.0[string_length(string_lower("abc"))]',
])
def test_repro_a_goal_wrong_only_at_a_known_value_is_proved_unreached(
    call: str,
) -> None:
    """Right for some value the call could have, so the branch excuses it.
    The same goal is refused where it is reached."""
    dead = _fn(f'if string_upper("a") == "B" then {{ {call} }} else {{ 0 }}')
    live = _fn(f'if string_upper("a") == "A" then {{ {call} }} else {{ 0 }}')
    assert not _errors(dead)
    assert pipeline.run(dead, "f", []).value == 0
    assert len(_errors(live)) == 1
    assert pipeline.run(live, "f", []).trap is not None


@pytest.mark.parametrize(("body", "code"), [
    ("needs_pos(@Int.0 + 1)", "E501"),  # param_dead
    ("assert(@Int.0 > 0); 1", "E507"),
    ("100 / (@Int.0 - @Int.0)", "E526"),
    ("let @Pos = @Int.0; @Pos.0", "E505"),
])
def test_repro_a_goal_wrong_whatever_the_call_returns_is_refused(
    body: str, code: str,
) -> None:
    """The branch's other condition alone makes each wrong, so a known value
    that shows the branch is not entered does not excuse it."""
    source = _fn('if string_length(string_lower("abc")) > 5 && @Int.0 < 0 '
                 f"then {{ {body} }} else {{ 0 }}", "Int")
    assert [e.error_code for e in _errors(source)] == [code]


def test_repro_the_rows_after_an_assert_that_fails() -> None:
    """The first `assert` stops every run, and is refused.  The second is
    right for some value of its call, and no run reaches it."""
    source = _fn('assert(string_upper("a") == "B"); '
                 'assert(string_upper("c") == "D"); 1')
    assert [o.status for o in pipeline.verify(source).obligations
            if o.kind == "assert"] == ["violated", "verified"]
    assert 'string_upper("a")' in str(pipeline.run(source, "f", []).trap)


@pytest.mark.parametrize("before", [
    'let @Nat = string_length(@String.0); assume(@Nat.0 > 5);',
    'assume(string_length(string_lower(@String.0)) > 5);',
    # Beside a branch that is entered and an `assert` that passes.
    'let @Nat = string_length(@String.0); assert(@Nat.0 > 2); '
    'assume(@Nat.0 > 5 && @Nat.0 < 9);',
])
def test_repro_code_after_a_false_assumption_is_not_said_never_to_run(
    before: str,
) -> None:
    """The run reaches the call and stops there, so the text neither says
    that the code never runs nor offers to delete it."""
    source = _fn(f'let @String = "abc"; {before} '
                 "string_char_code(@String.0, 4)")
    (error,) = [e for e in _errors(source) if e.error_code == "E501"]
    assert "No input makes this call right.\n" in error.description
    assert "never runs" not in error.description + error.fix
    trap = str(pipeline.run(source, "f", []).trap)
    assert "string_char_code" in trap, trap


def test_repro_a_dead_branch_after_an_assume_is_still_said_never_to_run() -> None:
    """The `assume` takes no part: the branch alone contradicts a value."""
    source = _fn('let @String = "abc"; assume(@Int.0 > 5); '
                 "if string_length(@String.0) > 5 then "
                 "{ string_char_code(@String.0, 4) } else { 0 }", "Int")
    (error,) = _errors(source)
    assert "It stands in code that never runs." in error.description
    assert "which never runs" in error.fix


def test_repro_the_texts_of_a_call_no_input_makes_right() -> None:
    """In code no run reaches, and after an `assume` that is false."""
    call = "string_char_code(@String.0, 4)"
    dead = _fn(f'let @String = "abc"; if string_length(@String.0) > 5 then '
               f"{{ {call} }} else {{ 0 }}")
    assumed = _fn('let @String = "abc"; assume(string_length(@String.0) > 5); '
                  + call)
    said = [(e.description.split("\n")[0], e.fix)
            for source in (dead, assumed) for e in _errors(source)]
    violates = ("Call to 'string_char_code' in function 'f' violates the "
                "callee's precondition. No input makes this call right.")
    assert said == [
        (violates + " It stands in code that never runs.",
         "Delete the branch that holds this call, which never runs, or "
         "correct the call so that the precondition holds."),
        (violates,
         "Correct the call so that the precondition holds, and check each "
         "`assume` before it: what is assumed contradicts a value the "
         "program computes."),
    ]


def test_repro_a_built_in_call_keeps_the_stricter_rule() -> None:
    """The guard is there, and the call is refused all the same, since it is
    wrong at the values it is given."""
    source = _fn(EMPTY + "if @Nat.0 > 0 then "
                 "{ string_char_code(@String.0, 0) } else { 0 }")
    (error,) = _errors(source)
    assert error.error_code == "E501"
    assert ("No input makes this call right. It stands in code that never "
            "runs.\n") in error.description
    assert pipeline.run(source, "f", []).value == 0
