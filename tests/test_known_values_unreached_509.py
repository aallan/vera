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
  code is reached, or what shows that it is not: a known call, a premise
  that reads one (a callee's `ensures`, a refined result, a field, a
  narrowing, an `assert`, a `requires`), a literal, or a type alone, whatever a known call
  beside it returns.

What each cell is, the generator knows as it writes it.  :func:`_expected`
is the rule's table over those facts, and nothing asks the verifier, or an
earlier one, what to expect.  A run is the second oracle: a cell that is
reached stops exactly where the table refuses it, and nothing a run breaks
is proved.

Two more properties are held apart.  :data:`SAID` holds what a diagnostic
says of the code to a run that marks whether it gets there.  And the verdict
asked with the values withheld is the verdict where no built-in's call has a
value (:func:`test_a_withheld_value_is_no_value`), so a value adds one fact
to a query and nothing else.
"""

from __future__ import annotations

import sys
from collections.abc import Iterator
from contextlib import contextmanager
from typing import Any, NamedTuple

import pytest
import z3

from tests import pipeline
from vera.smt import SmtContext, SmtResult

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/evaluate.py"])

HELPERS = '''\
type Pos = { @Int | @Int.0 > 0 };
private fn needs_pos(@Int -> @Int) requires(@Int.0 > 0) ensures(true) effects(pure) { @Int.0 }
private fn take(@Nat -> @Int) requires(true) ensures(true) effects(pure) { nat_to_int(@Nat.0) }
type Zero = { @Nat | @Nat.0 == string_length(string_lower("")) };
private data Box { Box(Zero) }
private fn width(@Unit -> @Nat) requires(true) ensures(@Nat.result == string_length(string_lower(""))) effects(pure) { 0 }
private fn is_none(@Nat -> @Bool) requires(true) ensures(@Bool.result == (@Nat.0 == string_length(string_lower("")))) effects(pure) { @Nat.0 == 0 }
private fn zero(@Unit -> @Zero) requires(true) ensures(true) effects(pure) { 0 }
private fn box(@Unit -> @Box) requires(true) ensures(true) effects(pure) { Box(0) }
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

HOLDS = "@Int.0 > 0 && @Int.0 < 9"


class Source(NamedTuple):
    """The `let` of the value the guard reads; what shows that the guard
    fails (*shown_by*); the function's `requires`, over its `@Nat`
    parameter; the guard; and what a run passes for that parameter."""

    let: str
    shown_by: str
    requires: str = "true"
    holds: str = HOLDS
    given: int = 0


#: `@Nat.1` in a `let` is the function's parameter: `@Nat.0` is 1 there.
SOURCES: dict[str, Source] = {
    "text_let": Source(
        'let @String = ""; let @Nat = string_length(@String.0);', "known"),
    "one_call": Source('let @Nat = string_length(string_lower(""));', "known"),
    "call_of_call": Source(
        'let @Nat = string_length(string_concat(string_lower(""), ""));',
        "known"),
    "ensures": Source("let @Nat = width(());", "premise"),
    "bool_ensures": Source(
        "let @Nat = @Nat.1; assert(is_none(@Nat.0));", "premise",
        "is_none(@Nat.0)"),
    "refined_return": Source("let @Nat = zero(());", "premise"),
    "field": Source(
        "let @Nat = match box(()) { Box(@Zero) -> @Zero.0 };", "premise"),
    "narrowed": Source(
        "let @Zero = @Nat.1; let @Nat = @Zero.0;", "premise"),
    "assert": Source(
        'let @Nat = @Nat.1; assert(@Nat.0 == string_length(string_lower("")));',
        "premise", '@Nat.0 == string_length(string_lower(""))'),
    "requires": Source("let @Nat = @Nat.1;", "premise",
                       '@Nat.0 == string_length(string_lower(""))'),
    "literal": Source("let @Nat = 0;", "literal"),
    "type": Source('let @Nat = string_length(string_lower(""));', "type",
                   holds="@Nat.0 < 0"),
    "type_over": Source(
        "let @Nat = @Nat.1;", "type",
        '@Nat.0 > string_length(string_lower("abc"))', "@Int.0 <= 0", 4),
    "reached": Source(
        'let @Nat = string_length(string_lower("abc"));', "reached"),
}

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
        at = SOURCES[source]
        body = GUARDS[guard].format(g=at.holds, e=KINDS[kind][2][goal].text)
        lines.append(
            f"public fn f{k}(@Bool, @Nat -> @Int) requires({at.requires}) "
            "ensures(true) effects(pure) { "
            "let @Array<Int> = [1, 2, 3, 4, 5, 6, 7, 8]; let @Nat = 1; "
            f"{at.let} let @Int = nat_to_int(@Nat.0); {body} }}\n")
    return HELPERS + "".join(lines)


def _expected(kind: str, goal: Goal, source: str, guard: str) -> bool:
    """The rule's table: whether the goal is refused.

    Many it refuses return on every input: no run reaches them.  The rule is
    that a goal wrong whatever the known calls return is refused there too,
    and so, wherever it is written, is a built-in's call that no value of
    its arguments makes right."""
    shown_by = SOURCES[source].shown_by
    if shown_by == "reached":
        # The guard holds, so a goal wrong under the guard is wrong.
        return goal.whatever
    if kind == "built_in" and shown_by != "premise":
        if source == "type_over":  # its argument is a parameter
            return goal.whatever and goal.at_value
        if goal.at_value:  # the call's arguments are known
            return True
    if shown_by == "known" and guard == "assert":
        # The guard is a check that fails and no branch, so a run may be
        # there, and the goal has the answer it has with no known value.
        return goal.whatever
    if shown_by == "known":
        return goal.whatever and goal.at_value
    # A premise gives the value, and no goal reads one: it is wrong wherever
    # the guard holds, or it is not.  A literal or a type shows the code
    # unreachable with no known value, and the proof stands as it does over
    # any plain condition.
    return shown_by == "premise" and goal.whatever


def _status_of(cell: Cell, rows: list[tuple[str, str, str]]) -> str:
    """The status of the cell's own row: of its kind and, where the line
    holds several, the one the goal's text writes."""
    own = [r for r in rows if r[0] == KINDS[cell[0]][0]]
    if cell[0] == "overflow":
        own = [r for r in own if r[2].startswith(LARGEST)]
    if cell[0] in ("assert", "narrow"):  # the source may hold one too
        own = [r for r in own if r[2] in KINDS[cell[0]][2][cell[1]].text]
    assert len({r[1] for r in own}) == 1, (cell, rows)
    return own[0][1]


#: The budget of a test that verifies one program of every cell of a kind.
#: One such verification took 77 s on a Windows runner and over 120 s, the
#: default budget of a stage call, on a slower one, which ended the worker.
WHOLE_KIND_BUDGET_S = 600


@pytest.mark.budget(WHOLE_KIND_BUDGET_S)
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
        goal, at = KINDS[kind][2][cell[1]], SOURCES[cell[2]]
        status = _status_of(cell, rows[k])
        refused = _expected(kind, goal, cell[2], cell[3])
        if status != ("violated" if refused else "verified"):
            broken.append(f"{cell}: {status}, and refused is {refused}")
        elif (refused != (KINDS[kind][1] in codes.get(k, set()))
              and (kind, cell[3]) != ("assert", "assert")):
            # (That guard is an `assert` itself, refused where it fails.)
            broken.append(f"{cell}: codes {codes.get(k)}")
        stops = pipeline.run(module, f"f{k}", [1, at.given]).trap is not None
        if at.shown_by == "reached" and stops != goal.whatever:
            broken.append(f"{cell}: the generator is wrong of the run")
        if stops and not codes.get(k):
            broken.append(f"{cell}: a run stops, and nothing is refused")
    assert not broken, f"{len(broken)} of {len(cells)}:\n" + "\n".join(broken)


# =====================================================================
# A value withheld is no value
# =====================================================================

#: Shapes where a premise reaches a known value through a narrowing whose
#: predicate only an `assume` supports, and a term the checker's types do
#: not reach.
BIG = '''\
type Big = { @Nat | @Nat.0 > 5 };
private data Wrap<T> { Wrap(T) }
private forall<T> fn unwrap(@Wrap<T> -> @T) requires(true) ensures(true) effects(pure) { match @Wrap<T>.0 { Wrap(@T) -> @T.0 } }
private fn wrapped(@Wrap<Nat> -> @Wrap<Big>) requires(true) ensures(true) effects(pure) { assume(match @Wrap<Nat>.0 { Wrap(@Nat) -> @Nat.0 > 5 }); @Wrap<Nat>.0 }
'''
FOUR = 'string_length(string_lower("abcd"))'
ASSUMED = "assume(@Nat.0 > 5); "
IN_ARRAY = "let @Array<Nat> = [@Nat.0]; let @Array<Big> = @Array<Nat>.0; "
IN_WRAP = "let @Wrap<Nat> = Wrap(@Nat.0); let @Wrap<Big> = @Wrap<Nat>.0; "

#: Each by the text before the goal and after it.  A run gets to the goal in
#: every one: no run checks an `assume`.
THROUGH_AN_ASSUME: dict[str, tuple[str, str]] = {
    "direct": (ASSUMED, ""),
    "implied": ("assume(@Nat.0 > 2 ==> @Nat.0 > 5); ", ""),
    "by_a_let": ("let @Bool = @Nat.0 > 5; assume(@Bool.0); ", ""),
    "false": ("assume(false); ", ""),
    "in_array": (ASSUMED + IN_ARRAY, ""),
    "unwrapped": (ASSUMED + IN_WRAP + "let @Big = unwrap(@Wrap<Big>.0); ", ""),
    # The branch denies the narrowed value's type at a known value alone.
    "callee_known": ("match wrapped(Wrap(@Nat.0)) { Wrap(@Big) -> "
                     f"if @Big.0 < {FOUR} then {{ ", " } else { 0 } }"),
    "unwrap_known": (ASSUMED + IN_WRAP + "let @Big = unwrap(@Wrap<Big>.0); "
                     f"if @Big.0 < {FOUR} then {{ ", " } else { 0 }"),
    "element": (ASSUMED + IN_ARRAY + "if @Array<Big>.0[0] == 3 then { ",
                " } else { 0 }"),
    "element_let": (ASSUMED + IN_ARRAY + "let @Big = @Array<Big>.0[0]; "
                    "if @Big.0 < 5 then { ", " } else { 0 }"),
    "callee": ("match wrapped(Wrap(@Nat.0)) { Wrap(@Big) -> "
               "if @Big.0 < 5 then { ", " } else { 0 } }"),
    "unwrap": (ASSUMED + IN_WRAP + "let @Big = unwrap(@Wrap<Big>.0); "
               "if @Big.0 < 5 then { ", " } else { 0 }"),
    "field": (ASSUMED + IN_WRAP + "match @Wrap<Big>.0 { Wrap(@Big) -> "
              "if @Big.0 < 5 then { ", " } else { 0 } }"),
    "field_wide": (ASSUMED + IN_WRAP + "match @Wrap<Big>.0 { Wrap(@Nat) -> "
                   "if @Nat.0 < 5 then { ", " } else { 0 } }"),
}

#: Those whose premises contradict each other with no known value: an
#: `assume` is false, or a branch denies what one gave.  An `assume` is taken
#: on trust (W003), so what it proves stays proved.
WITH_NO_VALUE = ("false", "element", "element_let", "callee", "unwrap",
                 "field", "field_wide", "literal")

#: And the code no run gets to.
NEVER_RUN: dict[str, tuple[str, str]] = {
    "branch": ("if @Nat.0 > 5 then { ", " } else { 0 }"),
    "after_an_assume": ("assume(@Nat.0 > 2); if @Nat.0 > 5 then { ",
                        " } else { 0 }"),
    "arm": ("match @Nat.0 > 5 { true -> ", ", false -> 0 }"),
    "literal": ("if 1 > 2 then { ", " } else { 0 }"),
    "nested": ("if @Nat.0 > 2 then { if @Nat.0 > 5 then { ",
               " } else { 0 } } else { 0 }"),
}

#: Goals wrong whatever anything is, by code.  `@Nat.0` is a known call.
WRONG: dict[str, str] = {
    "built_in": "string_char_code(@String.0, 4)",
    "user_call": "needs_pos(0 - 1)",
    "narrow": "{ let @Pos = 0 - 1; 1 }",
}


def _through(shape: tuple[str, str], goal: str) -> str:
    return (HELPERS + BIG + "public fn f(@Unit -> @Int) requires(true) "
            'ensures(true) effects(pure) { let @String = "abc"; let @Nat = '
            f'string_length(string_lower("abc")); {goal.join(shape)} }}\n')


@contextmanager
def _asked(*, value: bool) -> Iterator[None]:
    """Verify by the question asked with the known values withheld alone,
    each call having its value (*value*) or none having one.  A call on known
    arguments is tied to no other call with its value or without (#2137), and
    every other call is tied as ever, so the two sides differ in the values
    and in nothing else."""
    known_call = SmtContext._known_call
    #: The values no query of the side without them is told, which say that a
    #: call on a known call is one too.
    unsaid: dict[int, dict[str, Any]] = {}

    def without(self: SmtContext, *args: Any) -> Any:
        kept = {name: getattr(self, name)
                for name in ("_known_values", "_known_only")}
        for name, held in unsaid.setdefault(
                id(self), {"_known_values": {}, "_known_only": set()}).items():
            setattr(self, name, held)
        try:
            term = known_call(self, *args)
            # A term the value alone gives is none without it.
            return (None if term is None or term.get_id() in self._known_only
                    else term)
        finally:
            for name, held in kept.items():
                setattr(self, name, held)

    reset = SmtContext.reset

    def forgets(self: SmtContext) -> None:
        unsaid.pop(id(self), None)
        reset(self)

    def withheld(self: SmtContext, goal: Any, assumptions: Any, *,
                 in_range: bool, builtin_call: bool) -> SmtResult:
        with self._values_withheld():
            return self._withheld_verdict(
                goal, assumptions, in_range=in_range)

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(SmtContext, "_known_verdict", withheld)
        patch.setattr(SmtContext, "known_facts", lambda self, terms: [])
        if not value:
            patch.setattr(SmtContext, "_known_call", without)
            patch.setattr(SmtContext, "reset", forgets)
        yield


def _differs(source: str) -> list[str]:
    """Each row the values change where none is stated."""
    rows = []
    for value in (True, False):
        with _asked(value=value):
            rows.append([
                (o["location"]["line"], o["kind"], o["description"],
                 o["status"], o.get("error_code"))
                for o in pipeline.verify(source).envelope()["obligations"]])
    withheld, none = rows
    assert len(withheld) == len(none)
    return [f"{a} -> {b}" for a, b in zip(none, withheld, strict=True)
            if a != b]


@pytest.mark.budget(WHOLE_KIND_BUDGET_S)
@pytest.mark.parametrize("kind", KINDS)
def test_a_withheld_value_is_no_value(kind: str) -> None:
    assert not _differs(_program(_cells(kind)))


@pytest.mark.parametrize("shape", [*THROUGH_AN_ASSUME, *NEVER_RUN])
def test_repro_a_withheld_value_is_no_value_through_an_assume(
    shape: str,
) -> None:
    """With no value, the call's precondition in some of these has no term
    for the text's length, and is checked when it runs (Tier 3)."""
    around = (THROUGH_AN_ASSUME | NEVER_RUN)[shape]
    for goal in WRONG.values():
        assert not _differs(_through(around, goal))


# =====================================================================
# What a diagnostic says of the code, held to a run
# =====================================================================

NEVER_RUNS = "It stands in code that never runs."


@pytest.mark.parametrize("goal", WRONG)
@pytest.mark.parametrize("shape", [*THROUGH_AN_ASSUME, *NEVER_RUN])
def test_repro_the_text_says_the_code_never_runs_where_it_does_not(
    shape: str, goal: str,
) -> None:
    """The oracle is a run with `assert(false)` where the goal stands.
    Where the premises contradict each other with no known value, the proof
    of any goal but a built-in's call stands, and there is no text."""
    around = (THROUGH_AN_ASSUME | NEVER_RUN)[shape]
    source = _through(around, WRONG[goal])
    marked = pipeline.run(
        _through(around, "{ assert(false); 1 }"), "f", []).trap
    gets_there = marked is not None
    assert gets_there == (shape in THROUGH_AN_ASSUME), marked
    code = {"built_in": "E501", "user_call": "E501", "narrow": "E505"}[goal]
    errors = [e for e in pipeline.verify(source).errors
              if e.error_code == code]
    if shape in WITH_NO_VALUE and goal != "built_in":
        assert not errors
        return
    (error,) = errors
    assert (NEVER_RUNS in error.description) == (not gets_there)
    assert ("never runs" in error.fix) == (not gets_there)
    assert (pipeline.run(source, "f", []).trap is not None) == gets_there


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
    # Right at the known value alone.
    "let @Array<Int> = [1, 2]; " + ZERO
    + "if @Int.0 > 0 then { @Array<Int>.0[0 - @Int.0] } else { 0 }",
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
    """The first `assert` stops every run, and is refused.  The second has
    the answer it has with no known value: what shows that no run reaches it
    is a check, and no branch entered."""
    source = _fn('assert(string_upper("a") == "B"); '
                 'assert(string_upper("c") == "D"); 1')
    assert [o.status for o in pipeline.verify(source).obligations
            if o.kind == "assert"] == ["violated", "tier3"]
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
         "`assume` before it: one may contradict a value the program "
         "computes."),
    ]


#: A literal its type's predicate is false of, by the type's base.  The
#: predicate over `@Byte` is decided on the literal, and the others are asked
#: of the solver.
LITERALS = {
    "Byte": ("@Byte.0 < 10", "200"),
    "Int": ("@Int.0 > 0", "0 - 3"),
    "Nat": ("@Nat.0 > 5", "3"),
    "Bool": ("@Bool.0", "false"),
    "String": ('string_contains(@String.0, "a")', '"b"'),
    "Float64": ("@Float64.0 > 1.0", "0.5"),
}


@pytest.mark.parametrize("base", LITERALS)
def test_repro_a_literal_in_dead_code_is_said_to_be_there(base: str) -> None:
    """The text that names the literal said nothing of the code."""
    predicate, value = LITERALS[base]
    narrow = f"{{ let @Bad = {value}; 1 }}"
    source = f"type Bad = {{ @{base} | {predicate} }};\n" + _fn(
        'if string_upper("a") == "B" then ' + narrow + " else { 0 }")
    (error,) = _errors(source)
    assert error.error_code == "E505"
    assert "No input makes this value right. " + NEVER_RUNS in (
        error.description)
    assert error.fix == (
        "Delete the branch that holds this value, which never runs, or "
        "correct the value so that the predicate holds.")


def test_repro_a_decided_literal_s_text_follows_what_reaches_it() -> None:
    small = "type Small = { @Byte | @Byte.0 < 10 };\n"
    decided = "the value is 200."
    (live,) = _errors(small + _fn("let @Small = 200; 1"))
    assert live.description.endswith(decided)
    assert live.fix.startswith("Narrow a value the predicate admits")
    (assumed,) = _errors(small + _fn(
        'let @String = string_upper("a"); assume(@String.0 == "B"); '
        "let @Small = 200; 1"))
    assert assumed.description.endswith(
        decided + " No input makes this value right.")
    assert "check each `assume` before it" in assumed.fix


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


@pytest.mark.parametrize("call", [
    'string_char_code("abc", 4)',
    'let @Nat = 4; string_char_code("abc", @Nat.0)',
    'string_char_code(string_lower("ABC"), string_length("abcd"))',
])
@pytest.mark.parametrize("dead", [
    "1 > 2", "false", "@Int.0 > 5 && @Int.0 < 3",
    'string_length(string_lower("abc")) > 5',
])
def test_repro_a_wrong_built_in_call_is_refused_however_its_code_is_dead(
    dead: str, call: str,
) -> None:
    """The call alone decides, and no premise is read for it.  A user
    function's call in the same code keeps the proof its condition gives."""
    source = _fn(f"if {dead} then {{ {call} }} else {{ 0 }}", "Int")
    (error,) = _errors(source)
    assert error.error_code == "E501"
    assert "No input makes this call right. " + NEVER_RUNS in error.description
    assert pipeline.run(source, "f", [4]).value == 0
    assert not _errors(_fn(f"if {dead} then {{ needs_pos(string_length("
                           'string_lower(""))) } else { 0 }', "Int"))


def test_repro_a_built_in_call_a_parameter_breaks_is_judged_by_its_code() -> None:
    """No value of its parameter makes it right, so neither a known value nor
    a literal that shows the code never to run excuses it."""
    call = "{ string_char_code(\"abcd\", @Nat.0 + @Nat.1 + 1) }"
    prelude = 'let @Nat = string_length(string_lower("abc")); '
    for dead in ("@Nat.0 > 5", "1 > 2"):
        (error,) = _errors(_fn(
            f"{prelude}if {dead} then {call} else {{ 0 }}", "Nat"))
        assert error.error_code == "E501"
        assert NEVER_RUNS in error.description


def _calls(source: str) -> list[str]:
    return [o.status for o in pipeline.verify(source).obligations
            if o.kind == "call_pre"]


TYPES = """\
type Past = { @Nat | @Nat.0 > 5 };
type Make = fn(Nat -> Past) effects(pure);
type Known = { @Nat | @Nat.0 > string_length(string_lower("abc")) };
type Digits = { @Nat | @Nat.0 > string_length(nat_to_string(@Nat.0)) + 3 };
private fn some(@Nat -> @Nat) requires(true) ensures(true) effects(pure) { 6 }
"""


@pytest.mark.parametrize(("param", "call"), [
    ("Nat", 'string_char_code("abc", @Nat.0 + 3)'),
    ("Nat", 'string_char_code("abc", 0 - @Nat.0 - 1)'),
    ("Nat", 'string_char_code("", @Nat.0)'),
    ("Int", 'string_char_code("", @Int.0)'),
    ("Int", 'string_char_code("abc", (if @Int.0 > 0 then { 3 } else { 4 }))'),
    ("Bool", 'let @Nat = if @Bool.0 then { 4 } else { 5 }; '
             'string_char_code("abc", @Nat.0)'),
    ("Array<Int>", 'string_char_code("abc", array_length(@Array<Int>.0) + 3)'),
    # What the type states of a call with no term, of a user function's
    # result, and of a parameter.
    ("Nat", 'string_char_code("abc", string_length(nat_to_string(@Nat.0)) + 3)'),
    ("Nat", 'let @Nat = some(@Nat.0); string_char_code("abc", @Nat.0 + 3)'),
    ("Past", 'string_char_code("abcd", @Past.0)'),
    ("Known", 'string_char_code("abcd", @Known.0)'),
    ("Digits", 'string_char_code("abcd", @Digits.0)'),
])
@pytest.mark.parametrize("dead", ["1 > 2", "3 > 5 && 1 > 0"])
def test_repro_a_call_no_value_of_a_parameter_makes_right_is_refused(
    dead: str, param: str, call: str,
) -> None:
    source = TYPES + _fn(f"if {dead} then {{ {call} }} else {{ 0 }}", param)
    (error,) = _errors(source)
    assert error.error_code == "E501"
    assert "No input makes this call right. " + NEVER_RUNS in error.description


@pytest.mark.parametrize(("requires", "call"), [
    ("true", 'string_char_code("abcd", @Nat.0)'),
    ("true", 'if @Nat.0 > 5 then { string_char_code("abcd", @Nat.0) } else { 0 }'),
    ("@Nat.0 > 5", 'string_char_code("abcd", @Nat.0)'),
    ("true", 'assume(@Nat.0 > 5); string_char_code("abcd", @Nat.0)'),
    ("true", 'let @Nat = past(@Nat.0); string_char_code("abcd", @Nat.0)'),
    # A refined return type is a contract as well.
    ("true", 'let @Past = refined(@Nat.0); string_char_code("abcd", @Past.0)'),
    ("true", "let @Make = fn(@Nat -> @Past) effects(pure) { 6 }; "
             'string_char_code("abcd", apply_fn(@Make.0, 1))'),
    # Nothing is read of the type of what a pattern binds.
    ("true", 'match parse_nat("7") { Ok(@Nat) -> string_char_code("abc", '
             "@Nat.0 + 3), Err(@String) -> 0 }"),
])
def test_repro_no_premise_makes_a_call_one_no_value_makes_right(
    requires: str, call: str,
) -> None:
    """Some value meets each, so the literal that shows the code never to
    run proves it."""
    source = TYPES + (
        "private fn refined(@Nat -> @Past) requires(true) ensures(true) "
        "effects(pure) { 6 }\n"
        "private fn past(@Nat -> @Nat) requires(true) "
        "ensures(@Nat.result > 5) effects(pure) { 6 }\n"
        f"public fn f(@Nat -> @Int) requires({requires}) ensures(true) "
        f"effects(pure) {{ if 1 > 2 then {{ {call} }} else {{ 0 }} }}\n")
    assert _calls(source) == ["verified"]


def _asker(solver: z3.Solver) -> str:
    """The name of the function that put the question a stub of
    `z3.Solver.check` was called with: the nearest caller that is not a
    method of *solver*, which may ask one question in several checks."""
    frame = sys._getframe(2)
    while frame.f_locals.get("self") is solver:
        assert frame.f_back is not None
        frame = frame.f_back
    return frame.f_code.co_name


def test_repro_whether_a_value_meets_a_precondition_is_asked_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Not of one that is plainly true, and once of one written twice.  A
    question with no answer refuses nothing."""
    check = z3.Solver.check
    asked = []

    def counted(self: Any, *extra: Any) -> Any:
        if _asker(self) == "_no_value_meets":
            asked.append(extra)
            return z3.unknown
        return check(self, *extra)

    monkeypatch.setattr(z3.Solver, "check", counted)
    call = 'string_char_code("abc", @Nat.0 + 3)'
    source = _fn(f"if 1 > 2 then {{ {call} + {call} }} else {{ "
                 'string_char_code("abc", 2) }', "Nat")
    assert _calls(source) == ["verified"] * 3
    assert len(asked) == 1


def test_repro_what_a_type_states_is_one_function_s() -> None:
    """A context used again holds neither the facts of the last function nor
    an answer that rests on them.  A fact over every element is not read."""
    import z3

    smt = SmtContext()
    size, index = z3.Ints("size index")
    smt.note_type_facts(size, [size > 5])
    assert smt._no_value_meets(size < 4)
    smt.reset()
    assert not smt._no_value_meets(size < 4)
    smt.note_type_facts(size, [z3.ForAll([index], size > index)])
    assert not smt._no_value_meets(size < 3)


@pytest.mark.parametrize("assume", ["assume", "assume_everywhere"])
def test_repro_a_type_fact_is_recorded_where_it_is_assumed(
    assume: str,
) -> None:
    """One statement asserts the fact and records it.  A fact that is not
    said to be a type's is asserted alone."""
    import z3

    smt = SmtContext()
    size, other = z3.Ints("size other")
    getattr(smt, assume)(size > 5, of_type=size)
    getattr(smt, assume)(other > 5)
    assert smt._no_value_meets(size < 4)
    assert not smt._no_value_meets(other < 4)
    assert smt.check_valid(size > 4, []).status == "verified"
    assert smt.check_valid(other > 4, []).status == "verified"


@pytest.mark.parametrize("body", [
    "match @Int.0 { 3 -> { assume(@Nat.0 != 3); GOAL }, _ -> 5 }",
    "if @Int.0 > 2 then { assume(@Nat.0 > 5); GOAL } else { 0 }",
])
def test_repro_an_assume_a_known_value_contradicts_proves_no_goal(
    body: str,
) -> None:
    """The run gets there, and stops at the `assert`.  The answer is the one
    there is with no known value."""
    goal = 'assert(string_length(string_repeat("a", 4 + @Int.0)) > 900); 4'
    source = _fn('let @Nat = string_length(string_lower("abc")); '
                 + body.replace("GOAL", goal), "Int")
    result = pipeline.verify(source)
    assert [(o.status, o.error_code) for o in result.obligations
            if o.kind == "assert"] == [("tier3", "E535")]
    assert "Assertion" in str(pipeline.run(source, "f", [3]).trap)


def test_repro_a_call_its_own_guard_makes_right_is_proved(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Without the values, and so whatever they are.  The call is right for
    the length its guard names, and wrong for every input at the known one,
    3: no value of the parameter in the guard's range meets it there.
    Whether the premises hold together with the values is not asked."""
    check = z3.Solver.check
    askers = []

    def noted(self: Any, *extra: Any) -> Any:
        askers.append(_asker(self))
        return check(self, *extra)

    monkeypatch.setattr(z3.Solver, "check", noted)
    source = _fn(
        'let @Int = nat_to_int(string_length(string_lower("abc"))); '
        "if @Int.0 > 5 && @Int.0 < 9 && @Int.1 < 1 && @Int.1 > 0 - 2 then "
        '{ string_char_code("abcdefghij", @Int.0 - 4 + @Int.1) } '
        "else { 0 }", "Int")
    assert _calls(source) == ["verified"]
    assert "_attempt_refutation" in askers
    assert "_known_verdict" not in askers


def test_repro_a_call_some_argument_makes_right_keeps_its_dead_branch() -> None:
    """Its parameter could be 1, and the known value shows that no run gets
    there."""
    source = _fn(
        'let @Int = nat_to_int(string_length(string_lower("abc"))); '
        "if @Int.0 > 5 && @Int.1 < 1 then "
        '{ string_char_code("abcdefghij", @Int.0 - 4 + @Int.1) } '
        "else { 0 }", "Int")
    assert _calls(source) == ["verified"]
    assert pipeline.run(source, "f", [0]).value == 0


def test_repro_a_value_a_narrowing_gives_excuses_no_wrong_goal() -> None:
    """What the type states of a value checked when it is narrowed is held
    apart from the base context, and is read as any premise is."""
    program = ('type Three = { @Nat | @Nat.0 == string_length(string_lower('
               '"abc")) };\n' + NEEDS
               + "public fn f(@Int, @Nat -> @Int) requires(true) ensures(true) "
               "effects(pure) { let @Three = @Nat.0; "
               "if @Three.0 > 5 && @Int.0 < 0 then { BODY } else { 0 } }\n")
    (error,) = _errors(program.replace("BODY", "needs_pos(@Int.0 + 1)"))
    assert error.error_code == "E501"
    assert not _errors(program.replace("BODY", "needs_pos(0 - @Int.0)"))


def test_repro_a_built_in_call_no_question_refutes_is_proved() -> None:
    """Right for some value of the known call it reads, and at its value for
    some input, so nothing says that it is wrong.  With no input that makes
    it right it is refused, though another value of the known call would."""
    program = (
        "public fn f(@Nat, @Nat -> @Int) requires(@Nat.0 == "
        'string_length(string_lower("abc"))) ensures(true) effects(pure) '
        "{ if @Nat.0 > 5 then { string_char_code(\"abcd\", "
        "string_length(string_lower(TEXT)) + @Nat.1) } else { 0 } }\n")
    assert not _errors(program.replace("TEXT", '"ab"'))
    (error,) = _errors(program.replace("TEXT", '"abcd"'))
    assert "No input makes this call right. " + NEVER_RUNS in error.description


def test_repro_a_call_some_input_makes_right_is_not_said_to_have_none() -> None:
    """Refused, since the premises refute it with the length unknown, though
    `f(5, _)` would pass were the branch to run.  The guard is the way out."""
    program = NEEDS + (
        "public fn f(@Int, @Nat -> @Int) requires(@Nat.0 == "
        'string_length(string_lower("abc"))) ensures(true) effects(pure) '
        "{ if @Nat.0 > 5 then { BODY } else { 0 } }\n")
    (error,) = _errors(program.replace("BODY", "needs_pos(@Int.0)"))
    assert error.error_code == "E501"
    assert "may violate" in error.description
    assert "No input" not in error.description
    assert "Counterexample" not in error.description
    assert error.fix.startswith("Guard the call")
    assert not _errors(program.replace(
        "BODY", "if @Int.0 > 0 then { needs_pos(@Int.0) } else { 0 }"))
    (error,) = _errors(program.replace(
        "BODY", "if @Int.0 < 0 then { needs_pos(@Int.0) } else { 0 }"))
    assert "No input makes this call right. " + NEVER_RUNS in error.description


@pytest.mark.parametrize("body", [
    # The type alone shows the branch unreachable, whatever the call returns.
    "if @Int.0 <= 0 then { needs_pos(@Int.0) } else { 1 }",
    # The run gets here, and the premises that prove it hold together.
    "100 / (@Int.0 - 3)",
    "needs_pos(@Int.0 - 3)",
    "if @Int.0 > 5 then { needs_pos(@Int.0 - 3) } else { 1 }",
])
def test_repro_correct_code_a_known_value_bounds_is_proved(body: str) -> None:
    source = NEEDS + (
        "public fn f(@Int -> @Int) requires(@Int.0 > "
        'nat_to_int(string_length(string_lower("abc")))) ensures(true) '
        f"effects(pure) {{ {body} }}\n")
    result = pipeline.verify(source)
    assert not result.errors
    assert {o.status for o in result.obligations
            if o.kind in ("call_pre", "div_zero")} == {"verified"}
    assert all(pipeline.run(source, "f", [n]).trap is None for n in (4, 9))


def test_repro_premises_the_solver_does_not_settle_decide_nothing(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Whether they hold together is one question, and a goal proved with the
    values alone is neither proved nor refused where it has no answer."""
    check = z3.Solver.check
    asked = []

    def unanswered(self: Any, *extra: Any) -> Any:
        if _asker(self) == "_known_verdict":
            asked.append(extra)
            return z3.unknown
        return check(self, *extra)

    monkeypatch.setattr(z3.Solver, "check", unanswered)
    source = ("public fn f(@Int -> @Int) requires(@Int.0 > "
              'nat_to_int(string_length(string_lower("abc")))) ensures(true) '
              "effects(pure) { 100 / (@Int.0 - 3) }\n")
    result = pipeline.verify(source)
    assert asked, "the stub answered nothing"
    assert not result.errors
    assert {o.status for o in result.obligations if o.kind == "div_zero"} == {
        "timeout"}


@pytest.mark.parametrize(("goal", "code"), [
    ("@Array<Int>.0[0 - @Int.0]", "E527"),
    ('string_char_code("abcdefgh", 0 - @Int.0)', "E501"),
])
def test_repro_a_goal_after_an_assert_that_fails_has_its_answer_without_it(
    goal: str, code: str,
) -> None:
    """The `assert` is refused, and no branch says that the goal is not
    reached.  It is right at the known value, so no text says that none
    makes it so."""
    source = _fn("let @Array<Int> = [1, 2]; " + ZERO
                 + "assert(@Int.0 > 0 && @Int.0 < 9); " + goal)
    errors = {e.error_code: e for e in _errors(source)}
    assert set(errors) == {"E507", code}
    assert "No input" not in errors[code].description
    assert "never runs" not in errors[code].description + errors[code].fix


#: A callee that returns only where its argument is above 5, called on 3, and
#: a join that throws where a value known to be 3 is above 2: no run gets
#: past either, and only the known value says so.  Each has its `requires`, its `let`, and itself.
OVER = (
    "private fn over(@Int -> @Int) requires(true) ensures(@Int.0 > 5) "
    "effects(<Exn<Int>>) { if @Int.0 > 5 then { @Int.0 } else { throw(1) } }\n")
KNOWN_3 = 'let @Nat = string_length(string_lower("abc")); '
NO_RUN_PAST = {
    "call": ("true", KNOWN_3, "over(@Nat.0)"),
    "join": ('@Int.0 == nat_to_int(string_length(string_lower("abc")))', "",
             "if @Int.0 > 2 then { throw(1) } else { 5 }"),
}


def _past(requires: str, body: str) -> str:
    return (OVER + f"public fn f(@Int, @Bool -> @Int) requires({requires}) "
            f"ensures(true) effects(<Exn<Int>>) {{ {body} }}\n")


def _codes(source: str) -> set[str]:
    return {d.error_code for d in pipeline.verify(source).diagnostics
            if d.error_code}


@pytest.mark.parametrize("shape", NO_RUN_PAST)
def test_repro_an_exit_only_a_known_value_shuts_contradicts_nothing(
    shape: str,
) -> None:
    """What is learned past the call or the join is false at the known value.
    Stated, it would leave the function no run, and the premise screen would
    report every obligation of it (E539, #2083).  A false goal after it is
    refused, as after a `throw`."""
    requires, let, stops = NO_RUN_PAST[shape]
    source = _past(requires, f"{let}{stops}; assert(1 == 2); 1")
    assert _codes(source) & {"E539", "E507"} == {"E507"}
    assert pipeline.run(source, "f", [3, 1]).trap is not None


@pytest.mark.parametrize("goal, kind", [
    ("assert(1 == 2); 0", "assert"), ("100 / (@Int.0 - @Int.0)", "div_zero"),
])
@pytest.mark.parametrize("shape", NO_RUN_PAST)
def test_repro_no_join_learns_its_arm_was_not_taken_from_a_known_value(
    shape: str, goal: str, kind: str,
) -> None:
    """A later branch under the same condition is reached by no run, and only
    the known value says so: a wrong goal in it is refused (spec §6.4.2).  If
    the enclosing join read its arm as one that never returns, it would learn
    that the condition is false, and the question asked with the values
    withheld would prove every goal there."""
    requires, let, stops = NO_RUN_PAST[shape]
    source = _past(
        requires,
        f"{let}let @Int = if @Bool.0 then {{ {stops} }} else {{ 7 }}; "
        f"if @Bool.0 then {{ {goal} }} else {{ 1 }}")
    assert [o.status for o in pipeline.verify(source).obligations
            if o.kind == kind][-1] == "violated"


def test_repro_nothing_a_withheld_promise_states_is_recorded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The result of a call no run gets past: its refined return and its
    `ensures` are not stated, and none of them is recorded as what its type
    states of it.  What is recorded is the base of its type, once, by
    `note_type_facts`, as of a call that returns."""
    seen: dict[str, set[str]] = {}
    note = SmtContext.note_type_facts

    def spy(self: SmtContext, term: Any, facts: Any) -> None:
        note(self, term, facts)
        seen[str(term)] = {
            str(f) for f in self._facts_of_type[term.get_id()][1].values()}

    monkeypatch.setattr(SmtContext, "note_type_facts", spy)
    results = []
    for argument in ("3", "9"):
        seen.clear()
        pipeline.verify(
            "type Big = { @Nat | @Nat.0 > 7 };\n"
            "private fn big(@Int -> @Big) requires(true) ensures(@Int.0 > 5) "
            "effects(<Exn<Int>>) { if @Int.0 > 5 then { 8 } else { throw(1) } }\n"
            "public fn f(@Unit -> @Nat) requires(true) ensures(true) "
            f"effects(<Exn<Int>>) {{ big({argument}) }}\n")
        results.append([facts for name, facts in seen.items()
                        if name.startswith("_call_big")])
    assert results[0] == results[1]
    assert [len(facts) for facts in results[0]] == [2]
    assert not any("> 7" in f or "> 5" in f for f in results[0][0])


@pytest.mark.parametrize("call, status", [
    ("IO.exit(nat_to_int(@Nat.0) + 252)", "verified"),
    ("IO.exit(nat_to_int(@Nat.0) + 253)", "violated"),
    ("if 1 > 2 then { IO.exit(256) } else { () }", "violated"),
    ("{ let @Int = Random.random_int(nat_to_int(@Nat.0), 3); () }", "verified"),
    ("{ let @Int = Random.random_int(nat_to_int(@Nat.0), 2); () }", "violated"),
    ("if 1 > 2 then { let @Int = Random.random_int(2, 1); () } else { () }",
     "violated"),
])
def test_repro_an_operation_owes_its_clause_at_the_known_values(
    call: str, status: str,
) -> None:
    """An effect operation's precondition is asked as a built-in's is: over
    the known values, and refused wherever no value of its arguments meets
    it.  The record names the operation with its effect (#1502)."""
    result = pipeline.verify(
        "public fn f(@Unit -> @Unit) requires(true) ensures(true) "
        f"effects(<IO, Random>) {{ {KNOWN_3}{call} }}\n")
    rows = [o for o in result.obligations if o.kind == "call_pre"]
    assert [o.status for o in rows] == [status]
    if status == "violated":
        said, = (d.description for d in result.diagnostics
                 if d.error_code == "E501")
        assert ("IO.exit" if "IO.exit" in call else "Random.random_int") in said


# A premise that states a known value: the function's `requires`, what stands
# before the division, and the condition of the branch it is in.
SIZE = 'string_length(string_lower("abc"))'
STATES_THE_VALUE = {
    "condition": ("true", "", f"{SIZE} == 3"),
    "turned_round": ("true", "", f"3 == {SIZE}"),
    "conjunct": ("true", "", f"{SIZE} == 3 && @Int.0 > -5"),
    "bool": ("true", "", 'string_is_digit("5")'),
    "not_bool": ("true", "", '!string_is_digit("a")'),
    "text": ("true", "", 'string_lower("ABC") == "abc"'),
    "text_turned_round": ("true", "", '"abc" == string_lower("ABC")'),
    "assert": ("true", f"assert({SIZE} == 3); ", "@Int.0 > -5"),
    "requires": (f"{SIZE} == 3", "", "@Int.0 > -5"),
    "ensures": ("true", "says(()); ", "@Int.0 > -5"),
}
# One that does not, though it reads the call: the value adds to it.
ADDS_THE_VALUE = {
    "bound": ("true", "", f"{SIZE} > 2"),
    "either": ("true", "", f"{SIZE} == 3 || @Int.0 > 5"),
    "one_of_two": ("true", "",
                   f'{SIZE} == 3 && string_length(string_lower("x")) < 9'),
    "contrary": ("true", "", 'string_is_digit("a")'),
    # Learned after the division, so no premise of it.
    "later": ("true", "let @Int = 100 / @Int.0; says(()); ", "@Int.1 > -5"),
}


def _asked_with_the_values(
    monkeypatch: pytest.MonkeyPatch, requires: str, before: str, inside: str,
) -> tuple[bool, bool]:
    """Whether the division's divisor is asked of the solver with the known
    values withheld, and whether it is with them stated."""
    withheld: list[bool] = []
    attempt = SmtContext._attempt_refutation

    def seen(self: SmtContext, goal: Any, *args: Any, **kw: Any) -> Any:
        if goal.sexpr() == "(distinct 0 @Int.0)":
            withheld.append(self._withholding)
        return attempt(self, goal, *args, **kw)

    monkeypatch.setattr(SmtContext, "_attempt_refutation", seen)
    pipeline.verify(
        f"private fn says(@Unit -> @Unit) requires(true) ensures({SIZE} == 3) "
        "effects(pure) { () }\n"
        f"public fn f(@Int -> @Int) requires({requires}) ensures(true) "
        f"effects(pure) {{ {before}if {inside} then {{ 100 / @Int.0 }} "
        "else { 0 } }\n")
    return True in withheld, False in withheld


@pytest.mark.parametrize("premise", STATES_THE_VALUE)
def test_repro_a_value_its_premises_state_is_no_second_question(
    monkeypatch: pytest.MonkeyPatch, premise: str,
) -> None:
    """A goal is asked without the known values and then with them.  Where
    the premises state each value already, the second question is the first,
    and one that runs its budget out would run it out twice."""
    assert _asked_with_the_values(
        monkeypatch, *STATES_THE_VALUE[premise]) == (True, False)


@pytest.mark.parametrize("premise", ADDS_THE_VALUE)
def test_repro_a_value_its_premises_do_not_state_is_a_second_question(
    monkeypatch: pytest.MonkeyPatch, premise: str,
) -> None:
    assert _asked_with_the_values(
        monkeypatch, *ADDS_THE_VALUE[premise]) == (True, True)


def test_repro_a_term_only_the_value_gives_is_asked_with_it() -> None:
    """With the values withheld, a query that reads a call the checker's
    types do not reach is not asked at all.  Its answer is then no answer to
    the question with them, though a premise states the value."""
    context = SmtContext()
    size = z3.Int("size")
    context._known_values[size.get_id()] = (size, z3.IntVal(3))
    context._known_only.add(size.get_id())
    with context.branch(size == 3):
        assert context.check_valid(size > 2, []).status == "verified"
