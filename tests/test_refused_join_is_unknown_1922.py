"""A refused join is typed `Unknown`, and its refusal stands alone (#1922).

An `if` whose branches have no join (E301), a `match` whose arms have none
(E302) and an array literal whose elements have none (E162) were typed by
their first branch, arm or element, and the expression's consumer judged
that guess: a second error, naming a type the expression does not have,
present or absent by the order of the arms.  A refused join is now typed
`Unknown`, as a refused expression is elsewhere, so no consumer judges it.

The matrix crosses the form (`if`, `match`, array literal), the order (the
first arm fits the consumer, the second fits, neither fits) and the
consumer.  Every cell holds one rule: the program is refused, and its
diagnostics are exactly the refusal, at the code, line and column the
refusal has always had.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import NamedTuple

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=[
    "vera/checker/calls.py",
    "vera/checker/control.py",
    "vera/checker/expressions.py",
    "vera/checker/resolution.py",
])

_CONTRACT = "  requires(true) ensures(true) effects(pure)\n"

# The values the arms are built from, by type.
_VALUE = {
    "String": '"s"',
    "Int": "1",
    "Bool": "true",
    "Option<Int>": "Some(1)",
    "Array<Int>": "[1]",
}

# The refusal each form reports.
_CODE = {"if": "E301", "match": "E302", "array": "E162"}


class Consumer(NamedTuple):
    """Where a join's value goes: the scalar type it fits (the element
    type, for an array literal), a type that fits it not and a third that
    fits neither, and how a program is built around the value."""

    fits: str
    other: str
    third: str


# The interpolation consumer takes no string literal inside `\(..)`, so
# its arms are an `Int` (which interpolates), an `Option<Int>` and an
# array (which do not); the operator's operand is an `Int`.
_CONSUMERS = {
    "body": Consumer("String", "Int", "Bool"),
    "let": Consumer("String", "Int", "Bool"),
    "argument": Consumer("String", "Int", "Bool"),
    "operator": Consumer("Int", "String", "Bool"),
    "constructor_field": Consumer("String", "Int", "Bool"),
    "enclosing_match_arm": Consumer("String", "Int", "Bool"),
    "enclosing_if_branch": Consumer("String", "Int", "Bool"),
    "enclosing_array_element": Consumer("String", "Int", "Bool"),
    "interpolation": Consumer("Int", "Option<Int>", "Array<Int>"),
    "generic_call_operand": Consumer("String", "Int", "Bool"),
}

_ORDERS = ("first_fits", "second_fits", "neither_fits")


def _hole(form: str, first: str, second: str) -> tuple[str, int]:
    """The refused join of *form* over the values *first* and *second*,
    and the offset in it of the refusal's location: the `if` itself, the
    second arm of the `match`, the second element of the literal."""
    if form == "if":
        return f"if @Bool.0 then {{ {first} }} else {{ {second} }}", 0
    if form == "match":
        head = f"match @Bool.0 {{ true -> {first}, false -> "
        return f"{head}{second} }}", len(head)
    head = f"[{first}, "
    return f"{head}{second}]", len(head)


def _program(form: str, consumer: str, hole: str) -> tuple[str, str]:
    """A program in which *hole* (an expression of *form*) meets
    *consumer*, and the text just before *hole* in it."""
    c = _CONSUMERS[consumer]
    scalar = c.fits
    ty = f"Array<{scalar}>" if form == "array" else scalar
    value = f"[{_VALUE[scalar]}]" if form == "array" else _VALUE[scalar]
    helpers = ""
    if consumer == "body":
        ret, before, after = ty, "", ""
    elif consumer == "let":
        ret, before, after = "Unit", f"let @{ty} = ", ";\n  ()"
    elif consumer == "argument":
        helpers = (f"private fn take(@{ty} -> @Unit)\n{_CONTRACT}"
                   "{\n  ()\n}\n\n")
        ret, before, after = "Unit", "take(", ")"
    elif consumer == "operator":
        ret, before = "Int", ""
        after = "[0] + 1" if form == "array" else " + 1"
    elif consumer == "constructor_field":
        helpers = f"private data Box {{ MkBox({ty}) }}\n\n"
        ret, before, after = "Box", "MkBox(", ")"
    elif consumer == "enclosing_match_arm":
        ret, before = ty, "match @Bool.0 { true -> "
        after = f", false -> {value} }}"
    elif consumer == "enclosing_if_branch":
        ret, before = ty, "if @Bool.0 then { "
        after = f" }} else {{ {value} }}"
    elif consumer == "enclosing_array_element":
        ret, before, after = f"Array<{ty}>", "[", f", {value}]"
    elif consumer == "interpolation":
        ret, before, after = "String", '"x\\(', ')"'
    else:
        assert consumer == "generic_call_operand"
        helpers = (f"private forall<T> fn gid(@T -> @T)\n{_CONTRACT}"
                   "{\n  @T.0\n}\n\n")
        ret, before, after = ty, "gid(", ")"
    head = f"{helpers}private fn f(@Bool -> @{ret})\n{_CONTRACT}{{\n  {before}"
    return f"{head}{hole}{after}\n}}\n", head


def _arms(consumer: str, order: str) -> tuple[str, str]:
    c = _CONSUMERS[consumer]
    first, second = {
        "first_fits": (c.fits, c.other),
        "second_fits": (c.other, c.fits),
        "neither_fits": (c.other, c.third),
    }[order]
    return _VALUE[first], _VALUE[second]


def _position(text: str, offset: int) -> tuple[int, int]:
    """The 1-based line and column of *offset* in *text*."""
    before = text[:offset]
    return before.count("\n") + 1, offset - (before.rfind("\n") + 1) + 1


class Cell(NamedTuple):
    source: str
    code: str
    line: int
    column: int
    #: Where an array literal meets a context, the place of each element
    #: refused against it; otherwise the one place `line`, `column` name.
    places: tuple[tuple[int, int], ...] = ()


#: The consumers that give an array literal its element type: each element
#: is checked against it and refused where it stands (spec §4.12.1, #1948),
#: so a literal whose second element fits refuses its first, and one whose
#: elements neither fit refuses both.  A constructor's field and an
#: operand give it none, and the literal is its elements' join.
_ARRAY_CONTEXTS = ("body", "let", "argument", "enclosing_match_arm",
                   "enclosing_if_branch", "enclosing_array_element")


def cell(form: str, order: str, consumer: str) -> Cell:
    """The program of one cell and the refusal it reports."""
    first, second = _arms(consumer, order)
    hole, at = _hole(form, first, second)
    source, head = _program(form, consumer, hole)
    line, column = _position(source, len(head) + at)
    if form == "array" and consumer in _ARRAY_CONTEXTS:
        fits = _VALUE[_CONSUMERS[consumer].fits]
        places = tuple(
            _position(source, len(head) + offset)
            for offset, value in ((1, first), (at, second))
            if value != fits)
        return Cell(source, _CODE[form], *places[0], places)
    return Cell(source, _CODE[form], line, column)


def _shown(checked: pipeline.Checked) -> list[tuple[str, str, int, int]]:
    return [(d.severity, d.error_code, d.location.line, d.location.column)
            for d in checked.diagnostics]


@pytest.mark.parametrize("consumer", list(_CONSUMERS))
@pytest.mark.parametrize("order", _ORDERS)
@pytest.mark.parametrize("form", list(_CODE))
def test_refused_join_reports_the_refusal_alone(
        form: str, order: str, consumer: str) -> None:
    """The one rule: the program is refused, and its diagnostics are
    exactly the refusal, at its code, line and column."""
    c = cell(form, order, consumer)
    checked = pipeline.check(c.source)
    assert not checked.ok, c.source
    assert _shown(checked) == [
        ("error", c.code, line, column)
        for line, column in c.places or ((c.line, c.column),)], (
        c.source, [(d.error_code, d.description) for d in checked.diagnostics])


def test_repro_1922_the_issue_s_g_and_h(tmp_path: Path) -> None:
    """The issue's program: `g`'s `if` gave its then-branch's `Int` to a
    body declared `String`, a second error (E121); `h`'s, in the other
    order, gave none.  Each reports its E301 alone."""
    source = tmp_path / "cascade.vera"
    source.write_text(
        "private fn g(@Bool -> @String)\n"
        "  requires(true) ensures(true) effects(pure)\n"
        "{\n"
        '  if @Bool.0 then { 1 } else { "s" }\n'
        "}\n"
        "\n"
        "private fn h(@Bool -> @String)\n"
        "  requires(true) ensures(true) effects(pure)\n"
        "{\n"
        '  if @Bool.0 then { "s" } else { 1 }\n'
        "}\n",
        encoding="utf-8",
    )
    result = pipeline.cli("check", "--json", source)
    envelope = json.loads(result.stdout)
    assert envelope["ok"] is False
    shown = [(d["error_code"], d["location"]["line"], d["location"]["column"])
             for d in envelope["diagnostics"]]
    assert shown == [("E301", 4, 3), ("E301", 10, 3)]
    assert envelope["warnings"] == []


def test_repro_1922_an_independent_error_is_still_reported() -> None:
    """A refused `if` in one `let` and an unrelated E170 in another: both
    are reported, so typing the `if` `Unknown` hides nothing beside it."""
    source = (
        "private fn f(@Bool -> @Unit)\n"
        + _CONTRACT
        + "{\n"
        '  let @String = if @Bool.0 then { 1 } else { "s" };\n'
        '  let @Int = "x";\n'
        "  ()\n"
        "}\n"
    )
    checked = pipeline.check(source)
    assert [(d.error_code, d.location.line) for d in checked.diagnostics] == [
        ("E301", 4), ("E170", 5)]


# ---------------------------------------------------------------------
# A refused argument to a generic call (the fourth site)
# ---------------------------------------------------------------------
#
# A refused expression is typed `Unknown`, and a generic call's type
# variable that only a refused argument could bind was left as the
# callee's own variable: a built-in's `T` under `Array<T>` reached the
# call's result, an index handed it on, and the body judged it (E121,
# "body has type ?").  A variable only a refused argument could bind is
# now `Unknown` in the call's result.  "Refused" is a reported error,
# never the type alone: a typed hole is typed `Unknown` with a warning
# (W001), and its call keeps the type it had.
#
# The matrix crosses the refused expression, the generic callee's
# parameter shape and what reads the call's result, under the same one
# rule as the joins above.

# The refused expression, and the offset in it of its refusal.
_REFUSED = {
    "if": ('if @Bool.0 then { 1 } else { "s" }', 0, "E301"),
    "match": ('match @Bool.0 { true -> 1, false -> "s" }',
              len("match @Bool.0 { true -> 1, false -> "), "E302"),
    "array": ('[1, "s"]', len("[1, "), "E162"),
    "unknown_function": ("nosuch(@Int.0)", 0, "E200"),
    "unknown_slot": ("@Int.7", 0, "E130"),
}

# The generic callee, R the refused argument: a user generic whose
# parameter is the bare variable, a built-in's `Array<T>`, a built-in's
# function type that alone mentions its `B`, and a built-in whose other
# argument binds the variable.
_CALLEES = {
    "bare_variable": "one(R)",
    "array_of_variable": "array_reverse(R)",
    "function_type": "array_map([1, 2], R)",
    "other_argument_binds": "array_append(R, 1)",
}

_PREDICATE = "fn(@Int -> @Bool) effects(pure) { true }"

# What reads the call's result C, and the type the function returns.
_READERS = {
    "body": ("C", "Array<Int>"),
    "index": ("C[0]", "Int"),
    "builtin_returning_the_element": (
        f"option_unwrap_or(array_find(C, {_PREDICATE}), 0)", "Int"),
    "match_arm": ("match C[0] { 0 -> 1, _ -> 2 }", "Int"),
}

_ONE = ("private forall<T> fn one(@T -> @Array<T>)\n" + _CONTRACT
        + "{\n  [@T.0]\n}\n\n")


def _argument_program(argument: str, callee: str, reader: str) -> tuple[str, str]:
    """The program in which *argument* is passed to *callee* and *reader*
    reads the result, and the text just before *argument*."""
    body, ret = _READERS[reader]
    call = _CALLEES[callee]
    expr = body.replace("C", call)
    before_arg = expr[:expr.index("R")]
    head = (f"{_ONE}private fn f(@Int, @Bool -> @{ret})\n{_CONTRACT}"
            f"{{\n  {before_arg}")
    source = f"{head}{argument}{expr[expr.index('R') + 1:]}\n}}\n"
    return source, head


def argument_cell(refused: str, callee: str, reader: str) -> Cell:
    """The program of one cell and the refusal it reports."""
    text, at, code = _REFUSED[refused]
    source, head = _argument_program(text, callee, reader)
    line, column = _position(source, len(head) + at)
    return Cell(source, code, line, column)


@pytest.mark.parametrize("reader", list(_READERS))
@pytest.mark.parametrize("callee", list(_CALLEES))
@pytest.mark.parametrize("refused", list(_REFUSED))
def test_refused_argument_reports_the_refusal_alone(
        refused: str, callee: str, reader: str) -> None:
    """The one rule: the program is refused, and its diagnostics are
    exactly the refusal, at its code, line and column."""
    c = argument_cell(refused, callee, reader)
    checked = pipeline.check(c.source)
    assert not checked.ok, c.source
    assert _shown(checked) == [
        ("error", c.code, line, column)
        for line, column in c.places or ((c.line, c.column),)], (
        c.source, [(d.error_code, d.description) for d in checked.diagnostics])


def _a_program(name: str, params: str, ret: str, forall: str = "") -> str:
    return (f"{_ONE}private {forall}fn {name}({params} -> @{ret})\n"
            f"{_CONTRACT}{{\n  array_reverse(nosuch(@{ret}.0))[0]\n}}\n")


def test_repro_1922_a4_an_unknown_argument_under_a_built_in_s_array() -> None:
    """`array_reverse(nosuch(..))[0]` at `Int`: the E200 alone, where the
    built-in's `T`, which only the refused argument could bind, reached
    the body (E121, "body has type ?")."""
    checked = pipeline.check(_a_program("a4", "@Int", "Int"))
    assert not checked.ok
    assert _shown(checked) == [("error", "E200", 10, 17)], [
        (d.error_code, d.description) for d in checked.diagnostics]


def test_repro_1922_a5_the_same_at_the_function_s_own_variable() -> None:
    """The same at a generic function's own `T`: the E200 alone, where
    the body was judged `?` against `T` (E121)."""
    checked = pipeline.check(_a_program("a5", "@T", "T", "forall<T> "))
    assert not checked.ok
    assert _shown(checked) == [("error", "E200", 10, 17)], [
        (d.error_code, d.description) for d in checked.diagnostics]


def _hole_program(argument: str) -> str:
    return (f"private fn f(@Int, @Bool -> @Int)\n{_CONTRACT}"
            f"{{\n  array_reverse({argument})[0]\n}}\n")


@pytest.mark.parametrize(("argument", "shown"), [
    ("?", [("error", "E121", 4, 3), ("warning", "W001", 4, 17)]),
    ("if @Bool.0 then { ? } else { ? }",
     [("error", "E121", 4, 3), ("warning", "W001", 4, 35),
      ("warning", "W001", 4, 46)]),
])
def test_a_hole_s_argument_keeps_what_main_reports(
        argument: str, shown: list[tuple[str, str, int, int]]) -> None:
    """Current behaviour, pinned: a typed hole is typed `Unknown` with a
    warning (W001) and no error, so it is no refused argument, and the
    built-in's variable it leaves open still reaches the body (E121).
    The program stays refused, and each W001 is reported once.  The open
    variable under a built-in is another member, of the class of issue
    1952, not this one's."""
    checked = pipeline.check(_hole_program(argument))
    assert not checked.ok
    assert sorted(_shown(checked)) == sorted(shown)


def test_repro_1922_a_refusal_beside_a_hole_is_a_refused_argument() -> None:
    """An argument that holds a hole and a refusal reported an error: the
    variable only it could bind is `Unknown`, and the E200 stands with
    the hole's W001 and no E121."""
    checked = pipeline.check(
        _hole_program("if @Bool.0 then { ? } else { nosuch(1) }"))
    assert not checked.ok
    assert sorted(_shown(checked)) == [
        ("error", "E200", 4, 46), ("warning", "W001", 4, 35)]


@pytest.mark.parametrize(("body", "shown"), [
    # An element whose type stands holds the refusal of an index inside it
    # (E164): it is made beside the literal's E162, as at main.
    ('array_length([{ [][0]; 1 }, "s"])', [("E162", 4, 31), ("E164", 4, 19)]),
    # Against a context each element is checked in its turn (#1948): the
    # index's E164 is made as the first element is, before the second's
    # E162.
    ('let @Array<Int> = [{ [][0]; 1 }, "s"];\n  0',
     [("E164", 4, 24), ("E162", 4, 36)]),
    ('array_length(["s", { [][0]; 1 }])', [("E162", 4, 24), ("E164", 4, 24)]),
    # An open element's index would take the literal's element type, and
    # the literal has none: the E162 alone, as at main.
    ('array_length(["s", [][0], 1])', [("E162", 4, 29)]),
])
def test_repro_1922_a_refused_literal_makes_its_elements_own_refusals(
        body: str, shown: list[tuple[str, int, int]]) -> None:
    """A refused literal is typed `Unknown`, and an index an element holds
    that its own type does not close is still refused (E164): an
    independent error beside the refusal stays reported."""
    checked = pipeline.check(
        f"private fn f(@Int -> @Int)\n{_CONTRACT}{{\n  {body}\n}}\n")
    assert not checked.ok
    assert [(d.error_code, d.location.line, d.location.column)
            for d in checked.diagnostics] == shown
