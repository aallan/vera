"""A type a call lost, beside each data type of the fit's matrix (#1909).

`map_values(spin(()))` gives a built-in no type for one of its variables
(#1688), so the array it returns has a type variable nothing will fill.
Where two arms of a join meet beside it, the variable is a leaf of the one
walk that decides a fit (`vera/types.py`), and changes nothing else.  Each
cell is checked twice, with the lost variable and with a call that states
the type (:func:`program`): what the first accepts the second accepts, and
where the second alone is accepted, a rule here says why (:func:`kept`).
"""
from __future__ import annotations

import pytest

from tests import pipeline
from tests.test_data_type_fit_1909 import (
    ARGUMENTS, HOLDERS, built, declared, finished, read, verdict)
from tests.test_data_type_join_1909 import PAIRS
from tests.test_never_result_fit_1909 import codes, fn
from vera import ast
from vera.checker.core import TypeChecker
from vera.types import INT, STRING, UnknownType

pytestmark = pytest.mark.matrix(decides=[
    "vera/types.py", "vera/checker/core.py", "vera/checker/control.py",
    "vera/checker/calls.py"])

#: Each built-in whose result keeps a variable its argument lost.
LOST = ("map_keys", "map_values", "set_to_array")

#: How the two arms meet, and which holds the lost variable.
FORMS = {
    "match": "match @Int.0 { 0 -> {ONE}, _ -> {TWO} }",
    "if": "if @Int.0 == 0 then { {ONE} } else { {TWO} }",
    "array": "[{ONE}, {TWO}][0]",
}
SIDES = {"first": (True, False), "second": (False, True),
         "both": (True, True)}

SPIN = (fn("forall<B> fn spin(@Unit -> @B)", "spin(())", "<Diverge>")
        + fn("fn stated(@Unit -> @Array<Int>)", "stated(())", "<Diverge>"))


def program(name: str, one: str, two: str, form: str, at: str, side: str,
            lost: str | None) -> str:
    """Two arms, `Tuple(<an array>, <an H>)`, joined and read at `H<at>`;
    the array on *side* from the built-in *lost*, or from a call that states
    its type where *lost* is None."""
    from_call = "stated(())" if lost is None else f"{lost}(spin(()))"
    given = (f"if @Int.0 == 1 then {{ {from_call} }} else {{ [] }}", "[1]")
    arms = [f"Tuple({given[0 if holds else 1]}, {arm}(()))"
            for holds, arm in zip(SIDES[side], ("one", "two"))]
    met = FORMS[form].replace("{ONE}", arms[0]).replace("{TWO}", arms[1])
    used = f"H<{ARGUMENTS[at][0]}>"
    source = finished(
        declared(name, at, one, two)
        + "".join(fn(f"fn {called}(@Unit -> @H<{ARGUMENTS[arg][0]}>)",
                     built(HOLDERS[name], arg))
                  for called, arg in (("one", one), ("two", two)))
        + SPIN + fn("fn main(@Int -> @Int)",
                    f"match {met} {{ Tuple(_, @{used}) -> "
                    f"{read(name, at, f'@{used}.0')} }}", "<Diverge>",
                    vis="public"))
    return (source.replace("effects(<Diverge>)", "effects(<Async, Diverge>)")
            if "Future" in source else source)


#: Each built-in meets every form and every side for each holder and pair.
CELLS = [
    pytest.param(name, one, two, form, at, side, LOST[(i + j) % len(LOST)],
                 id=f"{name}-{one}-{two}-{form}-at-{at}-{side}")
    for name in HOLDERS for one, two in PAIRS
    for i, form in enumerate(FORMS) for at in dict.fromkeys((one, two))
    for j, side in enumerate(SIDES)]


def kept(name: str, one: str, two: str, form: str, side: str) -> str | None:
    """The code a cell is refused with still where its twin may be
    accepted, by rule, or None.

    By order: where the variable is met, the join is asked one way round
    alone (#1688, #1918), so a `match` whose later arm holds it, and an `if`
    one branch of which does, have no join whatever else the arms hold.  By
    narrowing: the arm met first holds a function value the other's type
    takes only by a narrowing, so the two would need the first's type.  By
    the settled type: an array literal's element that holds the variable is
    held to the type of the elements that hold none."""
    if (form, side) in {("match", "second"), ("if", "first"),
                        ("if", "second")}:
        return {"match": "E302", "if": "E301"}[form]
    if side == "both":
        return None
    met, other = ((two, one) if (form, side) == ("array", "second")
                  else (one, two))
    fit = verdict(HOLDERS[name].kind, met, other)
    if fit == "E190":
        return "E302" if form == "match" else "E190"
    return "E162" if form == "array" and fit != "fits" else None


@pytest.mark.parametrize(
    ("name", "one", "two", "form", "at", "side", "lost"), CELLS)
def test_the_variable_accepts_nothing_its_twin_refuses(
        name: str, one: str, two: str, form: str, at: str, side: str,
        lost: str) -> None:
    source = program(name, one, two, form, at, side, lost)
    found = codes(source)
    twin = codes(program(name, one, two, form, at, side, None))
    if twin:
        assert found, (twin, source)
        return
    rule = kept(name, one, two, form, side)
    assert found == ([] if rule is None else [rule]), source


def test_each_built_in_meets_every_holder_and_pair() -> None:
    met = {(c.values[0], c.values[1], c.values[2], c.values[-1])
           for c in CELLS}
    assert len(met) == len(HOLDERS) * len(PAIRS) * len(LOST)


# --- The reported instances -------------------------------------------------

TAKES = """\
type Zero = fn(Never -> Int) effects(pure);
type Take = fn(Int -> Int) effects(pure);

private data Sink<T> { Sink(fn(T -> Int) effects(pure)) }

"""
ZERO = "fn(@Never -> @Int) effects(pure) { 1 }"
TAKE = "fn(@Int -> @Int) effects(pure) { @Int.0 }"
APPLIED = "match @Sink<Int>.0 { Sink(@Take) -> apply_fn(@Take.0, 5) }"
EMPTY = "if @Int.0 == 1 then { map_values(spin(())) } else { [] }"


def _met(none: tuple[str, str], some: tuple[str, str], read_by: str,
         met: str = FORMS["match"], given: str = EMPTY) -> str:
    """The arm of *none* holds the lost variable, and *read_by* takes the
    `Tuple`."""
    joined = met.replace("{ONE}", f"Tuple({given}, none(()))").replace(
        "{TWO}", "Tuple([1], some(()))")
    return TAKES + SPIN + fn(f"fn none(@Unit -> @{none[0]})", none[1]) + fn(
        f"fn some(@Unit -> @{some[0]})", some[1]) + fn(
        "fn main(@Int -> @Int)", f"match {joined} {{ {read_by} }}",
        "<Diverge>", vis="public")


SINKS = (("Sink<Never>", f"Sink({ZERO})"), ("Sink<Int>", f"Sink({TAKE})"),
         f"Tuple(_, @Sink<Int>) -> {APPLIED}")


def test_repro_a_sink_of_never_was_taken_as_one_of_int() -> None:
    """It checked, verified with every obligation proved, and trapped at an
    indirect call: `Sink<Never>` was compared by its argument, either way."""
    assert codes(_met(*SINKS)) == ["E314"]
    # The same arms where the variable is written out.
    assert codes(_met(*SINKS, given="stated(())")) == ["E314"]


def test_repro_a_function_of_never_was_taken_as_one_of_int() -> None:
    assert codes(_met(("Zero", ZERO), ("Take", TAKE),
                      "Tuple(_, @Take) -> apply_fn(@Take.0, 5)")) == ["E314"]


def test_repro_a_sink_read_part_by_part_was_taken_too() -> None:
    assert codes(_met(*SINKS[:2], "Tuple(_, Sink(@Take)) -> "
                      "apply_fn(@Take.0, 5)")) == ["E314"]


def test_repro_an_option_of_int_was_taken_as_one_of_never() -> None:
    """The arm that ran gave a `Some` no pattern could hold."""
    assert codes(_met(
        ("Option<Int>", "Some(5)"), ("Option<Never>", "None"),
        "Tuple(_, Some(@Never)) -> @Never.0, Tuple(_, None) -> 7")) == [
            "E314"]


def test_repro_two_branches_that_both_lose_a_type() -> None:
    """The `if` took its `then` branch's type for both."""
    lost = EMPTY.replace("map_values", "set_to_array")
    for one, two in (("none", "some"), ("some", "none")):
        met = (f"if @Int.0 == 0 then {{ Tuple({EMPTY}, {one}(())) }} "
               f"else {{ Tuple({lost}, {two}(())) }}")
        assert codes(_met(*SINKS, met=met)) == ["E314"], (one, two)


@pytest.mark.parametrize("lost", LOST)
def test_repro_an_accepted_join_past_a_lost_variable_runs(lost: str) -> None:
    """Each form the variable is accepted in gives each arm's value."""
    for form, side in (("match", "first"), ("array", "first"),
                       ("array", "second")):
        source = program("parameter_and_result", "int", "int", form, "int",
                         side, lost)
        assert codes(source) == [], source
        assert pipeline.verify(source, reconcile=True).ok, source
        for given in (0, 2):
            assert pipeline.run(source, args=[given]).value == 41, source


def test_two_branches_that_lose_different_parts_join() -> None:
    """Each branch holds a variable where the other states a type, so either
    side of the pair may be the one that is lost."""
    lost = "map_values(spin(()))"
    source = SPIN + fn(
        "fn main(@Bool -> @Int)",
        f"match if @Bool.0 then {{ Tuple({lost}, [1]) }} else "
        f"{{ Tuple([1], {lost}) }} {{ Tuple(_, @Array<Int>) -> 1 }}",
        "<Diverge>")
    assert codes(source) == []


def test_a_lost_type_fills_nothing_beside_an_open_behaviour() -> None:
    """`opt(())` holds a function over a variable no argument fixes, which
    the join leaves alone: the lost variable beside it is not what stops the
    join, and does not start it again."""
    lost = "map_values(spin(()))"
    opt = fn("forall<T> fn opt(@Unit -> @Option<fn(T -> T) effects(pure)>)",
             "None")
    for met, code in (
            (f"if @Bool.0 then {{ Tuple({lost}, opt(())) }} else "
             f"{{ Tuple([1], None) }}", "E301"),
            (f"match @Bool.0 {{ true -> Tuple({lost}, [opt(())]), "
             f"false -> Tuple([1], []) }}", "E302")):
        source = SPIN + opt + fn(
            "fn main(@Bool -> @Int)",
            f"match {met} {{ Tuple(_, _) -> 1 }}", "<Diverge>")
        assert codes(source) == [code], met


def test_an_arm_no_code_explains_is_refused() -> None:
    """The join is worked out so that each arm fits it.  One that did not
    was passed over where neither E190 nor E193 told of it."""
    checker = TypeChecker()
    arm = ast.IntLit(value=1)
    assert isinstance(checker._value_join(INT, [(arm, STRING)]), UnknownType)
    (told,) = checker.errors
    assert told.error_code == "E302"
    assert "This value has type String" in told.description
    assert checker._value_join(INT, [(arm, INT)]) == INT
    assert len(checker.errors) == 1


def test_a_lost_type_bound_first_lets_the_arms_join() -> None:
    """The form the changelog gives for two arms refused by narrowing."""
    lost = "if @Int.0 == 1 then { map_values(spin(())) } else { [] }"
    for one, two, form, side, code in (
            ("nat", "int", "match", "first", "E302"),
            ("nat", "int", "array", "first", "E190"),
            ("int", "nat", "array", "second", "E190")):
        source = program("parameter", one, two, form, "nat", side,
                         "map_values")
        assert codes(source) == [code], source
        bound = source.replace(lost, "@Array<Int>.0").replace(
            "{\n  match ", f"{{\n  let @Array<Int> = {lost};\n  match ")
        assert codes(bound) == [], bound
        assert pipeline.run(bound, args=[0]).value == 47, bound


def test_an_element_that_lost_a_type_is_held_to_the_settled_one() -> None:
    """The elements that hold no lost variable give the literal its type,
    and one that does not fit it is refused, wherever it is written."""
    for one, two, side in (("never", "int", "second"),
                           ("int", "never", "first")):
        source = program("bare", one, two, "array", "int", side,
                         "map_values")
        assert codes(source) == ["E162"], source
