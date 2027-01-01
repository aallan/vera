"""What E190 and E193 say of a program is so, and the fix they print checks
(#1909).

Two matrices.  The first is every cell of `test_data_type_fit_1909` that is
refused with one of the two: each type the description states is one the
program writes, or the one two refinements have together, and the program
with the type the fix names written throughout is accepted.  The second is a constructor call
whose type comes from one argument and which holds a function by another
(:data:`SHAPES`): the fix prints a `let`, and the program with that `let`
before the call and its slot in the argument's place is accepted.
"""
from __future__ import annotations

import re

import pytest

from tests import pipeline
from tests.test_data_type_fit_1909 import (
    ARGUMENTS, CELLS as FIT_CELLS, program)
from tests.test_never_result_fit_1909 import codes, fn
from vera.errors import Diagnostic

pytestmark = pytest.mark.matrix(decides=[
    "vera/types.py", "vera/checker/core.py", "vera/checker/control.py",
    "vera/checker/calls.py", "vera/checker/expressions.py"])

ALIASES = {"Pos": "{ @Int | @Int.0 > 0 }", "Big": "{ @Int | @Int.0 > 9 }"}
FUNCTION = re.compile(r"fn\((?:[^()]|\([^()]*\))*\) effects\([^)]*\)")
REWRITE = re.compile(r"`(H<.*?>)` here, or for an arm or an element that "
                     r"value comes from, write `(H<.*?>)`\.")


def written(text: str) -> str:
    """*text* with each alias as it is defined and no slot marks, so that a
    closure's header reads as its type does."""
    for alias, meant in ALIASES.items():
        text = re.sub(rf"\b{alias}\b", meant, text)
    return text.replace("@", "")


def refused(source: str) -> list[Diagnostic]:
    return [d for d in pipeline.check(source).errors
            if d.error_code in ("E190", "E193")]


def argument_of(holder: str) -> str:
    """The name in `ARGUMENTS` of `H<...>`'s argument."""
    (name,) = [n for n, (ty, _, _) in ARGUMENTS.items()
               if written(f"H<{ty}>") == written(holder)]
    return name


@pytest.mark.parametrize(("name", "a", "b", "flow"), FIT_CELLS)
def test_a_refusal_is_true_and_its_fix_checks(
        name: str, a: str, b: str, flow: str) -> None:
    source = program(name, a, b, flow)
    has = {a, b}
    text = written(source)
    if has == {"pos", "big"}:
        # Two refinements have their base together: an arm's fix or a
        # joined value's description names it.
        has.add("int")
        text += written(program(name, "int", "int", flow))
    for told in refused(source):
        for stated in FUNCTION.findall(written(told.description)):
            assert stated in text, (stated, source)
        for old, new in REWRITE.findall(told.fix):
            assert argument_of(old) in has, (old, source)
            at = argument_of(new)
            assert at in has, (new, source)
            assert codes(program(name, at, at, flow)) == [], (told, source)


# --- A constructor call whose type another argument gives it ----------------

#: The fields, and the call: `{X}` the argument that gives the type, `{B}`
#: the type the function is written at, `{V}` a value of it.
SHAPES = {
    "parameter": ("T, fn(T -> Int) effects(pure)",
                  "Pair({X}, fn(@{B} -> @Int) effects(pure) { 1 })"),
    "result": ("T, fn(Int -> T) effects(pure)",
               "Pair({X}, fn(@Int -> @{B}) effects(pure) { 7 })"),
    "both": ("T, fn(T -> T) effects(pure)",
             "Pair({X}, fn(@{B} -> @{B}) effects(pure) { @{B}.0 })"),
    "option": ("Option<T>, fn(T -> Int) effects(pure)",
               "Pair(Some({X}), fn(@{B} -> @Int) effects(pure) { 1 })"),
    "held": ("T, Option<fn(T -> Int) effects(pure)>",
             "Pair({X}, Some(fn(@{B} -> @Int) effects(pure) { 1 }))"),
    "beside": ("Bool, T, fn(T -> Int) effects(pure)",
               "Pair(true, {X}, fn(@{B} -> @Int) effects(pure) { 1 })"),
}
#: Where the call's value goes, at `Pair<{B}>`.
FLOWS = {
    "return": ("Pair<{B}>", "{CALL}"),
    "let": ("Int", "let @Pair<{B}> = {CALL};\n  1"),
    "argument": ("Int", "use({CALL})"),
    "arm": ("Int", "match {CALL} { @Pair<{B}> -> 1 }"),
    "in_an_option": ("Int", "let @Option<Pair<{B}>> = Some({CALL});\n  1"),
    "element": ("Int", "let @Array<Pair<{B}>> = [{CALL}];\n  1"),
    "branch": ("Int", "let @Pair<{B}> = if true then { {CALL} } else "
               "{ {CALL} };\n  1"),
}
GIVEN = {"slot": "@{A}.0", "call": "plain(())"}
TURNS = [("Nat", "Int"), ("Int", "Nat"), ("Pos", "Int"), ("Int", "Pos")]


def held_by_a_call(shape: str, flow: str, given: str, a: str,
                   b: str) -> str:
    fields, call = SHAPES[shape]
    result, body = FLOWS[flow]
    call = call.replace("{X}", GIVEN[given])
    def filled(text: str) -> str:
        return text.replace("{CALL}", call).replace("{A}", a).replace(
            "{B}", b)
    return ("type Pos = { @Int | @Int.0 > 0 };\n\n"
            f"private data Pair<T> {{ Pair({fields}) }}\n\n"
            + fn(f"fn plain(@Unit -> @{a})", "3")
            + fn(f"fn use(@Pair<{b}> -> @Int)", "1")
            + fn(filled(f"fn f(@{{A}} -> @{result})"), filled(body)))


def held_of(shape: str, a: str) -> str:
    """The type of the argument of `shape` that gives the call its type, as
    a message writes it."""
    ty = ALIASES.get(a, a)
    return f"Option<{ty}>" if shape == "option" else ty


CALLS = [pytest.param(shape, flow, given, a, b,
                      id=f"{shape}-{flow}-{given}-{a}-at-{b}")
         for shape in SHAPES for flow in FLOWS for given in GIVEN
         for a, b in TURNS]
BOUND = re.compile(r"`let @(.*) = (.*);`, and pass the slot it binds in "
                   r"place of `(.*)`\.", re.DOTALL)


def bound_first(source: str, fix: str) -> str:
    """*source* with the `let` of *fix* first in `f`, and the slot it binds
    in place of the argument it names."""
    found = BOUND.search(fix)
    assert found is not None, fix
    ty, given, replaced = found.groups()
    assert given == replaced
    slot = "@Int.0" if ty.startswith("{") else f"@{ty}.0"
    before, body = source.split("fn f(")
    head, body = body.split("{\n  ", 1)
    assert given in body, (given, source)
    return (f"{before}fn f({head}{{\n  let @{ty} = {given};\n  "
            f"{body.replace(given, slot)}")


@pytest.mark.parametrize(("shape", "flow", "given", "a", "b"), CALLS)
def test_a_call_s_argument_bound_first_checks(
        shape: str, flow: str, given: str, a: str, b: str) -> None:
    source = held_by_a_call(shape, flow, given, a, b)
    errors = pipeline.check(source).errors
    assert {d.error_code for d in errors} <= {"E190"}, source
    if (a, b) == ("Nat", "Int") and shape not in ("result", "both"):
        assert errors and all(BOUND.search(d.fix) for d in errors), source
    said = [d for d in errors if BOUND.search(d.fix)]
    for told in said:
        for stated in FUNCTION.findall(written(told.description)):
            assert stated in written(source) or (
                f"has type {held_of(shape, a)}," in told.description)
        fixed = bound_first(source, told.fix)
        assert codes(fixed) == [], fixed
    if errors and not said:
        # The closure takes less than the field it is written for: it is
        # the one the fix rewrites.
        assert all("parameter 0 is `Pos`" in d.description
                   or "parameter 0 is `{ @Int | @Int.0 > 0 }`" in d.description
                   for d in errors), errors
        fixed = source.replace("fn(@Pos -> @Int)", "fn(@Int -> @Int)")
        assert codes(fixed) == [], fixed


# --- The reported instances -------------------------------------------------

CALLED = held_by_a_call("parameter", "return", "slot", "Nat", "Int")


def test_repro_a_call_s_type_is_what_the_refusal_names() -> None:
    """The refusal said the closure's parameter was declared `Nat`, where
    the program declares it `@Int`, and its fix changed nothing."""
    (told,) = pipeline.check(CALLED).errors
    assert told.error_code == "E190"
    assert told.description == (
        "The constructor call that holds a function value of type "
        "fn(Int -> Int) effects(pure) has type Pair<Nat>: its argument "
        "`@Nat.0` has type Nat, which gives the call that type, so the "
        "function is held as a fn(Nat -> Int) effects(pure).  Where it is "
        "used, the return type of 'f' gives it the type fn(Int -> Int) "
        "effects(pure), and the one does not fit the other.")
    assert "`let @Int = @Nat.0;`" in told.fix
    fixed = bound_first(CALLED, told.fix)
    assert "Pair(@Int.0, fn(@Int" in fixed
    assert codes(fixed) == []


def test_repro_a_pattern_s_part_names_the_call_it_matches() -> None:
    """The function meets the pattern's type by itself, below the `Pair`."""
    source = CALLED.replace("-> @Pair<Int>)", "-> @Int)").replace(
        "\n\nprivate data", "\ntype Take = fn(Int -> Int) effects(pure);"
        "\n\nprivate data").replace(
        "  Pair(@Nat.0, fn(@Int -> @Int) effects(pure) { 1 })",
        "  match Pair(@Nat.0, fn(@Int -> @Int) effects(pure) { 1 }) {\n"
        "    Pair(@Int, @Take) -> apply_fn(@Take.0, @Int.0)\n  }")
    (told,) = pipeline.check(source).errors
    assert told.error_code == "E190"
    assert codes(bound_first(source, told.fix)) == []


def test_repro_a_call_inside_another_is_the_one_named() -> None:
    source = held_by_a_call("parameter", "in_an_option", "slot", "Nat", "Int")
    (told,) = pipeline.check(source).errors
    assert "has type Pair<Nat>: its argument `@Nat.0`" in told.description
    assert codes(bound_first(source, told.fix)) == []


def test_a_closure_that_is_unfit_itself_is_the_one_named() -> None:
    """The closure takes a `Nat` where the call's value is asked for at
    `Int`: a `let` for the other argument would leave it refused."""
    source = CALLED.replace("fn(@Int -> @Int)", "fn(@Nat -> @Int)")
    (told,) = pipeline.check(source).errors
    assert "Declare the closure's parameter 0 as `@Int`" in told.fix
    assert BOUND.search(told.fix) is None


def test_a_field_s_own_type_is_not_put_down_to_another_argument() -> None:
    source = ("private data M<T> { M(T, fn(Int -> Int) effects(pure)) }\n\n"
              + fn("fn f(@Unit -> @M<Int>)",
                   "M(1, fn(@Nat -> @Int) effects(pure) { 1 })"))
    (told,) = pipeline.check(source).errors
    assert told.error_code == "E190"
    assert "where field 1 of 'M' gives it" in told.description
    assert "declare field 1 of 'M' at" in told.fix


@pytest.mark.parametrize(("fields", "first", "said"), [
    ("Z, H(H<T>, fn(T -> Int) effects(pure))", "Z", "H<{P}>"),
    ("H(Option<fn(T -> Int) effects(pure)>, fn(T -> Int) effects(pure))",
     "None", "Option<fn({P} -> Int) effects(pure)>")])
def test_repro_a_call_s_other_argument_is_named(
        fields: str, first: str, said: str) -> None:
    """The first argument is read at the type asked of the call, and the
    closure then gives the call another: the refusal named the first alone,
    and its fix was to declare the closure as it is declared already."""
    source = ("type Pos = { @Int | @Int.0 > 0 };\n\n"
              f"private data H<T> {{ {fields} }}\n\n"
              + fn("fn f(@Unit -> @H<Pos>)",
                   f"H({first}, fn(@Int -> @Int) effects(pure) {{ 1 }})"))
    (told,) = pipeline.check(source).errors
    assert told.error_code == "E190"
    assert (f"inside a value of type {said.replace('{P}', ALIASES['Pos'])}, "
            f"is used where field 0 of 'H', in a call its other arguments "
            f"give the type H<Int>, gives it") in told.description
    assert (f"build the call's other arguments for `H<{ALIASES['Pos']}>`, "
            f"the type asked of the call") in told.fix
    assert codes(source.replace("fn(@Int ->", "fn(@Pos ->")) == []
    assert codes(source.replace("  H(", "  let @H<Int> = H(").replace(
        "{ 1 })", "{ 1 });\n  @H<Int>.0")) == []


def test_repro_a_join_s_fix_binds_the_argument_that_gives_the_type() -> None:
    """An arm's fix was to write `Pair<Int>` for its `Pair<Nat>`, and the
    call that builds it was then the one refused."""
    made = fn("fn made(@Unit -> @Pair<Nat>)",
              "Pair(plain(()), fn(@Nat -> @Int) effects(pure) { 1 })")
    source = CALLED[:CALLED.index("private fn f(")] + fn(
        "fn wide(@Unit -> @Pair<Int>)",
        "Pair(0 - 5, fn(@Int -> @Int) effects(pure) { 1 })") + made + fn(
        "fn main(@Bool -> @Int)",
        "match if @Bool.0 then { wide(()) } else { made(()) } "
        "{ Pair(_, _) -> 1 }")
    (told,) = pipeline.check(source).errors
    assert told.error_code == "E190"
    assert "`Pair<Nat>` here, or for an arm" in told.fix
    assert "comes from, write `Pair<Int>`." in told.fix
    assert ("bind the argument with a `let` first, at the type `Pair<Int>` "
            "holds there") in told.fix
    fixed = source.replace(made, made.replace("Pair<Nat>", "Pair<Int>").replace(
        "@Nat ->", "@Int ->").replace(
        "Pair(plain(())", "let @Int = plain(());\n  Pair(@Int.0"))
    assert codes(fixed) == [], fixed


def test_a_holder_of_functions_alone_names_no_argument() -> None:
    source = ("private data H<T> { H(fn(T -> Int) effects(pure)) }\n\n"
              + fn("fn use(@H<Int> -> @Int)", "1")
              + fn("fn f(@H<Nat> -> @Int)", "use(@H<Nat>.0)"))
    (told,) = pipeline.check(source).errors
    assert "bind the argument" not in told.fix
