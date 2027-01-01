"""Two instances of one data type brought together (#1909, spec §2.8 rule 5
and §4.8).

A join works out one type for two arms.  Which way each type argument goes
there is what the data type's fields say, as for a fit: two arms of
`data Sink<T> { Sink(fn(T -> Int)) }`, a `Sink<Int>` and a `Sink<Nat>`, are
both a `Sink<Nat>` and not both a `Sink<Int>`.

The matrix is each field position of `test_data_type_fit_1909` x two
arguments, in either order x the form that brings the two together
(:data:`FORMS`) x the argument the value is then used at x whether that type
is written where the two meet.  What a cell should do is not asked of the
checker: each arm's value is used the way the field's position allows, so
the program is sound where the position lets the value of each arm be used
at the type it is read at (:func:`verdict`).  A sound program is accepted,
and each arm run gives the value computed here; any other is refused.
:func:`left` states the sound programs that are refused still, by rule.
"""
from __future__ import annotations

import pytest

from tests import pipeline
from tests.test_data_type_fit_1909 import (
    ARGUMENTS, AS_INT, HOLDERS, as_a_value, built, declared, finished, read,
    verdict)
from tests.test_never_result_fit_1909 import codes, fn

pytestmark = pytest.mark.matrix(decides=[
    "vera/types.py", "vera/environment.py", "vera/regularity.py",
    "vera/checker/control.py", "vera/checker/calls.py",
    "vera/checker/expressions.py", "vera/checker/resolution.py"])

UNORDERED = [("int", "int"), ("never", "int"), ("never", "string"),
             ("int", "nat"), ("int", "pos"), ("nat", "pos"),
             ("big", "pos"),
             ("string", "int"), ("future_never", "future_int")]
PAIRS = [p for a, b in UNORDERED for p in dict.fromkeys([(a, b), (b, a)])]

#: How `one(())` and `two(())` meet; `@Bool.0` says which is read.
FORMS: dict[str, str] = {
    "if": "if @Bool.0 then { one(()) } else { two(()) }",
    "match": "match @Bool.0 { true -> one(()), false -> two(()) }",
    "array": "[one(()), two(())]",
    "generic": "pick(@Bool.0, one(()), two(()))",
    "handler": "handle[Exn<Int>] {\n    throw(@Int) -> { one(()) }\n"
               "  } in {\n    if @Bool.0 then { throw(1) } else { two(()) }\n"
               "  }",
    "tuple": "Tuple(one(()), two(()))",
}
#: What an arm's place in a form is, where a type is asked for: a value of
#: `H<at>` itself, or a part of one of these.
WITHIN = {"array": "Array<{H}>", "tuple": "Tuple<{H}, {H}>"}

#: Forms that work out both values, whichever is read.
BOTH_RUN = {"array", "generic", "tuple"}
PICK = fn("forall<X> fn pick(@Bool, @X, @X -> @X)",
          "if @Bool.0 then { @X.1 } else { @X.0 }")


def program(name: str, one: str, two: str, form: str, at: str,
            asked: bool) -> str:
    """`arm(true)` reads the first value and `arm(false)` the second, each
    at `H<at>`."""
    used = f"H<{ARGUMENTS[at][0]}>"
    met = FORMS[form]
    binder = WITHIN.get(form, "{H}").replace("{H}", used)
    whole = f"@{binder}.0" if asked else met
    if form == "tuple":
        body = (f"match {whole} {{ Tuple(@{used}, @{used}) -> "
                f"if @Bool.0 then {{ {read(name, at, f'@{used}.1')} }} else "
                f"{{ {read(name, at, f'@{used}.0')} }} }}")
    elif form == "array":
        body = read(name, at,
                    whole + "[if @Bool.0 then { 0 } else { 1 }]")
    else:
        body = read(name, at, whole)
    if asked:
        body = f"let @{binder} = {met};\n  {body}"
    return finished(
        declared(name, at, one, two)
        + "".join(fn(f"fn {called}(@Unit -> @H<{ARGUMENTS[arg][0]}>)",
                     built(HOLDERS[name], arg))
                  for called, arg in (("one", one), ("two", two)))
        + PICK + fn("fn arm(@Bool -> @Int)", body, vis="public"))


def sound(name: str, one: str, two: str, form: str, at: str,
          asked: bool) -> bool:
    if name == "no_field" and not asked and form != "tuple":
        # The read names no argument, so the two need only one type.
        return as_a_value(one, two) or as_a_value(two, one)
    return all(verdict(HOLDERS[name].kind, arm, at) == "fits"
               for arm in (one, two))


def left(name: str, one: str, two: str, form: str, asked: bool) -> str | None:
    """The code a sound program is refused with still, where a type would
    have to be chosen that neither arm's own type decides (#1952).

    A generic call's instance is chosen from its arguments, whatever its
    result is used at (spec §5.9), and the two have no one type: one gives
    the variable a `Never` where the other gives a type with a value
    (E205), or the data type holds a value of its argument beside a
    function that takes one, so that neither `H<Int>` nor `H<Nat>` holds
    both without a narrowing (E190).  Of the second kind, the same holds
    of the other joins where no type is asked for."""
    if one == two or form == "tuple":
        return None
    if form == "generic" and "never" in f"{one} {two}":
        return None if HOLDERS[name].kind == "both" else "E205"
    if (HOLDERS[name].kind == "taken" and {one, two} & {"int"}
            and (form == "generic" or not asked)):
        return "E190"
    return None

CELLS = [
    pytest.param(name, one, two, form, at, asked,
                 id=f"{name}-{one}-{two}-{form}-at-{at}-"
                    + ("asked" if asked else "used"))
    for name in HOLDERS for one, two in PAIRS for form in FORMS
    for at in dict.fromkeys((one, two)) for asked in (True, False)]


@pytest.mark.parametrize(
    ("name", "one", "two", "form", "at", "asked"), CELLS)
def test_two_instances_meet(
    name: str, one: str, two: str, form: str, at: str, asked: bool,
) -> None:
    source = program(name, one, two, form, at, asked)
    found = codes(source)
    if not sound(name, one, two, form, at, asked):
        assert found, source
        return
    refused = left(name, one, two, form, asked)
    if refused is not None:
        assert found == [refused], (found, source)
        return
    assert found == [], (found, source)
    holder = HOLDERS[name]
    compiled = pipeline.compile(source)
    for flag, arm in ((1, one), (0, two)):
        ran = pipeline.run(compiled, fn="arm", args=[flag])
        if ran.trap is not None:
            reached = f"{at} {f'{one} {two}' if form in BOTH_RUN else arm}"
            assert "never" in reached, (ran.trap, source)
            assert ran.trap.kind == "index_out_of_bounds", (ran.trap, source)
            continue
        gives = holder.gives or (
            5 if arm == "never" and holder.built_empty else AS_INT.get(arm))
        assert ran.value == gives, source


def test_the_matrix_holds_every_answer() -> None:
    """Sound cells accepted, sound cells refused under each code, and
    unsound ones."""
    seen = set()
    for cell in CELLS:
        name, one, two, form, at, asked = cell.values
        seen.add(left(name, one, two, form, asked) or "accepted"
                 if sound(name, one, two, form, at, asked) else "unsound")
    assert seen == {"accepted", "E190", "E205", "unsound"}


# --- The reported instances -------------------------------------------------

SINKS = """\
type NF = fn(Nat -> Int) effects(pure);

private data Sink<T> { Sink(fn(T -> Int) effects(pure)) }

""" + fn("fn si(@Unit -> @Sink<Int>)",
         "Sink(fn(@Int -> @Int) effects(pure) { @Int.0 })") + fn(
         "fn sn(@Unit -> @Sink<Nat>)",
         "Sink(fn(@Nat -> @Int) effects(pure) { @Nat.0 + 1 })") + fn(
         "fn use(@Sink<Nat> -> @Int)",
         "match @Sink<Nat>.0 { Sink(@NF) -> apply_fn(@NF.0, 3) }")


def _given(source: str) -> list[int | None]:
    assert codes(source) == [], source
    assert pipeline.verify(source, reconcile=True).ok, source
    compiled = pipeline.compile(source)
    return [pipeline.run(compiled, fn="arm", args=[flag]).value
            for flag in (1, 0)]


def test_repro_two_sinks_join_at_what_both_accept() -> None:
    """Each arm alone was accepted as a `Sink<Nat>`, and the two together
    were refused, at a join of `Sink<Int>`."""
    for one, two, given in (("si", "sn", [3, 4]), ("sn", "si", [4, 3])):
        met = f"if @Bool.0 then {{ {one}(()) }} else {{ {two}(()) }}"
        for body in (f"let @Sink<Nat> = {met};\n  use(@Sink<Nat>.0)",
                     f"use({met})"):
            assert _given(SINKS + fn("fn arm(@Bool -> @Int)", body,
                                     vis="public")) == given


def test_repro_a_parameter_of_a_parameter_holds_a_value_again() -> None:
    """`Feed<Nat>` was refused at `Feed<Int>`: its argument was compared as
    a `Sink`'s, and what the field accepts is a `Sink`."""
    source = SINKS + """\
type SF = fn(Sink<Int> -> Int) effects(pure);

private data Feed<T> { Feed(fn(Sink<T> -> Int) effects(pure)) }

""" + fn("fn arm(@Bool -> @Int)",
         "let @Feed<Nat> = Feed(fn(@Sink<Nat> -> @Int) effects(pure) { "
         "use(@Sink<Nat>.0) });\n  let @Feed<Int> = @Feed<Nat>.0;\n"
         "  match @Feed<Int>.0 { Feed(@SF) -> apply_fn(@SF.0, si(())) }",
         vis="public")
    assert _given(source) == [3, 3]


#: A value of its argument beside a function that takes one: no type of the
#: two holds both.
TAKEN = """\
type NF = fn(Nat -> Int) effects(pure);

private data H<T> { H(T, fn(T -> Int) effects(pure)) }

""" + fn("fn hi(@Unit -> @H<Int>)",
         "H(VALUE, fn(@Int -> @Int) effects(pure) { @Int.0 })") + fn(
         "fn hn(@Unit -> @H<Nat>)",
         "H(4, fn(@Nat -> @Int) effects(pure) { @Nat.0 })") + fn(
         "fn use(@H<Nat> -> @Int)",
         "match @H<Nat>.0 { H(@Nat, @NF) -> apply_fn(@NF.0, @Nat.0) }")
EITHER = "if @Bool.0 then { hi(()) } else { hn(()) }"


def test_repro_an_arm_is_judged_against_the_type_asked_for() -> None:
    """The narrowing of the `H<Int>` stays owed where the value binds, and
    is checked there."""
    source = TAKEN + fn("fn arm(@Bool -> @Int)", f"use({EITHER})",
                        vis="public")
    assert _given(source.replace("VALUE", "5")) == [5, 4]
    below = source.replace("VALUE", "0 - 5")
    checked = pipeline.verify(below, reconcile=True)
    assert checked.ok
    assert "tier3" in {o.status for o in checked.result.obligations}
    trapped = pipeline.run(below, fn="arm", args=[1])
    assert trapped.trap is not None


def test_an_argument_a_generic_reads_is_asked_for_no_type() -> None:
    """The instance is `Int` by the other argument, so `app` would hand the
    `H<Nat>`'s function a negative number, whatever its result binds at."""
    source = "type On<T> = fn(T -> Int) effects(pure);\n" + TAKEN.replace(
        "VALUE", "5") + fn(
        "forall<X> fn app(@H<X>, @X -> @H<X>)",
        "match @H<X>.0 { H(_, @On<X>) -> if apply_fn(@On<X>.0, @X.0) > 0 "
        "then { @H<X>.0 } else { @H<X>.0 } }") + fn(
        "fn below(@Unit -> @Int)", "0 - 5") + fn(
        "fn arm(@Bool -> @Int)",
        f"let @H<Nat> = app({EITHER}, below(()));\n  1", vis="public")
    assert codes(source) == ["E190"], source


def _joined(declared: str, one: str, two: str, at: str) -> list[str]:
    """What a join of a value of each type gives, bound at *at*."""
    return codes(declared + f"type One = {one};\ntype Two = {two};\n"
                 f"type At = {at};\n\n" + fn(
                     "fn f(@Bool, @One, @Two -> @Int)",
                     "let @At = if @Bool.0 then { @One.0 } else { @Two.0 };"
                     "\n  1"))


@pytest.mark.parametrize(("shape", "at"), [
    ("{T}", "Result<Int, String>"),
    ("fn({T} -> Int) effects(pure)", "Result<Never, Never>"),
    ("fn(fn({T} -> Int) effects(pure) -> Int) effects(pure)",
     "Result<Int, String>"),
    ("fn(fn(Int -> {T}) effects(pure) -> Int) effects(pure)",
     "Result<Never, Never>"),
    ("Sink<{T}>", "Result<Never, Never>"),
    ("Feed<{T}>", "Result<Int, String>"),
    ("fn(Sink<{T}> -> Int) effects(pure)", "Result<Int, String>"),
])
def test_each_turn_of_a_join_is_taken(shape: str, at: str) -> None:
    """Neither type holds the other, so what the join gives is seen in what
    it binds at: both parts where the position holds a value, and neither
    where it accepts one, a turn at each function's parameter and at each
    argument a data type holds as one."""
    declared = ("private data Sink<T> { Sink(fn(T -> Int) effects(pure)) }\n"
                "private data Feed<T> { Feed(fn(Sink<T> -> Int) "
                "effects(pure)) }\n")
    one, two, wanted = (shape.replace("{T}", t) for t in (
        "Result<Int, Never>", "Result<Never, String>", at))
    assert _joined(declared, one, two, wanted) == []
    other = {"Result<Int, String>": "Result<Never, Never>",
             "Result<Never, Never>": "Result<Int, String>"}[at]
    assert _joined(declared, one, two, shape.replace("{T}", other)) != []


@pytest.mark.parametrize(("one", "two"), [("Int", "Nat"), ("Nat", "Int")])
@pytest.mark.parametrize("field", [
    "{ @Act<T> | true }", "{ @Array<Act<T>> | true }",
    "Array<{ @Act<T> | true }>",
    "fn(fn(Int -> T) effects(pure) -> Int) effects(pure)"])
def test_repro_each_field_that_takes_the_argument_turns_a_join(
        field: str, one: str, two: str) -> None:
    """Both are an `H<Nat>`: a function held in a refinement takes the
    argument as one held bare does, and so does one that takes a function
    of that result."""
    declared = ("type Act<T> = fn(T -> Int) effects(pure);\n"
                f"private data H<T> {{ H({field}) }}\n")
    source = declared + "\n" + fn(
        f"fn f(@Bool, @H<{one}>, @H<{two}> -> @Int)",
        f"match if @Bool.0 then {{ @H<{one}>.0 }} else {{ @H<{two}>.0 }} "
        "{ H(_) -> 3 }")
    assert codes(source) == [], source


@pytest.mark.parametrize("held", ["Option<{T}>", "Sink<{T}>", "Feed<{T}>"])
def test_two_functions_that_take_a_data_type_have_a_join(held: str) -> None:
    """The join takes what both take: an `Option<Nat>`, a `Sink<Int>`, a
    `Feed<Nat>`, by which way each holds its argument."""
    declared = ("private data Sink<T> { Sink(fn(T -> Int) effects(pure)) }\n"
                "private data Feed<T> { Feed(fn(Sink<T> -> Int) "
                "effects(pure)) }\n" + "".join(
                    f"type Of{t} = fn({held.replace('{T}', t)} -> Int) "
                    "effects(pure);\n" for t in ("Int", "Nat"))) + "\n"
    for one, two in (("Int", "Nat"), ("Nat", "Int")):
        source = declared + fn(
            f"fn f(@Bool, @Of{one}, @Of{two} -> @Int)",
            f"match if @Bool.0 then {{ @Of{one}.0 }} else {{ @Of{two}.0 }} "
            "{ _ -> 3 }")
        assert codes(source) == [], source


def test_an_unknown_type_asked_for_accepts_no_arm() -> None:
    """`Nope` has its own error, and the arms' is said beside it: a type
    nothing declares is no reason to take two that have none together."""
    source = "private data H<T> { H(T, fn(T -> Int) effects(pure)) }\n\n" + fn(
        "fn f(@Bool, @H<Int>, @H<Nat> -> @Int)",
        "let @H<Nope> = if @Bool.0 then { @H<Int>.0 } else { @H<Nat>.0 };\n"
        "  1")
    assert codes(source) == ["E136", "E190"], source


def test_repro_each_form_judges_its_arms_against_the_type_asked_for() -> None:
    """Neither an `H<Int>` nor an `H<Nat>` holds both, and the type written
    for the form does, whichever arm comes first."""
    forms = {
        "if @Bool.0 then { FIRST } else { SECOND }",
        "match @Bool.0 { true -> FIRST, false -> SECOND }",
        "handle[Exn<Int>] { throw(@Int) -> { FIRST } } in { "
        "if @Bool.0 then { throw(1) } else { SECOND } }"}
    for form in sorted(forms):
        for first, second in (("hi", "hn"), ("hn", "hi")):
            met = form.replace("FIRST", f"{first}(())").replace(
                "SECOND", f"{second}(())")
            source = TAKEN.replace("VALUE", "5") + fn(
                "fn arm(@Bool -> @Int)",
                f"let @H<Nat> = {met};\n  use(@H<Nat>.0)", vis="public")
            assert codes(source) == [], source
            assert codes(source.replace("let @H<Nat>", "let @H<Int>")) != []


def test_repro_a_parameter_is_held_through_types_declared_in_any_order(
) -> None:
    chain = ["private data A<T> { A(fn(T -> Int) effects(pure)) }\n",
             "private data B<T> { B(A<T>) }\n",
             "private data H<T> { H(B<T>) }\n"]
    for order in (chain, chain[::-1], [chain[1], chain[2], chain[0]]):
        source = "".join(order) + "\n" + fn(
            "fn f(@Bool, @H<Int>, @H<Nat> -> @Int)",
            "match if @Bool.0 then { @H<Int>.0 } else { @H<Nat>.0 } "
            "{ H(_) -> 3 }")
        assert codes(source) == [], source


def test_a_parameter_a_later_constructor_holds_is_held() -> None:
    """The first constructor of each holds nothing.  A parameter taken for
    one no field holds would be compared bare as well, and an `Int` is no
    `Never`."""
    source = ("private data H<T> { Z, H(fn(T -> Int) effects(pure)) }\n\n"
              + fn("fn use(@H<Never> -> @Int)", "1")
              + fn("fn main(@H<Int> -> @Int)", "use(@H<Int>.0)",
                   vis="public"))
    assert codes(source) == [], source


@pytest.mark.parametrize(("one", "two"), [("Int", "Nat"), ("Nat", "Int")])
@pytest.mark.parametrize("fields", [
    "fn(A -> Int) effects(pure), B", "B, fn(A -> Int) effects(pure)"])
def test_each_argument_turns_a_join_by_itself(
        fields: str, one: str, two: str) -> None:
    """A type that accepts one argument and holds the other: the join is a
    `D<Nat, Int>`, whichever arm is first."""
    source = f"private data D<A, B> {{ D({fields}) }}\n\n" + fn(
        f"fn f(@Bool, @D<{one}, Int>, @D<{two}, Int> -> @Int)",
        f"match if @Bool.0 then {{ @D<{one}, Int>.0 }} else "
        f"{{ @D<{two}, Int>.0 }} {{ D(_, _) -> 3 }}")
    assert codes(source) == [], source
