"""The class instrument for #2158: no refutation rests on a term the verifier
states nothing about.

A refutation names a value, so the value has to be one a run can produce.  A
constant the verifier states nothing of can take any value in a model, and two
kinds of it were not registered as a stand-in (spec §6.4.2): the result of a
built-in that takes no argument, which was given a term by the path for a
call of a user's function, and a `Byte`, whose range is not stated.

The first half is the rule: over every registered built-in, a call of it is
never given a term by that path, and a built-in that is a constant is the same
constant in the solver and in the compiled code.

The second is the class.  `SUBJECTS` is each built-in that takes no argument
and each primitive type, with one claim about it that holds on every run and
one that fails, and `POSITIONS` is where the claim is made.  The claim that
holds is never refuted, and its program runs.  The claim that fails is never
proved, and its program traps.
"""
from __future__ import annotations

import math
import struct
from dataclasses import dataclass

import pytest

from tests import pipeline
from tests.test_builtin_registry import every_builtin_source
from vera.builtins import BUILTINS, listed_builtins
from vera.smt import SmtContext
from vera.types import PRIMITIVES

pytestmark = pytest.mark.matrix(decides=[
    "vera/smt.py", "vera/verifier.py", "vera/builtins.py",
    "vera/wasm/calls.py", "vera/wasm/calls_math.py"])


def fn(signature: str, body: str, *, requires: str = "true",
       ensures: str = "true", visibility: str = "private ") -> str:
    return (f"{visibility}fn {signature}\n  requires({requires})\n"
            f"  ensures({ensures})\n  effects(pure)\n{{\n  {body}\n}}\n\n")


def rows(program: str, kind: str, owner: str = "f") -> list[tuple[str, str]]:
    """The (status, code) of every row of *kind* in *owner*, bar the trivial
    ones."""
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    return [(o.status, o.error_code) for o in verified.obligations
            if o.kind == kind and o.fn_name == owner
            and o.expr_text not in ("requires(true)", "ensures(true)", "true")]


PROVED = [("verified", "")]
AT_RUN_TIME = [("tier3", "E522")]
REFUTED = [("violated", "")]


# =====================================================================
# The rows of the issue
# =====================================================================


def test_repro_2158_pi_compared_in_a_body() -> None:
    program = fn("f(@Unit -> @Bool)", "pi() > 3.0", ensures="@Bool.result")
    assert rows(program, "ensures") == PROVED


def test_repro_2158_pi_as_a_result() -> None:
    program = fn("f(@Unit -> @Float64)", "pi()",
                 ensures="@Float64.result > 3.0")
    assert rows(program, "ensures") == PROVED


def test_repro_2158_pi_in_an_ensures() -> None:
    program = fn("f(@Unit -> @Bool)", "true", ensures="pi() > 3.0")
    assert rows(program, "ensures") == PROVED


def test_repro_2158_a_false_claim_about_pi_and_its_opposite() -> None:
    """`pi() < 3.0` was refuted before as well, and so was its opposite, so
    neither refutation said anything about `pi()`."""
    false, true = (
        fn("f(@Unit -> @Bool)", claim, ensures="@Bool.result")
        for claim in ("pi() < 3.0", "pi() >= 3.0"))
    assert rows(false, "ensures") == REFUTED
    assert rows(true, "ensures") == PROVED


def test_repro_2158_e_compared_in_a_body() -> None:
    program = fn("f(@Unit -> @Bool)", "e() > 2.0", ensures="@Bool.result")
    assert rows(program, "ensures") == PROVED


def test_repro_2158_a_built_in_with_an_argument_and_no_model() -> None:
    """The row that was right: a stand-in, by rule now and not because the
    count of its arguments differed."""
    program = fn("f(@Unit -> @Float64)", "sin(1.0)",
                 ensures="@Float64.result <= 1.0")
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_the_upper_bound_of_a_byte() -> None:
    program = fn("f(@Byte -> @Int)", "byte_to_int(@Byte.0)",
                 ensures="@Int.result <= 255")
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_the_lower_bound_of_a_byte() -> None:
    program = fn("f(@Byte -> @Int)", "byte_to_int(@Byte.0)",
                 ensures="@Int.result >= 0")
    assert rows(program, "ensures") == AT_RUN_TIME


# =====================================================================
# Where a `Byte`'s term comes from
# =====================================================================

IN_RANGE = "@Int.result >= 0 && @Int.result <= 255"


def test_repro_2158_a_byte_inside_a_data_value() -> None:
    program = fn("f(@Option<Byte> -> @Int)",
                 "match @Option<Byte>.0 { Some(@Byte) -> "
                 "byte_to_int(@Byte.0), None -> 0 }", ensures=IN_RANGE)
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_a_byte_inside_an_array() -> None:
    program = fn("f(@Array<Byte> -> @Int)", "byte_to_int(@Array<Byte>.0[0])",
                 requires="array_length(@Array<Byte>.0) > 0",
                 ensures=IN_RANGE)
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_a_byte_a_function_returns() -> None:
    program = fn("g(@Int -> @Byte)", "7") + fn(
        "f(@Int -> @Int)", "byte_to_int(g(@Int.0))", ensures=IN_RANGE)
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_a_byte_read_in_a_callees_contract_alone() -> None:
    """The caller names no `Byte`: the value reaches it through the callee's
    `ensures`."""
    program = fn("g(@Byte -> @Int)", "byte_to_int(@Byte.0)",
                 ensures="@Int.result == byte_to_int(@Byte.0)") + fn(
        "f(@Byte -> @Int)", "g(@Byte.0)", ensures=IN_RANGE)
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_an_alias_of_byte() -> None:
    program = "type Octet = Byte;\n\n" + fn(
        "f(@Octet -> @Int)", "byte_to_int(@Octet.0)", ensures=IN_RANGE)
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_a_byte_narrowed_to_a_nat() -> None:
    program = fn("f(@Byte -> @Nat)", "byte_to_int(@Byte.0)")
    assert [status for status, _ in rows(program, "nat_bind")] == ["tier3"]


def test_repro_2158_a_precondition_over_a_byte() -> None:
    program = fn("needs(@Int -> @Int)", "@Int.0",
                 requires="@Int.0 <= 255") + fn(
        "f(@Byte -> @Int)", "needs(byte_to_int(@Byte.0))")
    assert rows(program, "call_pre") == [("tier3", "E532")]


def test_repro_2158_a_known_byte_is_not_unknown() -> None:
    """A literal has a value, on its own, in an array or on both arms of an
    `if`, so a claim about it is proved or refuted."""
    for body in ("byte_to_int(200)", "byte_to_int(@Array<Byte>.0[1])",
                 "let @Byte = if @Bool.0 then { 200 } else { 201 }; "
                 "byte_to_int(@Byte.0)"):
        for claim, status in (("@Int.result > 100", PROVED),
                              ("@Int.result < 100", REFUTED)):
            program = fn("f(@Bool -> @Int)",
                         f"let @Array<Byte> = [1, 200]; {body}", ensures=claim)
            assert rows(program, "ensures") == status, (body, claim)


def test_repro_2158_what_a_byte_is_compared_with_still_proves() -> None:
    """A stand-in is a value no refutation rests on.  A proof may read it."""
    program = fn("f(@Byte -> @Int)",
                 "if byte_to_int(@Byte.0) > 9 then { byte_to_int(@Byte.0) } "
                 "else { 10 }", ensures="@Int.result > 9")
    assert rows(program, "ensures") == PROVED


def test_repro_2158_a_clause_over_a_byte_is_read_whole() -> None:
    """No refutation rests on a `Byte`, and nothing else is withheld over
    one: a `requires` over it is a fact, not a clause left to the run."""
    program = fn("f(@Byte -> @Int)", "100 / byte_to_int(@Byte.0)",
                 requires="byte_to_int(@Byte.0) != 0")
    assert rows(program, "requires") == PROVED
    assert rows(program, "div_zero") == PROVED


def test_repro_2158_a_branch_on_a_byte_that_throws_is_a_fact() -> None:
    program = fn(
        "f(@Byte -> @Int)",
        "if byte_to_int(@Byte.0) == 0 then { throw(0) } else { () }; "
        "100 / byte_to_int(@Byte.0)").replace(
            "effects(pure)", "effects(<Exn<Int>>)")
    assert rows(program, "div_zero") == PROVED


def test_repro_2158_a_predicates_own_binder_has_its_range() -> None:
    """A refinement's predicate is read at its declaration for any `Byte`,
    so what it divides by there is refuted at one."""
    declared = "type Part = {{ @Byte | {} > 0 }};\n\n"
    use = fn("f(@Int -> @Int)", "@Int.0")
    for divisor, statuses in (("byte_to_int(@Byte.0)", {"violated"}),
                              ("(256 - byte_to_int(@Byte.0))", {"verified"})):
        verified = pipeline.verify(
            declared.format(f"1000 / {divisor}") + use)
        assert verified.ran, verified.checked.errors
        assert {o.status for o in verified.obligations
                if o.kind == "div_zero"} == statuses, divisor


# =====================================================================
# Every built-in
# =====================================================================


def test_no_built_in_enters_the_path_for_a_users_function(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """One program calls every built-in there is, and the path is asked of
    none of them.  The registry is the list, so one added later is asked."""
    translated: set[str] = set()
    entered: set[str] = set()
    of_call = SmtContext._translate_call
    of_function = SmtContext._translate_call_with_info

    def call(self, node, env):  # type: ignore[no-untyped-def]
        translated.add(node.name)
        return of_call(self, node, env)

    def function(self, info, name, *rest):  # type: ignore[no-untyped-def]
        entered.add(name)
        return of_function(self, info, name, *rest)

    monkeypatch.setattr(SmtContext, "_translate_call", call)
    monkeypatch.setattr(SmtContext, "_translate_call_with_info", function)
    program = every_builtin_source() + fn("user(@Int -> @Int)", "@Int.0") + fn(
        "calls_it(@Int -> @Int)", "user(@Int.0)")
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    assert set(listed_builtins()) <= translated
    assert entered == {"user"}


def test_a_constant_is_one_value_in_the_solver_and_in_the_run() -> None:
    """The record holds the number, the compiled call returns it, and the
    solver proves the call equal to it and to nothing beside it."""
    constants = {name: spec.lowering.constant
                 for name, spec in BUILTINS.items()
                 if getattr(spec.lowering, "constant", None) is not None}
    assert set(constants) == {"pi", "e", "nan", "infinity"}
    assert (constants["pi"], constants["e"]) == (math.pi, math.e)
    for name, value in constants.items():
        ran = pipeline.run(fn("main(@Unit -> @Float64)", f"{name}()",
                              visibility="public "))
        assert struct.pack("<d", ran.value) == struct.pack("<d", value), name
        if not math.isfinite(value):
            continue
        near = math.nextafter(value, math.inf)
        assert rows(fn("f(@Unit -> @Float64)", f"{name}()",
                       ensures=f"@Float64.result == {value!r}"),
                    "ensures") == PROVED
        assert rows(fn("f(@Unit -> @Float64)", f"{name}()",
                       ensures=f"@Float64.result == {near!r}"),
                    "ensures") == REFUTED


# =====================================================================
# The class
# =====================================================================


@dataclass(frozen=True)
class Subject:
    """A value a claim is made about: its type, the expression, the claim
    that holds of it and the one that fails, each over ``{}``, and for a
    parameter the value the failing claim fails at."""

    type: str
    written: str
    holds: str
    fails: str
    given: str | None = None


def _of_type(name: str, holds: str, fails: str, given: str) -> Subject:
    return Subject(name, f"@{name}.0", holds, fails, given)


NULLARY: dict[str, Subject] = {
    "pi": Subject("Float64", "pi()", "{} > 3.0", "{} < 3.0"),
    "e": Subject("Float64", "e()", "{} > 2.0", "{} < 2.0"),
    "nan": Subject("Float64", "nan()", "float_is_nan({})", "{} > 0.0"),
    "infinity": Subject("Float64", "infinity()", "{} > 1.0", "{} < 1.0"),
    "map_new": Subject("Map<Int, Int>", "map_new()", "map_size({}) == 0",
                       "map_size({}) == 1"),
    "set_new": Subject("Set<Int>", "set_new()", "set_size({}) == 0",
                       "set_size({}) == 1"),
}

OF_A_TYPE: dict[str, Subject] = {
    "Int": _of_type("Int", "{} <= 9223372036854775807", "{} < 5", "5"),
    "Nat": _of_type("Nat", "{} >= 0", "{} < 5", "5"),
    "Bool": _of_type("Bool", "({} || !{})", "{}", "false"),
    "Byte": _of_type("Byte", "(byte_to_int({}) >= 0 && byte_to_int({}) <= 255)",
                     "byte_to_int({}) < 5", "5"),
    "Float64": _of_type("Float64", "({} <= infinity() || float_is_nan({}))",
                        "{} < 5.0", "5.0"),
    "String": _of_type("String", 'string_starts_with({}, "")',
                       'string_starts_with({}, "a")', '"b"'),
}

SUBJECTS: dict[str, Subject] = {**NULLARY, **OF_A_TYPE}


def test_the_subjects_are_every_one_there_is() -> None:
    """A built-in added with no argument, or a primitive type added, is a
    subject.  `Unit` has one value and `Never` none, so neither has a claim
    the solver could choose a value for."""
    assert set(NULLARY) == {
        name for name in listed_builtins() if BUILTINS[name].arity == 0}
    assert set(OF_A_TYPE) == set(PRIMITIVES) - {"Unit", "Never"}


@dataclass(frozen=True)
class Position:
    """Where the claim is made: the row that carries it, in which function."""

    kind: str
    owner: str = "f"


POSITIONS: dict[str, Position] = {
    "body": Position("ensures"),
    "let": Position("ensures"),
    "result": Position("ensures"),
    "ensures": Position("ensures"),
    "requires": Position("call_pre", "go"),
    "argument": Position("call_pre"),
    "refined_return": Position("refine_bind"),
}


def _claim(claim: str, value: str) -> str:
    return claim.replace("{}", value)


def program_of(subject: Subject, claim: str, position: str) -> str:
    given, value, t = subject.given, subject.written, subject.type
    takes = "@Unit" if given is None else f"@{t}"
    declares, returns, body = "", "Bool", "true"
    requires = ensures = "true"
    if position == "body":
        body, ensures = _claim(claim, value), "@Bool.result"
    elif position == "let":
        body = f"let @{t} = {value}; {_claim(claim, f'@{t}.0')}"
        ensures = "@Bool.result"
    elif position == "result":
        returns, body = t, value
        ensures = _claim(claim, f"@{t}.result")
    elif position == "ensures":
        ensures = _claim(claim, value)
    elif position == "requires":
        requires = _claim(claim, value)
    elif position == "argument":
        declares = fn(f"needs(@{t} -> @Bool)", "true",
                      requires=_claim(claim, f"@{t}.0"))
        body = f"needs({value})"
    else:
        assert position == "refined_return"
        declares = f"type Held = {{ @{t} | {_claim(claim, f'@{t}.0')} }};\n\n"
        returns, body = "Held", value
    return declares + fn(
        f"f({takes} -> @{returns})", body, requires=requires, ensures=ensures,
    ) + fn("go(@Unit -> @Bool)",
           f"let @{returns} = f({'()' if given is None else given}); true",
           visibility="public ")


@pytest.mark.parametrize("position", POSITIONS)
@pytest.mark.parametrize("name", SUBJECTS)
def test_a_claim_that_holds_is_never_refuted(name: str, position: str) -> None:
    subject, at = SUBJECTS[name], POSITIONS[position]
    program = program_of(subject, subject.holds, position)
    verified = pipeline.verify(program)
    assert verified.ran and not verified.errors, verified.errors
    assert rows(program, at.kind, at.owner), "the claim has no row"
    assert pipeline.run(program, fn="go").ok


@pytest.mark.parametrize("position", POSITIONS)
@pytest.mark.parametrize("name", SUBJECTS)
def test_a_claim_that_fails_is_never_proved(name: str, position: str) -> None:
    subject, at = SUBJECTS[name], POSITIONS[position]
    program = program_of(subject, subject.fails, position)
    found = rows(program, at.kind, at.owner)
    statuses = {status for status, _ in found}
    assert found and "verified" not in statuses, found
    if name == "String" and position == "result":
        # An `ensures` over a `String` result has no check (E543), so the
        # claim is refuted or it is caught nowhere.
        assert statuses == {"violated"}
        return
    ran = pipeline.run(program, fn="go")
    assert not ran.ok
