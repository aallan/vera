"""The class instrument for #2158: no refutation rests on a term the verifier
states nothing about.

A refutation names a value, so the value has to be one a run can produce.  A
constant the verifier states nothing of can take any value in a model, and two
kinds of it were let stand in a refutation: the result of a built-in that takes
no argument, which was given a term by the path for a call of a user's
function, and a `Byte`, whose range no proof is told (spec §6.4.2).

The first half is the rule: over every registered built-in, a call of it is
never given a term by that path, and a built-in that is a constant is the same
constant in the solver and in the compiled code.

The second is the class.  `SUBJECTS` is each built-in that takes no argument
and each primitive type, with one claim about it that holds on every run and
one that fails, and `POSITIONS` is where the claim is made.  The claim that
holds is never refuted, and its program runs.  The claim that fails is never
proved, and its program traps.

A `Byte` has a third part, `BYTES` by `BYTE_CLAIMS`: a refutation stands
exactly where a number the type holds makes the claim fail, and names one.
That is 0 .. 255, and for a refined `Byte` what its predicate leaves of it.

The last is a differential, `REFINED`: a value of a refined type is read at
each position that can hold one.  Where the verifier states the predicate, a
run that brings a value outside it traps.
"""
from __future__ import annotations

import math
import struct
from dataclasses import dataclass

import pytest

from tests import pipeline
from tests.test_builtin_registry import every_builtin_source
from vera.builtins import (
    BUILTINS, Binding, Inline, constant_value, listed_builtins)
from vera.obligations.session import VerificationSession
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
    program = fn("f(@Byte -> @Int)",
                 "if byte_to_int(@Byte.0) > 9 then { byte_to_int(@Byte.0) } "
                 "else { 10 }", ensures="@Int.result > 9")
    assert rows(program, "ensures") == PROVED


def test_repro_2158_a_clause_over_a_byte_is_read_whole() -> None:
    """A `requires` over a `Byte` is a fact, not a clause left to the run,
    and the division under it is proved."""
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
                              ("(255 - byte_to_int(@Byte.0))", {"violated"}),
                              ("(byte_to_int(@Byte.0) + 1)", {"verified"}),
                              ("(256 - byte_to_int(@Byte.0))", {"verified"})):
        verified = pipeline.verify(
            declared.format(f"1000 / {divisor}") + use)
        assert verified.ran, verified.checked.errors
        assert {o.status for o in verified.obligations
                if o.kind == "div_zero"} == statuses, divisor


# =====================================================================
# Which refutation over a `Byte` stands
# =====================================================================


def refutations(program: str, kind: str) -> list[dict[str, str]]:
    """The counterexample of each refuted row of *kind* in `f`."""
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    return [o.counterexample or {} for o in verified.obligations
            if (o.kind, o.fn_name, o.status) == (kind, "f", "violated")]


def test_repro_2158_a_false_claim_about_a_byte_is_refuted() -> None:
    program = fn("f(@Byte -> @Int)", "byte_to_int(@Byte.0)",
                 ensures="@Int.result <= 100")
    (at,) = refutations(program, "ensures")
    assert 100 < int(at["@Byte.0"]) <= 255


def test_repro_2158_a_division_by_a_byte_is_refuted_at_zero() -> None:
    program = fn("f(@Byte -> @Int)", "100 / byte_to_int(@Byte.0)")
    (at,) = refutations(program, "div_zero")
    assert at["@Byte.0"] == "0"


def test_repro_2158_a_fault_under_a_branch_on_a_byte_is_refuted() -> None:
    """The branch is one a `Byte` enters.  The second is one none does, so
    the same fault under it is no error."""
    for bound, entered in (("5", True), ("254", True), ("255", False)):
        program = fn("f(@Byte, @Int -> @Int)",
                     f"if byte_to_int(@Byte.0) > {bound} then "
                     "{ 1 / @Int.0 } else { 0 }")
        found = refutations(program, "div_zero")
        if not entered:
            assert not found
            assert [s for s, _ in rows(program, "div_zero")] == ["tier3"]
            continue
        (at,) = found
        assert int(bound) < int(at["@Byte.0"]) <= 255
        assert at["@Int.0"] == "0"


def test_repro_2158_two_bytes_are_not_one() -> None:
    program = fn("f(@Byte, @Byte -> @Bool)", "@Byte.0 == @Byte.1",
                 ensures="@Bool.result")
    (at,) = refutations(program, "ensures")
    first, second = int(at["@Byte.0"]), int(at["@Byte.1"])
    assert first != second
    assert {first, second} <= set(range(256))


def test_repro_2158_every_byte_of_a_claim_is_held_to_its_range() -> None:
    """Two at the top of the range reach 510, and nothing reaches 511."""
    total = "byte_to_int(@Byte.0) + byte_to_int(@Byte.1)"
    for most, refuted_at in (("509", ["510"]), ("510", [])):
        program = fn("f(@Byte, @Byte -> @Int)", total,
                     ensures=f"@Int.result <= {most}")
        assert [at["@result"] for at in refutations(program, "ensures")
                ] == refuted_at
        assert "verified" not in {s for s, _ in rows(program, "ensures")}


def test_repro_2158_a_fact_that_carries_a_bytes_range_to_another_value(
) -> None:
    """The claim names no `Byte`.  A fact holds an `Int` to one, so 255 is
    the most the `Int` can be wherever the claim is reached.  In the second
    and the third the verifier has no term for the `Byte` itself, only for
    the number `byte_to_int` gives.  That number is a stand-in, and a
    refutation may need it in a range but not at one value (spec §6.4.2), so
    those two are refuted at 100 and not asked at 254."""
    linked = "assert(byte_to_int({}) >= @Int.0); @Int.0"
    generic = ("private forall<T> fn pick(@T -> @T)\n  requires(true)\n"
               "  ensures(true)\n  effects(pure)\n{\n  @T.0\n}\n\n")
    parameter = fn("f(@Byte, @Int -> @Int)", linked.format("@Byte.0"),
                   ensures="@Int.result <= 255")
    instance = generic + fn("f(@Byte, @Int -> @Int)",
                            linked.format("pick(@Byte.0)"),
                            ensures="@Int.result <= 255")
    element = fn("f(@Array<Byte>, @Int -> @Int)",
                 linked.format("@Array<Byte>.0[0]"),
                 requires="array_length(@Array<Byte>.0) > 0",
                 ensures="@Int.result <= 255")
    for program, most in ((parameter, 254), (instance, 100), (element, 100)):
        assert rows(program, "ensures") == AT_RUN_TIME, program
        (at,) = refutations(
            program.replace("<= 255", f"<= {most}"), "ensures")
        assert most < int(at["@Int.0"]) <= 255


# =====================================================================
# A refined `Byte`
# =====================================================================

DIGIT = "type Digit = { @Byte | byte_to_int(@Byte.0) < 10 };\n\n"


def test_repro_2158_a_true_claim_about_a_refined_byte() -> None:
    """However the predicate is written, and through a `let`."""
    literal = "type Digit = { @Byte | @Byte.0 < 10 };\n\n"
    for declared in (DIGIT, literal):
        for body in ("byte_to_int(@Digit.0)",
                     "let @Byte = @Digit.0; byte_to_int(@Byte.0)"):
            program = declared + fn("f(@Digit -> @Int)", body,
                                    ensures="@Int.result < 10")
            assert rows(program, "ensures") == AT_RUN_TIME, program


def test_repro_2158_a_false_claim_about_a_refined_byte() -> None:
    """The counterexample is a value the type holds."""
    program = DIGIT + fn("f(@Digit -> @Int)", "byte_to_int(@Digit.0)",
                         ensures="@Int.result < 5")
    (at,) = refutations(program, "ensures")
    assert 5 <= int(at["@Digit.0"]) < 10


def test_repro_2158_a_refined_byte_a_function_returns() -> None:
    declared = DIGIT + fn("g(@Digit -> @Digit)", "@Digit.0")
    for most, status in (("10", AT_RUN_TIME), ("5", REFUTED)):
        program = declared + fn(
            "f(@Digit -> @Int)", "byte_to_int(g(@Digit.0))",
            ensures=f"@Int.result < {most}")
        assert rows(program, "ensures") == status, most


def test_repro_2158_a_refined_byte_only_a_premise_reads() -> None:
    """The claim names no `Byte`: a `requires`, or a branch, holds an `Int`
    to one."""
    link = "@Int.0 <= byte_to_int(@Digit.0)"
    for requires, body in (
            (link, "@Int.0"),
            ("true", f"if {link} then {{ @Int.0 }} else {{ 0 }}")):
        program = DIGIT + fn("f(@Digit, @Int -> @Int)", body,
                             requires=requires, ensures="@Int.result < 10")
        assert rows(program, "ensures") == AT_RUN_TIME, body


def test_repro_2158_an_operation_and_a_call_over_a_refined_byte() -> None:
    """Dividing by zero, and breaking a precondition, need a 10."""
    divides = DIGIT + fn("f(@Digit -> @Int)",
                         "1 / (10 - byte_to_int(@Digit.0))")
    assert [s for s, _ in rows(divides, "div_zero")] == ["tier3"]
    needs = DIGIT + fn("g(@Int -> @Int)", "@Int.0", requires="@Int.0 < 10")
    calls = needs + fn("f(@Digit -> @Int)", "g(byte_to_int(@Digit.0))")
    assert rows(calls, "call_pre") == [("tier3", "E532")]


def test_repro_2158_a_refinement_over_a_refined_byte() -> None:
    """No check stands for a refinement over a refinement, so a refutation is
    held to the `Byte`'s range alone (`test_held_predicates_2158.py`)."""
    declared = DIGIT + "type Low = { @Digit | byte_to_int(@Digit.0) < 5 };\n\n"
    for most, status in (("256", AT_RUN_TIME), ("5", REFUTED)):
        program = declared + fn(
            "f(@Low -> @Int)", "byte_to_int(@Low.0)",
            ensures=f"@Int.result < {most}")
        assert rows(program, "ensures") == status, most


def test_repro_2158_a_refined_byte_passed_on_is_the_arguments_own() -> None:
    """A call states nothing of an argument from the type of the callee's
    parameter: `g` runs on one branch, and the claim is about a `Byte`."""
    program = DIGIT + fn("g(@Digit -> @Int)", "1") + fn(
        "f(@Byte, @Bool -> @Int)",
        "let @Int = if @Bool.0 then { g(@Byte.0) } else { 0 }; "
        "byte_to_int(@Byte.0)", ensures="@Int.result < 10")
    (at,) = refutations(program, "ensures")
    assert 10 <= int(at["@Byte.0"]) <= 255


def test_repro_2158_a_predicate_that_calls_a_function() -> None:
    """The verifier reads the predicate once, though the call in it has the
    refined value as its argument.  What the call says of that argument is
    told to no proof: `g`'s `ensures` is checked at run time, so a proof that
    used it would rest on the range."""
    declared = fn("g(@Byte -> @Bool)", "true",
                  ensures="byte_to_int(@Byte.0) <= 255") + (
        "type Held = { @Byte | g(@Byte.0) };\n\n")
    alone = declared + fn("f(@Held -> @Int)", "byte_to_int(@Held.0)",
                          ensures="@Int.result <= 255")
    assert rows(alone, "ensures") == AT_RUN_TIME
    again = declared + fn("f(@Held -> @Bool)", "g(@Held.0)")
    assert not pipeline.verify(again).errors


# =====================================================================
# What the range decides beside the goal it was asked for
# =====================================================================


def test_repro_2158_a_call_no_byte_reaches() -> None:
    """The first condition is false by value, so the call is never reached
    and its precondition is proved.  Neither of the others is: only a `Byte`
    over 300 reaches the call, or one beside a string nothing states, and no
    proof is told that there is none."""
    small = fn("small(@Int -> @Int)", "@Int.0", requires="@Int.0 <= 255")
    over = "byte_to_int(@Byte.0) > 300"
    for takes, condition, status in (
            ("@Byte", f'string_length(string_lower("abc")) > 5 && {over}',
             PROVED),
            ("@Byte", over, [("tier3", "E532")]),
            ("@Byte, @String",
             f"string_length(string_lower(@String.0)) > 5 && {over}",
             [("tier3", "E532")])):
        program = small + fn(
            f"f({takes} -> @Int)",
            f"if {condition} then {{ small(byte_to_int(@Byte.0)) }} "
            "else { 0 }")
        assert rows(program, "call_pre") == status, condition


def test_repro_2158_a_byte_compared_as_a_byte() -> None:
    """No `byte_to_int` reads it: the term is held because its type is
    `Byte`, or a refinement of one whose predicate does not read it."""
    for declares, name in (("", "Byte"),
                           ("type Any = { @Byte | true };\n\n", "Any")):
        for order, status in (("<=", AT_RUN_TIME), ("<", REFUTED)):
            program = declares + fn(
                f"f(@{name} -> @Bool)",
                f"let @Array<Byte> = [255]; let @Byte = 255; "
                f"@{name}.{int(name == 'Byte')} {order} @Byte.0",
                ensures="@Bool.result")
            assert rows(program, "ensures") == status, (name, order)


def test_repro_2158_each_function_of_a_warm_session_asks_the_range() -> None:
    """The second function's `Byte` has the first's name."""
    program = "".join(
        fn(f"{name}(@Byte -> @Int)", "byte_to_int(@Byte.0)",
           ensures="@Int.result <= 255") for name in ("a", "b", "c"))
    result = VerificationSession().verify_source(program)
    assert [(o.fn_name, o.status) for o in result.obligations
            if o.kind == "ensures"] == [
                ("a", "tier3"), ("b", "tier3"), ("c", "tier3")]


def test_repro_2158_a_reset_context_forgets_the_ranges() -> None:
    """Each is a function's own: a range kept would be asked of the next
    function's terms, and an id kept would leave one unasked."""
    smt = SmtContext()
    smt._unstated.append(smt.declare_bool("entered"))
    smt._byte_ids.add(1)
    smt.reset()
    assert (smt._unstated, smt._byte_ids) == ([], set())


def test_repro_2158_the_one_value_a_stand_in_can_take_is_a_choice() -> None:
    """The verifier has no term for what `pick` returns, only for its
    number.  At 255 alone does it refute the claim, so the refutation rests
    on it.  Outside the range 256 would do as well, and the stand-in would
    look free."""
    program = ("private forall<T> fn pick(@T -> @T)\n  requires(true)\n"
               "  ensures(true)\n  effects(pure)\n{\n  @T.0\n}\n\n") + fn(
        "f(@Byte, @Int -> @Int)",
        "assert(byte_to_int(pick(@Byte.0)) >= @Int.0); @Int.0",
        ensures="@Int.result <= 254")
    assert rows(program, "ensures") == AT_RUN_TIME


def test_repro_2158_a_remainder_beside_a_byte_proves_nothing_of_it() -> None:
    """The remainder is searched for with the range held, and finds no
    model.  That is no proof, since the range is no premise of one."""
    remainder = "@Float64.0 % 3.0 == 2.0"
    for claim, status in ((remainder, PROVED), (
            f"byte_to_int(@Byte.0) <= 255 && {remainder}", AT_RUN_TIME)):
        program = fn("f(@Byte, @Float64 -> @Bool)", claim,
                     requires="@Float64.0 == 5.0", ensures="@Bool.result")
        assert rows(program, "ensures") == status, claim


def test_repro_2158_a_predicate_the_solver_cannot_read() -> None:
    """A refutation rests on no value whose type is not read whole (spec
    §6.4.2), so a claim about one is undecided, for a `Byte` as for an `Int`."""
    for base, number in (("Byte", "byte_to_int({})"), ("Int", "{}")):
        program = (
            f"type D = {{ @{base} | string_length(int_to_string("
            f"{number.format(f'@{base}.0')})) < 2 }};\n\n") + fn(
            "f(@D -> @Int)", number.format("@D.0"), ensures="@Int.result < 5",
            visibility="public ")
        assert rows(program, "ensures") == AT_RUN_TIME, base


def test_repro_2158_an_arguments_guard_keeps_a_modelled_predicate() -> None:
    """What a callee promises holds where its argument met the refinement it
    is declared at.  Without that condition both claims below are proved."""
    program = "type Pos = { @Int | @Int.0 > 0 };\n\n" + fn(
        "g(@Pos -> @Int)", "@Pos.0",
        ensures="@Int.result > 0 && @Int.result == @Pos.0") + fn(
        "f(@Int -> @Int)", "g(@Int.0)", ensures="@Int.result > 0") + fn(
        "h(@Int -> @Int)", "let @Int = g(@Int.0); 1 / @Int.1")
    assert rows(program, "ensures") == REFUTED
    assert rows(program, "div_zero", "h") == [("violated", "E526")]


def test_repro_2158_what_the_user_reads_is_true_of_a_byte() -> None:
    """Each program holds nothing the verifier cannot translate, so a text
    that names only that is false of it."""
    low = "type Low = { @Int | @Int.0 <= 255 };\n\n"
    for program, code, says in (
            (fn("f(@Byte -> @Int)", "byte_to_int(@Byte.0)",
                ensures="@Int.result <= 255"), "E522",
             "or on what a type states that no proof is told"),
            (low + fn("f(@Byte -> @Low)", "byte_to_int(@Byte.0)"), "E506",
             "or over a value outside its type"),
            (fn("g(@Int -> @Int)", "@Int.0", requires="@Int.0 <= 255")
             + fn("f(@Byte -> @Int)", "g(byte_to_int(@Byte.0))"), "E532",
             "or depends on what a type states that no proof is told"),
            ("type D = { @Byte | string_length(int_to_string("
             "byte_to_int(@Byte.0))) < 2 };\n\n"
             + fn("f(@D -> @Int)", "1",
                  requires="byte_to_int(@D.0) != 0"), "E521",
             "or reads a value whose type does")):
        (warning,) = [w for w in pipeline.verify(program).warnings
                      if w.error_code == code]
        assert says in f"{warning.description} {warning.rationale}"


#: A refined `Byte`, and the numbers it holds.
MID = "type Mid = { @Byte | @Byte.0 >= 1 && @Byte.0 <= 200 };\n\n"
MID_HOLDS = range(1, 201)

#: Where a `Byte` comes from: what precedes `f`, what `f` takes, and an
#: expression of the `Byte`.
BYTES: dict[str, tuple[str, str, str]] = {
    "parameter": ("", "@Byte", "@Byte.0"),
    "alias": ("type Octet = Byte;\n\n", "@Octet", "@Octet.0"),
    "field": ("private data Box { Box(Byte) }\n\n", "@Box",
              "match @Box.0 { Box(@Byte) -> @Byte.0 }"),
    "component": ("", "@Tuple<Byte, Int>",
                  "match @Tuple<Byte, Int>.0 { "
                  "Tuple(@Byte, @Int) -> @Byte.0 }"),
    "payload": ("", "@Option<Byte>",
                "match @Option<Byte>.0 { Some(@Byte) -> @Byte.0, "
                "None -> 7 }"),
    "branch": ("", "@Byte, @Bool",
               "if @Bool.0 then { @Byte.0 } else { 7 }"),
    "element": ("", "@Array<Byte>",
                "if array_length(@Array<Byte>.0) > 0 "
                "then { @Array<Byte>.0[0] } else { 7 }"),
    "result": (fn("g(@Int -> @Byte)", "7"), "@Int", "g(@Int.0)"),
    "refined parameter": (MID, "@Mid", "@Mid.0"),
    "twice refined": (MID + "type Inner = { @Mid | @Mid.0 >= 1 };\n\n",
                      "@Inner", "@Inner.0"),
    "refined let": (MID, "@Mid", "let @Mid = @Mid.0; @Mid.0"),
    "refined result": (MID + fn("g(@Mid -> @Mid)", "@Mid.0"), "@Mid",
                       "g(@Mid.0)"),
    "refined branch": (MID, "@Mid, @Bool",
                       "if @Bool.0 then { @Mid.0 } else { 7 }"),
    "refined field": (MID + "private data Box { Box(Mid) }\n\n", "@Box",
                      "match @Box.0 { Box(@Byte) -> @Byte.0 }"),
    "refined component": (MID, "@Tuple<Mid, Int>",
                          "match @Tuple<Mid, Int>.0 { "
                          "Tuple(@Byte, @Int) -> @Byte.0 }"),
    "refined payload": (MID, "@Option<Mid>",
                        "match @Option<Mid>.0 { Some(@Byte) -> @Byte.0, "
                        "None -> 7 }"),
    "refined element": (MID, "@Array<Mid>",
                        "if array_length(@Array<Mid>.0) > 0 "
                        "then { @Array<Mid>.0[0] } else { 7 }"),
}

#: The sources whose `Byte` the verifier has no term for: it reads no `Byte`
#: out of a data value or an array.  Its stand-in is refuted over nothing.
#: "twice refined" is a refinement over a refinement, which no check stands
#: for, so any `Byte` refutes a claim about it.
UNREAD = {source for source in BYTES if source.split()[-1] in (
    "field", "component", "payload", "element")}

#: A claim about the number, and the numbers of 0 .. 255 at which it fails.
#: No number a `Byte` holds makes the undecided ones fail, and only the
#: range says so, which no proof is told.
BYTE_CLAIMS: dict[str, range] = {
    "{} <= 100": range(101, 256),
    "{} <= 254": range(255, 256),
    "{} >= 1": range(0, 1),
    "{} != 255": range(255, 256),
    "{} != 200": range(200, 201),
    "{} < 0": range(0, 256),
    "{} <= 255": range(0),
    "{} >= 0": range(0),
    "{} != 256": range(0),
    "{} != 0 - 1": range(0),
    "{} <= 300": range(0),
}


@pytest.mark.parametrize("claim", BYTE_CLAIMS)
@pytest.mark.parametrize("source", BYTES)
def test_a_refutation_over_a_byte_names_a_byte(
    source: str, claim: str,
) -> None:
    declares, takes, byte = BYTES[source]
    *before, byte = byte.split("; ")
    program = declares + fn(
        f"f({takes} -> @Int)",
        "; ".join([*before, f"let @Byte = {byte}; byte_to_int(@Byte.0)"]),
        ensures=claim.replace("{}", "@Int.result"))
    fails_at = [n for n in BYTE_CLAIMS[claim]
                if not source.startswith("refined") or n in MID_HOLDS]
    if not fails_at or source in UNREAD:
        assert rows(program, "ensures") == AT_RUN_TIME
        return
    (at,) = refutations(program, "ensures")
    assert int(at["@result"]) in fails_at


#: A refined type by its base: the predicate, a value inside it, one outside
#: it, and the number of an expression of the type.  The verifier states the
#: first two and not the third (spec §2.6.4, cause 2).
REFINED: dict[str, tuple[str, str, str, str]] = {
    "Int": ("@Int.0 < 10", "7", "10", "{}"),
    "Nat": ("@Nat.0 < 10", "7", "10", "{}"),
    "Byte": ("byte_to_int(@Byte.0) < 10", "7", "10", "byte_to_int({})"),
}

#: Where a value of the refined type `D` over the base `%` is read: what
#: precedes `f`, what `f` takes, the expression of the value, and what `go`
#: gives it for a value of the base.
READ_AT: dict[str, tuple[str, str, str, str]] = {
    "parameter": ("", "@D", "@D.0", "{}"),
    "result": (fn("g(@% -> @D)", "@%.0"), "@%", "g(@%.0)", "{}"),
    "let": ("", "@D", "let @D = @D.0; @D.0", "{}"),
    "element": ("", "@Array<D>",
                "if array_length(@Array<D>.0) > 0 "
                "then { @Array<D>.0[0] } else { 7 }", "[{}]"),
    "field": ("private data Box { Box(D) }\n\n", "@Box",
              "match @Box.0 { Box(@D) -> @D.0 }", "Box({})"),
    "payload": ("", "@Option<D>",
                "match @Option<D>.0 { Some(@D) -> @D.0, None -> 7 }",
                "Some({})"),
}


@pytest.mark.parametrize("position", READ_AT)
@pytest.mark.parametrize("base", REFINED)
def test_a_predicate_the_verifier_states_is_one_the_run_checks(
    base: str, position: str,
) -> None:
    """The claim is the predicate, of a value read at the position.  Proved,
    it was stated, and then the run that brings a value outside the type
    traps with no claim to stop it.  Not proved, it is checked at run time,
    and it is refuted nowhere."""
    predicate, inside, outside, number = REFINED[base]
    declares, takes, value, given = READ_AT[position]
    *before, value = value.split("; ")

    def program(claim: str, brought: str) -> str:
        text = f"type D = {{ @% | {predicate} }};\n\n" + fn(
            "bring(@Unit -> @%)", brought) + declares + fn(
            f"f({takes} -> @Int)",
            "; ".join([*before,
                       f"let @% = {value}; {number.format('@%.0')}"]),
            ensures=claim)
        text += fn("go(@Unit -> @Int)", f"f({given.format('bring(())')})",
                   visibility="public ")
        return text.replace("%", base)

    found = rows(program("@Int.result < 10", inside), "ensures")
    assert found == (AT_RUN_TIME if base == "Byte" else PROVED)
    assert pipeline.run(program("true", inside), fn="go").value == 7
    assert not pipeline.run(program("true", outside), fn="go").ok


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


def test_repro_2158_a_modelled_built_in_has_no_stand_in(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A call the model has a term for has that term alone.  A stand-in made
    beside it brings its range into every query after it, and with it
    another counterexample."""
    stood_in: list[str] = []
    of_node = SmtContext._stand_in

    def stand_in(self, node, *rest, **how):  # type: ignore[no-untyped-def]
        stood_in.append(getattr(node, "name", ""))
        return of_node(self, node, *rest, **how)

    monkeypatch.setattr(SmtContext, "_stand_in", stand_in)
    program = fn("f(@Int -> @Int)", "min(@Int.0, 10)",
                 ensures="@Int.result <= 10")
    assert rows(program, "ensures") == PROVED
    assert stood_in == []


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


def test_repro_2158_a_constant_that_is_not_finite_has_its_value() -> None:
    for body, claim in (("nan()", "float_is_nan(@Float64.result)"),
                        ("infinity()", "@Float64.result > 1.0"),
                        ("infinity()", "float_is_infinite(@Float64.result)")):
        assert rows(fn("f(@Unit -> @Float64)", body, ensures=claim),
                    "ensures") == PROVED, body


def test_repro_2158_a_constant_and_its_binding_go_together() -> None:
    for binding, constant in ((Binding.CONSTANT, None), (Binding.ARGS, 1.0)):
        with pytest.raises(ValueError, match="go together"):
            Inline("_translate_constant", binding, constant=constant)
    assert constant_value("pi") == math.pi
    assert constant_value("sin") is None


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
