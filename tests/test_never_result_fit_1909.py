"""A function value whose result is `Never` fits no function type whose
result has a value (#1909, spec §2.8 rule 5, E193).

`Never` is every type's subtype, and a function type is covariant in its
result, so a `fn(Int -> Never)` used to fit a `fn(Int -> Int)`.  A function
that never returns declares no WebAssembly result, and a call through the
wider type names one, so the program passed `vera check` and `vera verify`
and trapped at the call (or was refused by code generation, at the flows it
knew).  `is_formal_subtype` states the rule, in its function-type arm, and
every flow asks it.

The matrix is the flow (:data:`FLOWS`, each place a function value meets a
function type) x the function value's result (:data:`VALUES`) x the result
the position states (:data:`EXPECTED`).  The verdict is :func:`verdict`'s,
computed from the two results alone, and an accepted program is run: it
gives the value computed here, or stops where the closure's body stops, and
never at an indirect call.  A second table (:data:`BUILTINS`) is every
built-in that takes a function, held to the registry.
"""
from __future__ import annotations

from dataclasses import dataclass

import pytest

from tests import pipeline
from vera.environment import TypeEnv
from vera.types import FunctionType, base_type

pytestmark = pytest.mark.matrix(decides=[
    "vera/types.py", "vera/checker/core.py", "vera/checker/control.py",
    "vera/checker/calls.py", "vera/checker/expressions.py"])


def fn(signature: str, body: str, effects: str = "pure",
       vis: str = "private") -> str:
    return (f"{vis} {signature}\n  requires(true)\n  ensures(true)\n"
            f"  effects({effects})\n{{\n  {body}\n}}\n\n")


#: An index no `Array<Never>` has: an expression of type `Never`.
NOTHING = fn("fn nothing(@Unit -> @Array<Never>)", "[]")
STOPS = "nothing(())[@Int.0]"

#: The function value's result, and a closure that declares it.
VALUES: dict[str, tuple[str, str]] = {
    "never": ("Never", STOPS),
    "refined_never": ("NoN", STOPS),
    "future_never": ("Future<Never>", f"async({STOPS})"),
    "int": ("Int", "@Int.0 + 40"),
    "refined": ("Pos", "43"),
    "variable": ("T", "@T.0"),
}

#: The result the position's function type states.
EXPECTED = {"never": "Never", "int": "Int", "unit": "Unit", "variable": "T",
            "future": "Future<Int>"}


def verdict(value: str, expected: str) -> str:
    """`fits`, `E193` or `other` (refused, by another rule)."""
    if expected == "never":
        return ("fits" if value in ("never", "refined_never")
                else "other")
    if value in ("never", "refined_never"):
        return "E193"
    if value == "future_never":
        return "E193" if expected == "future" else "other"
    if expected == "int":
        return "fits" if value in ("int", "refined") else "other"
    if expected == "variable":
        return "fits" if value == "variable" else "other"
    return "other"


#: The flows in which two closures meet, the cell's and one of the expected
#: type, and the code a join that holds no one type for the two refuses with
#: where E193 does not: at the later value, where the earlier is the `Never`.
JOINS = {"branch": "E193", "arm": "E193", "join_of_branches": "E193",
         "join_of_arms": "E193", "element": "E162", "generic_join": "E202"}


#: What an applied `F` gives, as the generic `at`'s own result.
APPLY = "apply_fn(@{F}.0, 3)"


@dataclass(frozen=True)
class Flow:
    """A body of result `{R}` that applies `{V}` at the function type
    `{F}`, `{E}` standing where no value is reached."""

    body: str
    declarations: str = ""


def container(written: str, built: str, match: str) -> dict[str, Flow]:
    """A value built where the position's type is expected, and one built
    at the closure's own type and read from its slot."""
    at_f = written.replace("{X}", "{F}")
    at_s = written.replace("{X}", "{S}")
    read = match.replace("{X}", f"@{at_f}.0")
    return {
        "built": Flow(f"let @{at_f} = {built};\n  {read}"),
        "held": Flow(f"let @{at_s} = {built};\n  "
                     f"let @{at_f} = @{at_s}.0;\n  {read}"),
    }


_ARMS = "{ Some(@{F}) -> " + APPLY + ", None -> {E} }"
FLOWS: dict[str, Flow] = {
    "let": Flow("let @{F} = {V};\n  " + APPLY),
    "let_from_a_slot": Flow("let @{S} = {V};\n  let @{F} = @{S}.0;\n  "
                            + APPLY),
    "alias_of_the_position": Flow("let @{G} = {V};\n  apply_fn(@{G}.0, 3)"),
    "alias_of_the_value": Flow("let @{H} = {V};\n  let @{F} = @{H}.0;\n  "
                               + APPLY),
    "binder": Flow("match {V} { @{F} -> " + APPLY + " }"),
    "binder_under_a_constructor": Flow("match Some({V}) " + _ARMS),
    "field": Flow("match Box({V}) { Box(@{F}) -> " + APPLY + " }",
                  "private data Box{P} { Box({F}) }\n\n"),
    "argument": Flow("use({V}{XTRA})", fn(
        "{Q}fn use(@{F}{XPAR} -> @{R})", APPLY)),
    "return": Flow("let @{F} = make({ARG});\n  " + APPLY, fn(
        "{Q}fn make(@{PAR} -> @{F})", "{V}")),
    "closure_result": Flow(
        "let @{K} = fn(@Unit -> @{F}) effects(pure) { {V} };\n"
        "  let @{F} = apply_fn(@{K}.0, ());\n  " + APPLY),
    "closure_parameter": Flow(
        "let @{M} = fn(@{F} -> @{R}) effects(pure) { " + APPLY + " };\n"
        "  apply_fn(@{M}.0, {V})"),
    "branch": Flow("let @{F} = if @Bool.0 then { {V} } else { {W} };\n  "
                   + APPLY),
    "arm": Flow("let @{F} = match Some(1) { Some(_) -> {V}, None -> {W} };"
                "\n  " + APPLY),
    "element": Flow("let @{F} = [{V}, {W}][0];\n  " + APPLY),
    "join_of_branches": Flow(
        "match if @Bool.0 then { {V} } else { {W} } { @{F} -> " + APPLY
        + " }"),
    "join_of_arms": Flow(
        "match match Some(1) { Some(_) -> {V}, None -> {W} } { @{F} -> "
        + APPLY + " }"),
    "generic_join": Flow(
        "match second({V}, {W}) { @{F} -> " + APPLY + " }", fn(
            "forall<A> fn second(@A, @A -> @A)", "@A.0")),
    "generic_argument": Flow("gen({V}, {E})", "type Gen<A> = fn(Int -> A) "
                             "effects(pure);\n\n" + fn(
        "forall<A> fn gen(@Gen<A>, @A -> @A)", "apply_fn(@Gen<A>.0, 3)")),
    **{f"{name}_{how}": flow for name, (written, built, match) in {
        "option": ("Option<{X}>", "Some({V})", "match {X} " + _ARMS),
        "result": ("Result<{X}, Bool>", "Ok({V})",
                   "match {X} { Ok(@{F}) -> " + APPLY
                   + ", Err(@Bool) -> {E} }"),
        "tuple": ("Tuple<{X}, Bool>", "Tuple({V}, true)",
                  "match {X} { Tuple(@{F}, @Bool) -> " + APPLY + " }"),
        "array": ("Array<{X}>", "[{V}]",
                  "let @{F} = {X}[0];\n  " + APPLY),
        "map": ("Map<Bool, {X}>", "map_insert(map_new(), true, {V})",
                "match map_get({X}, true) " + _ARMS),
        "declared": ("Cell<{X}>", "Cell({V})",
                     "match {X} { Cell(@{F}) -> " + APPLY + " }"),
        "nested": ("Option<Array<{X}>>", "Some([{V}])",
                   "match {X} { Some(@Array<{F}>) -> "
                   "apply_fn(@Array<{F}>.0[0], 3), None -> {E} }"),
    }.items() for how, flow in container(written, built, match).items()},
}


def program(flow: str, value: str, expected: str) -> str:
    """The cell's program: `at` holds the flow, and `main` prints what it
    gives as an `Int`."""
    where = FLOWS[flow]
    result, body = VALUES[value]
    wanted = EXPECTED[expected]
    generic = "T" in (result, wanted)
    par, arg = ("<T>", "<T>") if generic else ("", "")
    forall = "forall<T> " if generic else ""
    reached = {"Never": "nothing(())[0]", "Int": "6", "Unit": "()", "T":
               "@T.0", "Future<Int>": "async(6)"}[wanted]
    text = where.declarations + fn(
        f"{forall}fn at(@{'T' if generic else 'Bool'}, @Bool -> @{{R}})",
        where.body)
    if generic:
        text = text.replace("{XTRA}", ", @T.0").replace(
            "{XPAR}", ", @T").replace("{ARG}", "@T.0").replace("{PAR}", "T")
    text = (text.replace("{XTRA}", "").replace("{XPAR}", "")
            .replace("{ARG}", "()").replace("{PAR}", "Unit")
            .replace("{Q}", forall).replace("{P}", par))
    other = {"Never": STOPS, "Int": "@Int.0 + 40", "Unit": "()",
             "T": "@T.0", "Future<Int>": "async(@Int.0)"}[wanted]
    for hole, written in {
            "{V}": f"fn(@Int -> @{result}) effects(pure) {{ {body} }}",
            "{W}": f"fn(@Int -> @{wanted}) effects(pure) {{ {other} }}",
            "{E}": reached, "{R}": wanted,
            **{f"{{{n}}}": f"{n}{arg}" for n in "FGSHKM"}}.items():
        text = text.replace(hole, written)
    shown = {"Never": "{X}", "Int": "{X}", "Unit": "{X};\n  7",
             "T": "{X}", "Future<Int>": "await({X})"}[wanted].replace(
        "{X}", f"at({'9' if generic else 'true'}, true)")
    types = {"F": f"fn(Int -> {wanted})", "G": f"F{arg}", "S":
             f"fn(Int -> {result})", "H": f"S{arg}", "K": f"fn(Unit -> F{arg})",
             "M": f"fn(S{arg} -> {wanted})"}
    aliases = "".join(
        f"type {name}{par} = {written}"
        f"{' effects(pure)' if written.startswith('fn(') else ''};\n"
        for name, written in types.items())
    whole = ("type Pos = { @Int | @Int.0 > 0 };\ntype NoN = { @Never | true };"
            f"\n{aliases}\nprivate data Cell<A> {{ Cell(A) }}\n\n"
            + text + fn("fn main(@Unit -> @Int)", shown, vis="public"))
    if "Future" in result + wanted:
        whole = whole.replace("effects(pure)", "effects(<Async>)")
    return whole + NOTHING


CELLS = [pytest.param(flow, value, expected,
                      id=f"{flow}-{value}-at-{expected}")
         for flow in FLOWS for value in VALUES for expected in EXPECTED]


def codes(source: str) -> list[str]:
    return [str(d.error_code) for d in pipeline.check(source).errors]


@pytest.mark.parametrize(("flow", "value", "expected"), CELLS)
def test_every_flow(flow: str, value: str, expected: str) -> None:
    source = program(flow, value, expected)
    found, wanted = codes(source), verdict(value, expected)
    if flow in JOINS and expected == "never" and value != "future_never" and (
            wanted == "other"):
        wanted = "E193"  # the other closure's result is the `Never`
    if wanted == "E193":
        if flow == "generic_argument" or (flow, expected) == (
                "argument", "variable"):
            # The closure fixes the generic's variable first, so the other
            # argument is refused, in the words inference has for it.
            assert found in (["E202"], ["E205"]), (found, source)
            return
        assert found, source
        allowed = {"E193", JOINS.get(flow, "E193")}
        if (flow, expected) == ("generic_join", "never"):
            # The call has its first argument's type, which the binder, at
            # the `Never` type, does not match either.
            allowed.add("E314")
        assert set(found) <= allowed, (found, source)
        return
    assert "E193" not in found, (found, source)
    if wanted == "other":
        assert found, source
        return
    assert found == [], (found, source)
    ran = pipeline.run(source)
    if value in ("never", "refined_never"):
        assert ran.trap is not None, source
        assert ran.trap.kind == "index_out_of_bounds", (ran.trap, source)
    else:
        assert ran.value == {"int": 43, "refined": 43, "variable": 9}[value], (
            ran.trap, source)


# --- Every built-in that takes a function -----------------------------------

#: Each built-in's call over a callback `{V}` whose result is `Never`, the
#: callback's parameters, and whether the built-in states a result with a
#: value for it (`E193`) or takes its result's type from it.
BUILTINS: dict[str, tuple[str, str, bool]] = {
    "array_all": ("array_all([1], {V})", "@Int", True),
    "array_any": ("array_any([1], {V})", "@Int", True),
    "array_filter": ("array_filter([1], {V})", "@Int", True),
    "array_find": ("array_find([1], {V})", "@Int", True),
    "array_fold": ("array_fold([1], 0, {V})", "@Int, @Int", True),
    "array_sort_by": ("array_sort_by([2, 1], {V})", "@Int, @Int", True),
    "option_and_then": ("option_and_then(Some(1), {V})", "@Int", True),
    "array_map": ("array_map([1], {V})", "@Int", False),
    "array_mapi": ("array_mapi([1], {V})", "@Int, @Nat", False),
    "option_map": ("option_map(Some(1), {V})", "@Int", False),
    "result_map": ("result_map(Ok(1), {V})", "@Int", False),
}


def builtin_program(name: str) -> str:
    call, params, _ = BUILTINS[name]
    value = f"fn({params} -> @Never) effects(pure) {{ {STOPS} }}"
    return NOTHING + fn(
        "fn main(@Unit -> @Int)",
        f"match Some({call.replace('{V}', value)}) {{\n"
        "    Some(_) -> 5,\n    None -> 6\n  }", vis="public")


def test_the_table_holds_every_built_in_that_takes_a_function() -> None:
    assert set(BUILTINS) == {
        name for name, info in TypeEnv().functions.items()
        if any(isinstance(base_type(p), FunctionType)
               for p in info.param_types)}


@pytest.mark.parametrize("name", BUILTINS)
def test_every_built_in(name: str) -> None:
    source = builtin_program(name)
    if BUILTINS[name][2]:
        assert codes(source) == ["E193"], source
        return
    assert codes(source) == []
    ran = pipeline.run(source)
    assert ran.trap is not None and ran.trap.kind == "index_out_of_bounds", (
        ran.trap, source)


# --- The reported instances -------------------------------------------------

def test_repro_a_binder_wider_than_the_closure() -> None:
    """It verified, and trapped at the indirect call (E800)."""
    source = "type F = fn(Int -> Int) effects(pure);\n\n" + NOTHING + fn(
        "fn main(@Unit -> @Int)",
        "match Some(fn(@Int -> @Never) effects(pure) { "
        "nothing(())[@Int.0] }) {\n"
        "    Some(@F) -> apply_fn(@F.0, 0),\n    None -> 6\n  }",
        vis="public")
    assert codes(source) == ["E193"]


def test_repro_an_option_that_holds_no_closure() -> None:
    """It ran and printed 11: the option is `None`.  The type of the value
    is what is refused."""
    source = ("type F = fn(Int -> Int) effects(pure);\n"
              "type S = fn(Int -> Never) effects(pure);\n\n") + fn(
        "fn main(@Unit -> @Int)",
        "let @Option<S> = None;\n  let @Option<F> = @Option<S>.0;\n"
        "  match @Option<F>.0 {\n    Some(@F) -> 3,\n"
        "    None -> apply_fn(fn(@Int -> @Int) effects(pure) "
        "{ @Int.0 + 9 }, 2)\n  }", vis="public")
    assert codes(source) == ["E193"]


def test_the_fix_is_the_result_the_position_states() -> None:
    """The closure declared `-> @Int`, whose body never returns, fits: a
    body of type `Never` fits any declared result (rule 4)."""
    source = "type F = fn(Int -> Int) effects(<IO>);\n\n" + fn(
        "fn main(@Unit -> @Int)",
        "let @F = fn(@Int -> @Never) effects(<IO>) { IO.exit(@Int.0) };\n"
        "  apply_fn(@F.0, 3)", "<IO>", vis="public")
    (refused,) = pipeline.check(source).errors
    assert refused.error_code == "E193"
    assert "Declare the closure's result as `@Int`" in refused.fix
    fixed = source.replace("(@Int -> @Never)", "(@Int -> @Int)")
    assert codes(fixed) == []
    assert pipeline.verify(fixed, reconcile=True).ok
    assert pipeline.run(fixed).exit_code == 3


def test_the_fix_for_a_value_in_a_slot_is_a_closure_around_it() -> None:
    source = ("type F = fn(Int -> Int) effects(<IO>);\n"
              "type S = fn(Int -> Never) effects(<IO>);\n\n") + fn(
        "fn main(@Unit -> @Int)",
        "let @S = fn(@Int -> @Never) effects(<IO>) { IO.exit(@Int.0) };\n"
        "  let @F = @S.0;\n  apply_fn(@F.0, 3)", "<IO>", vis="public")
    (refused,) = pipeline.check(source).errors
    assert refused.error_code == "E193"
    wrapper = ("fn(@Int -> @Int) effects(<IO>) "
               "{ apply_fn(@S.0, @Int.0) }")
    assert f"`{wrapper}`" in refused.fix
    fixed = source.replace("@F = @S.0;", f"@F = {wrapper};")
    assert codes(fixed) == []
    assert pipeline.run(fixed).exit_code == 3


@pytest.mark.parametrize("never_first", [True, False])
@pytest.mark.parametrize("join", [
    "if true then {{ {} }} else {{ {} }}",
    "match Some(1) {{ None -> {}, Some(_) -> {} }}",
    "[{}, {}][1]"])
def test_repro_a_join_read_at_either_type(
        join: str, never_first: bool) -> None:
    """The join of the two kept one's type, so the other was called at it:
    a slot at `fn(Int -> Never)` held a closure that returns."""
    pair = ["fn(@Int -> @Never) effects(pure) { nothing(())[@Int.0] }",
            "fn(@Int -> @Int) effects(pure) { 2 }"]
    if not never_first:
        pair.reverse()
    source = ("type S = fn(Int -> Never) effects(pure);\n\n" + NOTHING + fn(
        "fn main(@Unit -> @Int)",
        f"match {join.format(*pair)} {{ @S -> apply_fn(@S.0, 3) }}",
        vis="public"))
    found = codes(source)
    assert found and set(found) <= {"E193", "E162"}, (found, source)


@pytest.mark.parametrize("form", ["if", "match"])
@pytest.mark.parametrize("never_first", [True, False])
def test_repro_arms_beside_a_lost_variable(
        form: str, never_first: bool) -> None:
    """Where a built-in's variable is lost (#1688) the arms are compared
    by the one walk (`_join_past_lost`), and neither order holds the two."""
    pair = ["fn(@Int -> @Never) effects(pure) { nothing(())[@Int.0] }",
            "fn(@Int -> @Int) effects(pure) { 2 }"]
    if not never_first:
        pair.reverse()
    lost = "array_map([1], first_of([]))[0]"
    if form == "if":
        join = (f"if @Int.0 > 0 then {{ Tuple({lost}, {pair[0]}) }} else {{ "
                f"Tuple(map_values(first_of([]))[0], {pair[1]}) }}")
    else:
        join = (f"match @Int.0 {{\n    0 -> Tuple({lost}, {pair[0]}),\n"
                f"    _ -> Tuple(0, {pair[1]})\n  }}")
    source = (NOTHING + fn("forall<X> fn first_of(@Array<X> -> @X)",
                           "@Array<X>.0[0]")
              + fn("fn main(@Int -> @Int)",
                   f"let @Tuple<Int, Int> = {join};\n  0", vis="public"))
    assert "E193" in codes(source), source


# --- What the diagnostic says, and where it stands aside --------------------

def bound(types: str, value: str, written: str = "F") -> str:
    """A program that binds *value* with a `let` at *written*."""
    return types + NOTHING + fn(
        "fn main(@Unit -> @Int)", f"let @{written} = {value};\n  0",
        vis="public")


def test_the_diagnostic_whole() -> None:
    (error,) = pipeline.check(bound(
        "type F = fn(Int -> Int) effects(pure);\n\n",
        f"fn(@Int -> @Never) effects(pure) {{ {STOPS} }}")).errors
    assert error.description == (
        "A function value of type fn(Int -> Never) effects(pure) is used "
        "where the `let` binding gives it the type fn(Int -> Int) "
        "effects(pure).  A function whose result is `Never` never returns, "
        "and cannot stand where one that returns a value is called.")
    assert error.fix == (
        "Declare the closure's result as `@Int`, the type the position "
        "states: a body that never returns fits any result.")
    assert error.spec_ref == 'Chapter 2, Section 2.8 "Subtyping Rules"'


def test_a_function_the_position_hands_the_closure() -> None:
    """At a parameter the pair is met the other way round: the position
    hands the closure a function that never returns."""
    types = ("type F = fn(Int -> Int) effects(pure);\n"
             "type S = fn(Int -> Never) effects(pure);\n"
             "type G = fn(S -> Int) effects(pure);\n\n")
    value = "fn(@F -> @Int) effects(pure) { apply_fn(@F.0, 3) }"
    (error,) = pipeline.check(bound(types, value, "G")).errors
    assert error.error_code == "E193"
    assert ("At a parameter it is handed a function of type fn(Int -> Never) "
            "effects(pure) where it takes one of type fn(Int -> Int) "
            "effects(pure).") in error.description
    assert error.fix == (
        "Declare the closure's parameter at the function type the position "
        "hands it, whose result is `Never`: a call of it fits any type.")
    assert codes(bound(types, value.replace("@F", "@S"), "G")) == []


def test_a_function_the_closure_is_handed_that_returns() -> None:
    """The other way round, the closure takes a function that never returns
    and the position hands it one that does."""
    types = ("type F = fn(Int -> Int) effects(pure);\n"
             "type S = fn(Int -> Never) effects(pure);\n"
             "type G = fn(F -> Int) effects(pure);\n\n")
    value = "fn(@S -> @Int) effects(pure) { apply_fn(@S.0, 3) }"
    found = codes(bound(types, value, "G"))
    assert found == ["E170"], found


def test_a_function_the_closure_returns_that_never_returns() -> None:
    """Two results deep: a function value that gives a function value whose
    result is `Never`."""
    types = ("type F = fn(Int -> Int) effects(pure);\n"
             "type S = fn(Int -> Never) effects(pure);\n"
             "type G = fn(Unit -> F) effects(pure);\n"
             "type H = fn(Unit -> S) effects(pure);\n\n")
    value = (f"fn(@Unit -> @S) effects(pure) {{ fn(@Int -> @Never) "
             f"effects(pure) {{ {STOPS} }} }}")
    assert codes(bound(types, f"{value};\n  let @G = @H.0", "H")) == ["E193"]


def test_a_pair_that_misfits_elsewhere_is_the_flow_s_own_mismatch() -> None:
    value = f"fn(@String -> @Never) effects(pure) {{ {STOPS} }}".replace(
        "@Int.0", "0")
    assert codes(bound("type F = fn(Int -> Int) effects(pure);\n\n",
                       value)) == ["E170"]


def test_a_result_the_check_does_not_know_is_not_judged() -> None:
    source = bound("type F = fn(Int -> Missing) effects(pure);\n\n",
                   f"fn(@Int -> @Never) effects(pure) {{ {STOPS} }}")
    found = codes(source)
    assert found != [] and "E193" not in found, found


def test_a_variable_the_call_leaves_open_is_not_written_as_code() -> None:
    (error,) = pipeline.check(builtin_program("option_and_then")).errors
    assert error.fix == (
        "Declare the closure's result as the type the position states, "
        "`Option<B>` with the variable the call leaves open given a type: a "
        "body that never returns fits any result.")
