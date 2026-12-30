"""The class instrument for #2107: a pure function has one result for each
list of arguments, and nothing else has.

`SmtContext._one_result` gives each pure function one symbol, and each call's
result is the symbol applied to the terms of the call's arguments.  It makes
the verifier state more than it did, so the instrument has two halves.

The first is the class: every pair of calls of one pure function on equal
arguments.  `PAIRINGS` is where the two calls stand (the seven lines of the
issue), `CONTRACTS` what the callee's `ensures` says of its result, and
`ARGUMENTS` the form of the argument.  A cell's row is proved, its program
runs, and with the symbol taken away the row is not proved, unless the
contract fixes the result by itself.

The second is what must not be proved: two calls whose results differ in a
run.  `APART` is why they differ (the callee has an effect, the state changed
between the calls, a stand-in hides the difference, `==` holds of two values
the callee tells apart, two functions share a name), and `READERS` the row
that claims they agree.  The oracle is the run: it stops at the row, so the
row may not be reported as proved.  Two calls that differ by the state run
under a handler of it, which is what holds a cell (`_apart_program`).

What the rule costs is `CallSolver`'s: the last section holds the questions Z3
is asked, and compares the answers with a solver that holds every equation.
`SOURCES` is where a number an argument computes with comes from, since the
solver is slow at arithmetic over a number it has to choose, whatever the
number is.
"""
from __future__ import annotations

import random
from collections.abc import Callable
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from types import SimpleNamespace

import pytest
import z3

from tests import pipeline
from tests.codegen_helpers import under_handler
from vera import smt as smt_module
from vera.obligations.session import VerificationSession
from vera.smt import CallSolver, SmtContext
from vera.types import PureEffectRow

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/obligations/cache.py"])

PURE = "effects(pure)"
STATE = "effects(<State<Int>>)"


def fn(signature: str, body: str, *, requires: str = "true",
       ensures: str = "true", effects: str = PURE,
       visibility: str = "private ", tail: str = "") -> str:
    return (f"{visibility}fn {signature}\n  requires({requires})\n"
            f"  ensures({ensures})\n  {effects}\n{{\n{body}\n}}{tail}\n\n")


def generic(source: str) -> str:
    return source.replace("private fn", "private forall<T> fn", 1)


def _rows(program: str | Path, kind: str,
          owner: str = "same") -> list[tuple[str, str]]:
    """The (status, code) of every row of *kind* in *owner*, bar the trivial
    ones."""
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    return [(o.status, o.error_code) for o in verified.obligations
            if o.kind == kind and o.fn_name == owner
            and o.expr_text not in ("requires(true)", "ensures(true)", "true")]


# =====================================================================
# Two calls on equal arguments
# =====================================================================


@dataclass(frozen=True)
class Argument:
    """A form an argument takes: the callee's parameter type, what the callee
    decides of it, the caller's parameters, the argument as the caller writes
    it, and a value to run at."""

    type: str
    decides: str
    params: str
    written: str
    value: str
    declares: str = ""
    #: The argument over a second value, where `==` can relate the two.
    other: str = ""
    call: str = "holds({})"
    #: Whether the callee's own body proves an `ensures` written over it.
    stated: bool = True


ARGUMENTS: dict[str, Argument] = {
    "slot": Argument(
        "Int", "@Int.0 > 0", "@Int", "@Int.0", "5", other="@Int.1"),
    "expression": Argument(
        "Int", "@Int.0 > 0", "@Int",
        "if @Int.0 > 3 then { @Int.0 } else { 3 }", "5"),
    "literal": Argument("Int", "@Int.0 > 0", "@Int", "7", "5"),
    "call": Argument(
        "Int", "@Int.0 > 0", "@Int", "part(@Int.0)", "5",
        declares=fn("part(@Int -> @Int)", "  @Int.0"), other="part(@Int.1)"),
    "nat": Argument(
        "Nat", "@Nat.0 > 2", "@Nat", "@Nat.0", "5", other="@Nat.1"),
    "bool": Argument(
        "Bool", "!@Bool.0", "@Bool", "@Bool.0", "false", other="@Bool.1"),
    "string": Argument(
        "String", 'string_contains(@String.0, "a")', "@String", "@String.0",
        '"cab"', other="@String.1"),
    "float": Argument(
        "Float64", "@Float64.0 > 0.0", "@Float64", "@Float64.0", "1.5"),
    "data": Argument(
        "Box", "match @Box.0 { MkBox(@Int) -> @Int.0 > 0 }", "@Box",
        "@Box.0", "MkBox(5)", other="@Box.1",
        declares="private data Box { MkBox(Int) }\n\n"),
    "constructed": Argument(
        "Option<Int>",
        "match @Option<Int>.0 { Some(@Int) -> @Int.0 > 0, None -> false }",
        "@Int", "Some(@Int.0)", "5", other="Some(@Int.1)"),
    "array": Argument(
        "Array<Int>", "array_length(@Array<Int>.0) > 0", "@Array<Int>",
        "@Array<Int>.0", "[1]"),
    "map": Argument(
        "Map<String, Int>", "map_size(@Map<String, Int>.0) > 0",
        "@Map<String, Int>", "@Map<String, Int>.0",
        'map_insert(map_new(), "a", 1)'),
    "decimal": Argument(
        "Decimal", "decimal_eq(@Decimal.0, decimal_from_int(1))", "@Decimal",
        "@Decimal.0", "decimal_from_int(1)", stated=False),
    "of_a_generic": Argument(
        "Int", "@Int.0 > 0", "@Int", "@Int.0", "5", other="@Int.1",
        call="holds(true, {})"),
}

#: What the callee's `ensures` says of its result: nothing, one side of it,
#: all of it.
CONTRACTS: dict[str, str] = {
    "silent": "true",
    "one_sided": "@Bool.result ==> ({})",
    "fixes": "@Bool.result == ({})",
}


def _callee(argument: Argument, contract: str) -> str:
    leading = "@T, " if "true, " in argument.call else ""
    source = fn(f"holds({leading}@{argument.type} -> @Bool)",
                f"  {argument.decides}",
                ensures=CONTRACTS[contract].format(argument.decides))
    return argument.declares + (generic(source) if leading else source)


def _same(argument: Argument, body: str, *, result: str = "Bool",
          requires: str = "true", ensures: str = "true",
          twice: bool = False) -> str:
    params, value = argument.params, argument.value
    if twice:
        params, value = f"{params}, {params}", f"{value}, {value}"
    return fn(f"same({params} -> @{result})", body, requires=requires,
              ensures=ensures) + fn(
        "go(@Unit -> @Bool)", f"  let @{result} = same({value});\n  true",
        visibility="public ")


def _held(argument: Argument) -> str:
    slot = f"@{argument.type}.0"
    return (f"type Held = {{ @{argument.type} | "
            f"{argument.call.format(slot)} }};\n\n")


def _in_one_expression(a: Argument) -> tuple[str, str]:
    call = a.call.format(a.written)
    return "ensures", _same(
        a, f"  {call} == {call}", ensures="@Bool.result")


def _callee_requires(a: Argument) -> tuple[str, str]:
    return "call_pre", fn(
        f"need(@{a.type} -> @Bool)", "  true",
        requires=a.call.format(f"@{a.type}.0")) + _same(
        a, f"  need({a.written})", requires=a.call.format(a.written))


def _own_ensures(a: Argument) -> tuple[str, str]:
    call = a.call.format(a.written)
    return "ensures", _same(a, "  true", requires=call, ensures=call)


def _let_refinement(a: Argument) -> tuple[str, str]:
    return "refine_bind", _held(a) + _same(
        a, f"  let @Held = {a.written};\n  true",
        requires=a.call.format(a.written))


def _result_refinement(a: Argument) -> tuple[str, str]:
    return "refine_bind", _held(a) + _same(
        a, f"  {a.written}", result="Held",
        requires=a.call.format(a.written))


def _asserted(a: Argument) -> tuple[str, str]:
    call = a.call.format(a.written)
    return "assert", _same(a, f"  assert({call});\n  true", requires=call)


def _equal_by_a_fact(a: Argument) -> tuple[str, str]:
    return "ensures", _same(
        a, f"  {a.call.format(a.written)} == {a.call.format(a.other)}",
        requires=f"{a.written} == {a.other}", ensures="@Bool.result",
        twice=True)


PAIRINGS: dict[str, Callable[[Argument], tuple[str, str]]] = {
    "in_one_expression": _in_one_expression,
    "callee_requires": _callee_requires,
    "own_ensures": _own_ensures,
    "let_refinement": _let_refinement,
    "result_refinement": _result_refinement,
    "assert": _asserted,
    "equal_by_a_fact": _equal_by_a_fact,
}


#: Arguments whose refinement's predicate the verifier does not decide, so its
#: row is Tier 3 whatever the predicate says and however often it is called: a
#: base that is an array or a handle, and a predicate that calls a generic,
#: whose instance the typed program does not name in a type alias.
_NOT_STATED = ("array", "map", "decimal", "of_a_generic")


def _is_a_cell(pairing: str, contract: str, argument: str) -> bool:
    form = ARGUMENTS[argument]
    if pairing == "equal_by_a_fact" and not form.other:
        return False  # no `==`, or one that does not make the calls equal
    if pairing.endswith("_refinement") and argument in _NOT_STATED:
        return False
    return contract == "silent" or form.stated


SAME_CELLS = [
    pytest.param(p, c, a, id=f"{p}-{c}-{a}")
    for p in PAIRINGS for c in CONTRACTS for a in ARGUMENTS
    if _is_a_cell(p, c, a)
]


def _without_the_symbol(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(SmtContext, "_one_result", lambda *_: None)


@pytest.mark.parametrize("pairing, contract, argument", SAME_CELLS)
def test_two_calls_on_equal_arguments_have_one_result(
    pairing: str, contract: str, argument: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    form = ARGUMENTS[argument]
    kind, rest = PAIRINGS[pairing](form)
    program = _callee(form, contract) + rest
    rows = _rows(program, kind)
    assert rows and all(status == "verified" for status, _ in rows), rows
    ran = pipeline.run(program, "go", [])
    assert ran.ok, ran.trap or ran.diagnostics
    _without_the_symbol(monkeypatch)
    # A generic's contract is not assumed of its result, so none fixes it, and
    # one over a call's two results fixes nothing until those are one.
    fixed = contract == "fixes" and argument not in ("of_a_generic", "call")
    apart = _rows(program, kind)
    assert all(status == "verified" for status, _ in apart) == fixed, apart


# =====================================================================
# Two calls whose results differ
# =====================================================================

OVER = fn("over(@Int -> @Bool)", "  @Int.0 > 5")
ITSELF = generic(fn("itself(@T -> @T)", "  @T.0"))
UP = fn("up(@Float64 -> @Bool)", "  1.0 / @Float64.0 > 0.0")
WRAP = "private data W { MkW(Float64) }\n\n"
APPLY = "type F = fn(Int -> Bool) effects(pure);\n\n" + fn(
    "at(@F, @Int -> @Bool)", "  apply_fn(@F.0, @Int.0)")


def closure(over: str) -> str:
    return f"fn(@Int -> @Bool) effects(pure) {{ {over} }}"


@dataclass(frozen=True)
class Apart:
    """Two calls, `first` and `second`, whose results differ in a run at
    *values*, each with the statements before it."""

    declares: str
    first: str
    second: str
    params: str = "@Unit"
    values: str = "()"
    requires: str = "true"
    effects: str = PURE
    lib: str = ""


APART: dict[str, Apart] = {
    # The callee has an effect.
    "reads_the_state": Apart(
        fn("seen(@Int -> @Bool)", "  get(()) > @Int.0", effects=STATE),
        "  put(0);\n  let @Bool = seen(5);\n",
        "  put(9);\n  let @Bool = seen(5);\n", effects=STATE),
    "reads_what_it_wrote": Apart(
        fn("tick(@Unit -> @Bool)", "  put(get(()) + 1);\n  get(()) > 1",
           effects=STATE),
        "  put(0);\n  let @Bool = tick(());\n",
        "  let @Bool = tick(());\n", effects=STATE),
    # The state changed between two calls of a pure one.
    "of_the_state": Apart(
        OVER, "  put(0);\n  let @Bool = over(get(()));\n",
        "  put(9);\n  let @Bool = over(get(()));\n", effects=STATE),
    "of_the_old_state": Apart(
        OVER + fn("probe(@Unit -> @Bool)", "  over(get(()))", effects=STATE,
                  ensures="@Bool.result == over(old(State<Int>))"),
        "  put(0);\n  let @Bool = probe(());\n",
        "  put(9);\n  let @Bool = probe(());\n", effects=STATE),
    "of_the_new_state": Apart(
        OVER + fn("probe(@Int -> @Bool)", "  put(@Int.0);\n  over(@Int.0)",
                  effects=STATE,
                  ensures="@Bool.result == over(new(State<Int>))"),
        "  let @Bool = probe(0);\n", "  let @Bool = probe(9);\n",
        effects=STATE),
    # The arguments differ, and a stand-in hides it.
    "of_two_built_in_calls": Apart(
        OVER,
        "  let @Bool = over(nat_to_int(string_length(@String.0)));\n",
        "  let @Bool = over(nat_to_int(string_length(@String.1)));\n",
        params="@String, @String", values='"a", "abcdefg"'),
    "of_two_generic_calls": Apart(
        OVER + ITSELF, "  let @Bool = over(itself(@Int.0));\n",
        "  let @Bool = over(itself(@Int.1));\n",
        params="@Int, @Int", values="1, 9"),
    "of_a_quantifier_in_its_contract": Apart(
        fn("yes(@Bool -> @Bool)", "  @Bool.0")
        + fn("isfive(@Nat -> @Bool)", "  @Nat.0 == 5",
             ensures="@Bool.result == yes(forall(@Nat, 1, "
                     "fn(@Nat -> @Bool) effects(pure) { @Nat.1 == 5 }))"),
        "  let @Bool = isfive(5);\n", "  let @Bool = isfive(6);\n"),
    "of_two_arrays_of_one_length": Apart(
        fn("starts(@Array<Int> -> @Bool)",
           "  if array_length(@Array<Int>.0) > 0 then { @Array<Int>.0[0] > 5 }"
           " else { false }"),
        "  let @Bool = starts(@Array<Int>.0);\n",
        "  let @Bool = starts(@Array<Int>.1);\n",
        params="@Array<Int>, @Array<Int>", values="[1], [9]",
        requires="array_length(@Array<Int>.0) == array_length(@Array<Int>.1)"),
    "of_two_literals_of_one_text": Apart(
        fn("starts(@Array<Int> -> @Bool)",
           "  if array_length(@Array<Int>.0) > 0 then { @Array<Int>.0[0] > 5 }"
           " else { false }"),
        "  put(0);\n  let @Bool = starts([get(())]);\n",
        "  put(9);\n  let @Bool = starts([get(())]);\n", effects=STATE),
    "of_two_closures": Apart(
        APPLY, f"  let @Bool = at({closure('@Int.0 > 5')}, 7);\n",
        f"  let @Bool = at({closure('@Int.0 > 8')}, 7);\n"),
    "of_two_captures": Apart(
        APPLY + fn("above(@Int -> @F)", f"  {closure('@Int.0 > @Int.1')}"),
        "  let @Bool = at(above(5), 7);\n",
        "  let @Bool = at(above(8), 7);\n"),
    "of_two_function_slots": Apart(
        APPLY, "  let @Bool = at(@F.0, 7);\n", "  let @Bool = at(@F.1, 7);\n",
        params="@F, @F",
        values=f"{closure('@Int.0 > 5')}, {closure('@Int.0 > 8')}"),
    # `==` holds of two values the callee tells apart.
    "of_two_zeros": Apart(
        UP, "  let @Bool = up(@Float64.0);\n",
        "  let @Bool = up(@Float64.1);\n",
        params="@Float64, @Float64", values="0.0, -0.0",
        requires="@Float64.0 == @Float64.1"),
    "of_two_zeros_in_data": Apart(
        WRAP + fn("up(@W -> @Bool)",
                  "  match @W.0 { MkW(@Float64) -> 1.0 / @Float64.0 > 0.0 }"),
        "  let @Bool = up(@W.0);\n", "  let @Bool = up(@W.1);\n",
        params="@W, @W", values="MkW(0.0), MkW(-0.0)",
        requires="@W.0 == @W.1"),
    "of_two_zeros_compared_equal": Apart(
        UP, "  let @Bool = up(@Float64.0);\n",
        "  let @Bool = up(@Float64.1);\n",
        params="@Float64, @Float64", values="0.0, -0.0",
        requires="compare(@Float64.0, @Float64.1) == Equal"),
    # Two functions share a name, or a call is of another function.
    "of_two_functions": Apart(
        OVER + fn("under(@Int -> @Bool)", "  @Int.0 < 5"),
        "  let @Bool = over(9);\n", "  let @Bool = under(9);\n"),
    "of_two_where_helpers": Apart(
        fn("a(@Int -> @Bool)", "  h(@Int.0)",
           ensures="@Bool.result == h(@Int.0)", tail="\nwhere {\n"
           + fn("h(@Int -> @Bool)", "  @Int.0 > 5", visibility="") + "}")
        + fn("b(@Int -> @Bool)", "  h(@Int.0)",
             ensures="@Bool.result == h(@Int.0)", tail="\nwhere {\n"
             + fn("h(@Int -> @Bool)", "  @Int.0 > 8", visibility="") + "}"),
        "  let @Bool = a(7);\n", "  let @Bool = b(7);\n"),
    "of_two_modules": Apart(
        fn("over(@Int -> @Bool)", "  @Int.0 > 8")
        + fn("near(@Int -> @Bool)", "  over(@Int.0)",
             ensures="@Bool.result == over(@Int.0)"),
        "  let @Bool = far(7);\n", "  let @Bool = near(7);\n",
        lib=OVER + fn("far(@Int -> @Bool)", "  over(@Int.0)",
                      ensures="@Bool.result == over(@Int.0)",
                      visibility="public ")),
}

#: The row that claims `@Bool.1` and `@Bool.0` agree.
READERS: dict[str, tuple[str, str]] = {
    "ensures": ("  @Bool.1 == @Bool.0", ""),
    "assert": ("  assert(@Bool.1 == @Bool.0);\n  true", ""),
    "call_pre": ("  need(@Bool.1, @Bool.0)", fn(
        "need(@Bool, @Bool -> @Bool)", "  true",
        requires="@Bool.0 == @Bool.1")),
    "refine_bind": ("  let @Yes = @Bool.1 == @Bool.0;\n  @Yes.0",
                    "type Yes = { @Bool | @Bool.0 };\n\n"),
}


def _apart_program(root: Path, why: str, reader: str) -> Path:
    """`main` calls `same`, whose row claims that the two results agree.
    Where `same` leaves its `State<Int>` to a handler, `main` is that handler.
    Its first value is one that no `put` of `APART` writes, and each program
    writes the cell before it reads it."""
    cell = APART[why]
    read, helper = READERS[reader]
    call = f"same({cell.values})"
    text = helper + cell.declares + fn(
        f"same({cell.params} -> @Bool)", cell.first + cell.second + read,
        requires=cell.requires, effects=cell.effects,
        ensures="@Bool.result" if reader == "ensures" else "true",
    ) + (under_handler(call, first="3", returns="Bool")
         if cell.effects == STATE else fn(
             "main(@Unit -> @Bool)", f"  {call}", visibility="public "))
    if not cell.lib:
        return pipeline.write_tree(root, {"main.vera": text})
    return pipeline.write_tree(root, {
        "lib.vera": "module lib;\n\n" + cell.lib,
        "main.vera": "import lib(far);\n\n" + text})


@pytest.mark.parametrize("reader", READERS)
@pytest.mark.parametrize("why", APART)
def test_no_equality_a_run_breaks_is_proved(
    why: str, reader: str, tmp_path: Path,
) -> None:
    program = _apart_program(tmp_path, why, reader)
    ran = pipeline.run(program, "main", [])
    assert ran.trap is not None, "the two results must differ in the run"
    rows = _rows(program, reader)
    assert rows, f"no {reader} row reads the two results"
    assert all(status != "verified" for status, _ in rows), rows


# =====================================================================
# The programs of the issues
# =====================================================================

POS = fn("pos(@Int -> @Bool)", "  @Int.0 > 0")


def test_repro_2107_a_call_equals_itself() -> None:
    program = POS + fn(
        "same(@Int -> @Bool)", "  pos(@Int.0) == pos(@Int.0)",
        ensures="@Bool.result", visibility="public ")
    assert _rows(program, "ensures") == [("verified", "")]
    assert pipeline.run(program, "same", [5]).value == 1


@pytest.mark.parametrize("pairing", PAIRINGS)
def test_repro_2107_each_line_of_the_class(pairing: str) -> None:
    kind, rest = PAIRINGS[pairing](ARGUMENTS["slot"])
    program = _callee(ARGUMENTS["slot"], "silent") + rest
    assert {s for s, _ in _rows(program, kind)} == {"verified"}


def test_repro_2107_one_function_slot_is_one_argument() -> None:
    """A closure held by a slot is one term, so two calls given it agree; two
    closures written in place are two values the verifier cannot compare, and
    the claim is checked at run time."""
    def program(argument: str) -> str:
        return APPLY + fn(
            "same(@F -> @Bool)", f"  at({argument}, 7) == at({argument}, 7)",
            ensures="@Bool.result") + fn(
            "go(@Unit -> @Bool)", f"  same({closure('@Int.0 > 5')})",
            visibility="public ")
    assert _rows(program("@F.0"), "ensures") == [("verified", "")]
    written = program(closure("@Int.0 > 5"))
    assert _rows(written, "ensures") == [("tier3", "E522")]
    assert pipeline.run(written, "go", []).ok


def test_repro_2107_no_two_declarations_share_a_symbol() -> None:
    """A function is its declaration, and its symbol's label is only a label.
    The solver reads two symbols of one label and one signature as one, so
    the labels of two declarations differ whatever the two are named: alike,
    or the second as a numbered label of the first would spell it."""
    names = ("f", "f", "f_1", "f_2", "f", "1_f", "0_f", "f$1", "f#1")
    smt = SmtContext()
    argument = smt.declare_int("x")
    results = []
    for i, name in enumerate(names):
        declared = SimpleNamespace(name=name, effect=PureEffectRow())
        pair = [smt.declare_bool(f"r{i}_{j}") for j in range(2)]
        for result in pair:
            smt._one_result(declared, [argument], result)
        assert smt.check_valid(pair[0] == pair[1], []).status == "verified"
        results.append(pair[0])
    shared = [
        (names[i], names[j])
        for i in range(len(names)) for j in range(i + 1, len(names))
        if smt.check_valid(results[i] == results[j], []).status != "violated"]
    assert shared == []


ABOVE = APPLY + fn("above(@Int -> @F)", f"  {closure('@Int.0 > @Int.1')}")
LONG = fn("long(@String -> @Bool)", "  string_length(@String.0) > 3")
SOME = fn("some(@Array<Int> -> @Bool)", "  array_length(@Array<Int>.0) > 0")
NEED = POS + fn("need(@Int -> @Bool)", "  true", requires="pos(@Int.0)")
ANY = generic(fn("any(@T, @Int -> @Bool)", "  @Int.0 > 0"))


def twice(declares: str, params: str, call: str, before: str = "",
          **clauses: str) -> str:
    """One call compared with itself, claimed equal."""
    return declares + fn(f"same({params} -> @Bool)",
                         f"  {before}{call} == {call}",
                         ensures="@Bool.result", **clauses)


def narrowed(declares: str, base: str, predicate: str) -> str:
    """A value the `requires` shows to meet a refinement, narrowed to it."""
    held = predicate.format(f"@{base}.0")
    return declares + f"type Held = {{ @{base} | {held} }};\n\n" + fn(
        f"same(@{base} -> @Bool)", f"  let @Held = @{base}.0;\n  true",
        requires=held)


def under(quantifier: str) -> str:
    return POS + fn(
        "same(@Int -> @Bool)", "  true", requires="pos(@Int.0)",
        ensures=f"{quantifier}(@Nat, 3, fn(@Nat -> @Bool) effects(pure) "
                "{ pos(@Int.0) })")


PROVED = {("verified", "")}
#: Each sentence of §6.4.2's rule on two calls of a pure function: a program
#: of it, the kind of the row that reads it, and what the row says.
SENTENCES: dict[str, tuple[str, str, set[tuple[str, str]]]] = {
    # The rule.
    "whatever_the_ensures_says": (
        twice(POS, "@Int", "pos(@Int.0)"), "ensures", PROVED),
    "a_callee_with_the_same_requires": (
        NEED + fn("same(@Int -> @Bool)", "  need(@Int.0)",
                  requires="pos(@Int.0)"), "call_pre", PROVED),
    "its_own_ensures": (
        POS + fn("same(@Int -> @Bool)", "  true", requires="pos(@Int.0)",
                 ensures="pos(@Int.0)"), "ensures", PROVED),
    "a_type_pos_refines": (
        narrowed(POS, "Int", "pos({})"), "refine_bind", PROVED),
    "a_library_generic": (
        twice("", "@Option<Int>", "option_unwrap_or(@Option<Int>.0, 0)"),
        "ensures", PROVED),
    "two_instances_of_a_generic": (
        ITSELF + fn("same(@Nat -> @Bool)",
                    "  itself(@Nat.0) == itself(nat_to_int(@Nat.0))",
                    ensures="@Bool.result"), "ensures", {("tier3", "E522")}),
    # Equal arguments.
    "two_slots_a_fact_makes_equal": (
        POS + fn("same(@Int, @Int -> @Bool)", "  pos(@Int.0) == pos(@Int.1)",
                 requires="@Int.0 == @Int.1", ensures="@Bool.result"),
        "ensures", PROVED),
    "two_floats_that_are_==": (
        UP + fn("same(@Float64, @Float64 -> @Bool)",
                "  up(@Float64.0) == up(@Float64.1)",
                requires="@Float64.0 == @Float64.1", ensures="@Bool.result"),
        "ensures", {("violated", "")}),
    "two_calls_of_a_built_in": (
        twice(LONG, "@String", "long(string_upper(@String.0))"),
        "ensures", {("tier3", "E522")}),
    "a_built_in_bound_by_a_let": (
        twice(LONG, "@String", "long(@String.0)",
              "let @String = string_upper(@String.0);\n  "),
        "ensures", PROVED),
    "two_array_literals": (
        twice(SOME, "@Int", "some([@Int.0])"),
        "ensures", {("violated", "")}),
    "an_array_literal_bound_by_a_let": (
        twice(SOME, "@Int", "some(@Array<Int>.0)",
              "let @Array<Int> = [@Int.0];\n  "), "ensures", PROVED),
    "two_closure_literals": (
        twice(APPLY, "@Unit", f"at({closure('@Int.0 > 5')}, 7)"),
        "ensures", {("tier3", "E522")}),
    # Closures.
    "a_closure_parameter": (
        twice(APPLY, "@F", "at(@F.0, 7)"), "ensures", PROVED),
    "a_closure_a_call_returns": (
        twice(ABOVE, "@Unit", "at(above(5), 7)"), "ensures", PROVED),
    "a_let_of_a_calls_closure": (
        twice(ABOVE, "@Unit", "at(@F.0, 7)", "let @F = above(5);\n  "),
        "ensures", PROVED),
    "a_let_of_a_closure_parameter": (
        twice(APPLY, "@F", "at(@F.0, 7)", "let @F = @F.0;\n  "),
        "ensures", PROVED),
    "a_let_of_a_closure_literal": (
        twice(APPLY, "@Unit", "at(@F.0, 7)",
              f"let @F = {closure('@Int.0 > 5')};\n  "),
        "ensures", {("tier3", "E522")}),
    "a_closure_a_pattern_binds": (
        APPLY + fn("same(@Option<F> -> @Bool)",
                   "  match @Option<F>.0 { Some(@F) -> "
                   "at(@F.0, 7) == at(@F.0, 7), None -> true }",
                   ensures="@Bool.result"),
        "ensures", {("tier3", "E522")}),
    # Equal results, and any other row.
    "a_result_that_may_be_nan": (
        twice(fn("root(@Float64 -> @Float64)", "  sqrt(@Float64.0)"),
              "@Float64", "root(@Float64.0)"),
        "ensures", {("violated", "")}),
    "a_callee_with_an_effect": (
        twice(fn("seen(@Int -> @Bool)", "  get(()) > @Int.0", effects=STATE),
              "@Int", "seen(@Int.0)", effects=STATE),
        "ensures", {("violated", "")}),
    # Places the rule does not reach.
    "in_a_forall": (under("forall"), "ensures", {("tier3", "E522")}),
    "in_an_exists": (under("exists"), "ensures", {("tier3", "E522")}),
    "in_a_closures_body": (
        NEED + fn("same(@Int -> @Bool)",
                  "  let @Array<Bool> = array_map([true], fn(@Bool -> @Bool) "
                  "effects(pure) { need(@Int.0) });\n  true",
                  requires="pos(@Int.0)"),
        "call_pre", {("tier3", "E532")}),
    "in_a_handlers_clause": (
        NEED + fn("same(@Int -> @Bool)",
                  "  handle[Exn<Bool>] { throw(@Bool) -> { need(@Int.0) } } "
                  "in { throw(true) }", requires="pos(@Int.0)"),
        "call_pre", {("tier3", "E532")}),
    "in_a_refinement_that_calls_a_generic": (
        narrowed(ANY, "Int", "any(true, {})"),
        "refine_bind", {("tier3", "E506")}),
    **{f"in_a_refinement_over_{name}": (
        narrowed(fn(f"h(@{base} -> @Bool)", "  true"), base, "h({})"),
        "refine_bind", {("tier3", "E506")})
       for name, base in (
           ("an_array", "Array<Int>"), ("a_map", "Map<String, Int>"),
           ("a_set", "Set<Int>"), ("a_decimal", "Decimal"),
           ("data_that_holds_an_array", "Option<Array<Int>>"))},
    "of_an_arrays_element": (
        POS + "type Held = { @Int | pos(@Int.0) };\n\n" + fn(
            "same(@Array<Held> -> @Bool)", "  pos(@Array<Held>.0[0])",
            requires="array_length(@Array<Held>.0) > 0",
            ensures="@Bool.result"), "ensures", {("violated", "")}),
}


@pytest.mark.parametrize("sentence", SENTENCES)
def test_repro_2107_each_sentence_of_the_spec(sentence: str) -> None:
    program, kind, says = SENTENCES[sentence]
    assert set(_rows(program, kind)) == says


def test_repro_2107_a_call_with_an_unproved_precondition() -> None:
    """The precondition is checked at run time, and past it the two calls are
    calls on one value."""
    program = fn("half(@Int -> @Bool)", "  @Int.0 > 2", requires="@Int.0 > 0"
                 ) + fn(
        "same(@String -> @Bool)",
        "  let @Int = nat_to_int(string_length(@String.0));\n"
        "  half(@Int.0) == half(@Int.0)", ensures="@Bool.result")
    assert {s for s, _ in _rows(program, "call_pre")} == {"tier3"}
    assert _rows(program, "ensures") == [("verified", "")]


def test_repro_2107_a_generic_of_the_library() -> None:
    """An instance of a library generic is a function like any other, whether
    or not the generic's own record states a `requires`."""
    call = "option_unwrap_or(@Option<Int>.0, 0)"
    program = fn("same(@Option<Int> -> @Bool)", f"  {call} == {call}",
                 ensures="@Bool.result")
    assert _rows(program, "ensures") == [("verified", "")]


def test_repro_2107_a_callee_that_gains_an_effect_is_read_again(
    tmp_path: Path,
) -> None:
    """The warm session replays a caller only where its callees read the same,
    and a callee's row is part of what the caller's proof read."""
    def program(row: str) -> str:
        return fn("seen(@Int -> @Bool)", "  @Int.0 > 5", effects=row) + fn(
            "same(@Int -> @Bool)", "  seen(@Int.0) == seen(@Int.0)",
            ensures="@Bool.result", effects=STATE)

    def rows(session: VerificationSession, row: str) -> list[str]:
        result = session.verify_source(
            program(row), file=str(tmp_path / "p.vera"))
        return [o.status for o in result.obligations
                if o.fn_name == "same" and o.kind == "ensures"
                and o.expr_text != "ensures(true)"]

    warm = VerificationSession()
    assert rows(warm, PURE) == ["verified"]
    fresh = rows(VerificationSession(), STATE)
    assert fresh == ["violated"]
    assert rows(warm, STATE) == fresh


def test_repro_2107_a_generic_calls_arguments_are_translated_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The check of a generic's precondition and the call's result read one
    translation of the arguments: with one each, a nest of calls is
    translated twice as often at every level."""
    read = 0
    one_result = SmtContext._one_result

    def counted(*args: object) -> None:
        nonlocal read
        read += 1
        one_result(*args)  # type: ignore[arg-type]

    monkeypatch.setattr(SmtContext, "_one_result", counted)

    def cost(depth: int) -> int:
        nonlocal read
        read = 0
        verified = pipeline.verify(generic(fn(
            "kept(@T, @Int -> @Int)", "  @Int.0", requires="@Int.0 > 0"))
            + fn("same(@Int -> @Int)",
                 "  " + "kept(true, " * depth + "@Int.0" + ")" * depth))
        assert verified.ran, verified.checked.errors
        return read

    shallow, deep = cost(5), cost(10)
    assert 0 < shallow
    assert deep <= 6 * shallow, (shallow, deep)


def test_repro_2107_a_float_result_may_be_nan() -> None:
    """One result, and `==` is false of it: `NaN` is not equal to itself."""
    program = fn("root(@Float64 -> @Float64)", "  sqrt(@Float64.0)") + fn(
        "same(@Float64 -> @Bool)", "  root(@Float64.0) == root(@Float64.0)",
        ensures="@Bool.result") + fn(
        "go(@Unit -> @Bool)", "  same(-1.0)", visibility="public ")
    assert pipeline.run(program, "go", []).trap is not None
    assert all(s != "verified" for s, _ in _rows(program, "ensures"))


def test_repro_1929_no_element_shares_another_elements_result() -> None:
    program = fn("ident(@Int -> @Int)", "  @Int.0",
                 ensures="@Int.result == @Int.0") + (
        "type R = { @Int | ident(@Int.0) == @Int.0 };\n\n") + fn(
        "same(@Array<R> -> @Bool)", "  @Array<R>.0[0] == @Array<R>.0[1]",
        requires="array_length(@Array<R>.0) == 2",
        ensures="@Bool.result == true") + fn(
        "go(@Int -> @Bool)", "  same([1, 2])", visibility="public ")
    assert pipeline.run(program, "go", [0]).trap is not None
    assert all(s != "verified" for s, _ in _rows(program, "ensures"))


def test_repro_2097_two_states_are_two_results() -> None:
    program = fn("set(@Nat -> @Unit)", "  put(@Nat.0);\n  ()",
                 ensures="new(State<Nat>) == @Nat.0",
                 effects="effects(<State<Nat>>)") + fn(
        "same(@Nat, @Nat -> @Bool)",
        "  set(@Nat.0);\n  set(@Nat.1);\n  @Nat.0 == @Nat.1",
        ensures="@Bool.result", effects="effects(<State<Nat>>)",
    ) + under_handler("same(@Nat.1, @Nat.0)", cell="Nat", first="3",
                      params="@Nat, @Nat", returns="Bool")
    assert pipeline.run(program, "main", [1, 2]).trap is not None
    assert _rows(program, "ensures") == [("violated", "")]


def test_repro_2097_two_readings_under_a_binder_are_two_results() -> None:
    program = fn(
        "isfive(@Nat -> @Bool)", "  @Nat.0 == 5",
        ensures="@Bool.result == forall(@Nat, 1, fn(@Nat -> @Bool) "
                "effects(pure) { @Nat.1 == 5 })") + fn(
        "same(@Unit -> @Bool)",
        "  let @Bool = isfive(5);\n  let @Bool = isfive(6);\n"
        "  @Bool.0 == @Bool.1", ensures="@Bool.result", visibility="public ")
    assert pipeline.run(program, "same", []).trap is not None
    assert all(s != "verified" for s, _ in _rows(program, "ensures"))


# =====================================================================
# What a question pays for the rule
# =====================================================================


def _constants(term: z3.ExprRef) -> set[str]:
    if z3.is_quantifier(term):
        return _constants(term.body())
    if z3.is_const(term):
        return ({term.decl().name()}
                if term.decl().kind() == z3.Z3_OP_UNINTERPRETED else set())
    return {name for child in term.children() for name in _constants(child)}


def _operands(term: z3.ExprRef, operator: int) -> set[str]:
    """What the applications of *operator* in *term* are over, bar numerals,
    each as Z3 simplifies and writes it."""
    found: set[str] = set()
    if z3.is_app_of(term, operator):
        sides = [z3.simplify(s) for s in term.children() if z3.is_fp(s)]
        found = {s.sexpr() for s in sides if not z3.is_fp_value(s)}
    return found.union(*(_operands(c, operator) for c in term.children()))


def _divided(term: z3.ExprRef) -> set[str]:
    return _operands(term, z3.Z3_OP_FPA_DIV)


def _questions(
    monkeypatch: pytest.MonkeyPatch, program: str,
) -> list[list[z3.ExprRef]]:
    """What Z3 is asked while *program* is verified, each question whole."""
    asked: list[list[z3.ExprRef]] = []
    check = z3.Solver.check

    def recorded(solver: z3.Solver, *extra: z3.ExprRef) -> z3.CheckSatResult:
        asked.append([*z3.Solver.assertions(solver), *extra])
        # No answer here needs more, and a question that does is the fault.
        solver.set("timeout", 1000)
        return check(solver, *extra)

    monkeypatch.setattr(z3.Solver, "check", recorded)
    verified = pipeline.verify(program)
    monkeypatch.undo()
    assert verified.ran, verified.checked.errors
    return asked


SEEN = fn("seen(@Float64 -> @Float64)", "  @Float64.0")
QUOTIENTS = [f"seen(@Float64.{i + 1} / @Float64.{i})" for i in (4, 2, 0)]
SIX = ", ".join(["@Float64"] * 6)


def _unknown(question: list[z3.ExprRef], operator: int) -> set[str]:
    """The operands of *operator* in *question* that it holds to no value."""
    held = {z3.simplify(side).sexpr() for term in question if z3.is_eq(term)
            for side, value in (term.children(), term.children()[::-1])
            if z3.is_fp_value(value)}
    return set().union(*(_operands(t, operator) for t in question)) - held


def _divides_unknown(question: list[z3.ExprRef]) -> set[str]:
    """The operands of *question*'s quotients that it holds to no value."""
    return _unknown(question, z3.Z3_OP_FPA_DIV)


def test_repro_2107_no_question_divides_unknown_floats(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The clause of `float_clamp` reads two results and nothing of the
    quotients they were given.  Z3 decides whether two symbolic quotients are
    equal bit by bit, which took the clause from 0.05 s to its budget, so a
    question that holds a quotient holds its operands to values."""
    asked = _questions(monkeypatch, SEEN + fn(
        f"p({SIX} -> @Float64)", f"  float_clamp({', '.join(QUOTIENTS)})"))
    assert asked and not any(map(_divides_unknown, asked))


def test_repro_2107_nor_where_a_requires_limits_them(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The model of the results alone may give every input one value, and no
    number of the solver's own choosing meets the `requires`."""
    limits = " && ".join(f"@Float64.{i} > 0.0 && @Float64.{i} < 1.0"
                         for i in range(4))
    over = [f"over(@Float64.{i + 1} / @Float64.{i})" for i in (2, 0)]
    asked = _questions(monkeypatch, fn(
        "over(@Float64 -> @Bool)", "  @Float64.0 > 0.0") + fn(
        "same(@Float64, @Float64, @Float64, @Float64 -> @Bool)",
        f"  {over[0]} == {over[1]}",
        requires=limits, ensures="@Bool.result"))
    assert any(_divided(term) for question in asked for term in question)
    assert not any(map(_divides_unknown, asked))


def test_repro_2107_a_question_of_one_result_holds_no_equation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """One result is a constant nothing else limits, so a question that reads
    one is asked as it would be were the function called once."""
    asked = _questions(monkeypatch, SEEN + fn(
        f"p({SIX} -> @Float64)",
        f"  float_clamp({QUOTIENTS[0]}, {QUOTIENTS[1]}, @Float64.1)"))
    assert asked and not any(
        _divided(term) for question in asked for term in question)


def test_repro_2107_a_refutation_over_quotients_shows_its_input() -> None:
    """The input shown is one the two results can differ at."""
    result = pipeline.verify(SEEN + fn(
        f"p({SIX} -> @Float64)", f"  float_clamp({', '.join(QUOTIENTS)})"))
    [row] = [o for o in result.obligations if o.kind == "call_pre"]
    assert (row.status, row.error_code) == ("violated", "E501")
    shown = row.counterexample
    assert shown, "the values were withheld"
    quotients = [float(shown[f"@Float64.{i + 1}"]) / float(
        shown[f"@Float64.{i}"]) for i in (2, 0)]
    assert quotients[0] != quotients[1]


def test_repro_2107_a_point_proves_nothing() -> None:
    """The arguments agree at every input under 1000, the ones the solver is
    asked at first among them, and the claim is false past it."""
    def low(slot: str) -> str:
        return f"over(if {slot} > 1000 then {{ {slot} }} else {{ 0 }})"

    program = fn("over(@Int -> @Bool)", "  @Int.0 > 2500") + fn(
        "same(@Int, @Int -> @Bool)", f"  {low('@Int.0')} == {low('@Int.1')}",
        ensures="@Bool.result", visibility="public ")
    assert pipeline.run(program, "same", [2000, 3000]).trap is not None
    assert _rows(program, "ensures") == [("violated", "")]


def _asked_both_ways(seed: int) -> tuple[z3.CheckSatResult, bool]:
    """One made question, asked of a `CallSolver` told of some calls and of a
    solver that holds their equations: the answer, and whether it read two
    results of one function."""
    rng = random.Random(seed)
    symbols = [z3.Function(f"f{i}", z3.IntSort(), z3.IntSort())
               for i in range(2)]
    pair, _, (first, second) = z3.TupleSort(
        "Pair", [z3.IntSort(), z3.IntSort()])
    held = z3.Const("pair", pair)
    inputs = [z3.Int("x"), first(held), second(held)]
    terms: list[z3.ExprRef] = [*inputs, z3.IntVal(4)]
    solver, whole = CallSolver(), z3.Solver()
    for i in range(rng.randint(2, 5)):
        a, b = rng.choice(terms), rng.choice(terms)
        argument = rng.choice(
            [a, a + b, a - b, z3.If(a > 50, a, z3.IntVal(0))])
        applied = rng.choice(symbols)(argument)
        result = z3.Int(f"r{i}")
        solver.note_call(result, applied)
        whole.add(result == applied)
        terms.append(result)
    results = terms[4:]
    for _ in range(rng.randint(2, 5)):
        a, b = (rng.choice(rng.choice([terms, results])) for _ in range(2))
        fact = rng.choice([a == b, a != b, a <= b, a < b,
                           z3.Implies(a > 0, b > a)])
        solver.add(fact)
        whole.add(fact)
    answer = solver.check()
    assert answer == whole.check(), solver.assertions()
    if answer == z3.sat:
        model = solver.model()
        for fact in z3.Solver.assertions(solver):
            assert z3.is_true(model.eval(fact, model_completion=True)), fact
    return answer, bool(solver._read(()))


def test_repro_2107_a_call_solver_answers_as_one_that_holds_the_equations(
) -> None:
    """`CallSolver.check` is about cost alone.  Each made question has the
    answer that a solver with every equation asserted gives, and the calls
    are read in enough of them, of either answer, for that to say something."""
    found = [_asked_both_ways(seed) for seed in range(300)]
    for answer in (z3.sat, z3.unsat):
        assert sum(f == (answer, True) for f in found) > 30, found


VEC = "private data Vec {\n  Vec(Float64, Float64)\n}\n\n"
BOX = VEC + "private data Box {\n  Box(Vec)\n}\n\n"
BIG = fn("big(@Float64 -> @Bool)", "  @Float64.0 > 1.0")


def _matched(value: str, pattern: str) -> str:
    """A call over the two fields *pattern* binds, as `Source` writes one."""
    return (f"match {value} {{{{ {pattern} -> "
            "big(@Float64.0 {op} @Float64.1) }}")


@dataclass(frozen=True)
class Source:
    """Where the numbers of an argument come from: the caller's parameters,
    and the callee's call over the first of them and over the second, with
    `{op}` for the operator."""

    params: str
    first: str
    second: str
    declares: str = ""
    requires: str = "true"


SOURCES: dict[str, Source] = {
    "a_parameter": Source(
        SIX, "big(@Float64.0 {op} @Float64.1)",
        "big(@Float64.2 {op} @Float64.3)"),
    "a_constant": Source(
        SIX, "big(@Float64.0 {op} 3.0)", "big(@Float64.1 {op} 3.0)"),
    "a_let": Source(
        "@Float64, @Float64",
        "{{ let @Float64 = @Float64.0; big(@Float64.0 {op} 3.0) }}",
        "{{ let @Float64 = @Float64.1; big(@Float64.0 {op} 3.0) }}"),
    "a_field": Source(
        "@Vec, @Vec", _matched("@Vec.0", "Vec(@Float64, @Float64)"),
        _matched("@Vec.1", "Vec(@Float64, @Float64)"), VEC),
    "a_nested_field": Source(
        "@Box, @Box", _matched("@Box.0", "Box(Vec(@Float64, @Float64))"),
        _matched("@Box.1", "Box(Vec(@Float64, @Float64))"), BOX),
    "a_field_of_a_value_built_in_place": Source(
        SIX,
        _matched("Vec(@Float64.0, @Float64.1)", "Vec(@Float64, @Float64)"),
        _matched("Vec(@Float64.2, @Float64.3)", "Vec(@Float64, @Float64)"),
        VEC),
    "an_element": Source(
        "@Array<Float64>",
        "big(@Array<Float64>.0[0] {op} @Array<Float64>.0[1])",
        "big(@Array<Float64>.0[2] {op} @Array<Float64>.0[3])",
        requires="array_length(@Array<Float64>.0) > 3"),
    "a_calls_result": Source(
        SIX, "big(seen(@Float64.0) {op} seen(@Float64.1))",
        "big(seen(@Float64.2) {op} seen(@Float64.3))", SEEN),
    "a_field_of_a_calls_result": Source(
        SIX,
        _matched("vec(@Float64.0, @Float64.1)", "Vec(@Float64, @Float64)"),
        _matched("vec(@Float64.2, @Float64.3)", "Vec(@Float64, @Float64)"),
        VEC + fn("vec(@Float64, @Float64 -> @Vec)",
                 "  Vec(@Float64.0, @Float64.1)")),
}
OPERATORS = {"/": z3.Z3_OP_FPA_DIV, "*": z3.Z3_OP_FPA_MUL,
             "+": z3.Z3_OP_FPA_ADD, "-": z3.Z3_OP_FPA_SUB}


def _sourced(source: str, op: str, *, alike: bool) -> str:
    """The claim that two calls over numbers of *source* agree: one call
    twice, or a call over each of two."""
    a = SOURCES[source]
    first = a.first.format(op=op)
    second = first if alike else a.second.format(op=op)
    # A `let` for each, since a `match` is no operand.
    return BIG + a.declares + fn(
        f"same({a.params} -> @Bool)",
        f"  let @Bool = {first};\n  let @Bool = {second};\n"
        "  @Bool.0 == @Bool.1",
        requires=a.requires, ensures="@Bool.result")


@pytest.mark.parametrize("op", OPERATORS)
@pytest.mark.parametrize("source", SOURCES)
def test_no_question_computes_with_an_unknown_number(
    source: str, op: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Two calls over two numbers may differ, and a question that finds where
    holds both to a value, wherever they come from."""
    asked = _questions(monkeypatch, _sourced(source, op, alike=False))
    kind = OPERATORS[op]
    assert any(_operands(term, kind) for q in asked for term in q)
    assert not any(_unknown(q, kind) for q in asked)
    assert _rows(_sourced(source, op, alike=False), "ensures") == [
        ("violated", "")]
    assert _rows(_sourced(source, op, alike=True), "ensures") == [
        ("verified", "")]


def _repro_of_a_source(
    monkeypatch: pytest.MonkeyPatch, program: str, kind: str, code: str,
) -> None:
    asked = _questions(monkeypatch, program)
    assert any(_divided(term) for q in asked for term in q)
    assert not any(map(_divides_unknown, asked))
    monkeypatch.setenv("VERA_Z3_TIMEOUT_MS", "2000")
    assert _rows(program, kind) == [("violated", code)]


def test_repro_2107_two_quotients_of_fields(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A false `ensures` that is refuted at once where the results stand
    alone ran out of a budget of two seconds."""
    _repro_of_a_source(
        monkeypatch, _sourced("a_field", "/", alike=False), "ensures", "")


def test_repro_2107_two_quotients_of_elements(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _repro_of_a_source(
        monkeypatch, _sourced("an_element", "/", alike=False), "ensures", "")


def test_repro_2107_a_float_clamp_of_quotients_of_fields(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    lets = "".join(
        f"  let @Float64 = match @Vec.{i} {{ Vec(@Float64, @Float64) -> "
        "seen(@Float64.0 / @Float64.1) };\n" for i in range(3))
    _repro_of_a_source(monkeypatch, VEC + SEEN + fn(
        "same(@Vec, @Vec, @Vec -> @Float64)",
        lets + "  float_clamp(@Float64.0, @Float64.1, @Float64.2)"),
        "call_pre", "E501")


IS_65 = fn("f(@String -> @Bool)", '  @String.0 == "65"')


def test_repro_2107_a_known_built_in_value_in_an_argument() -> None:
    """`nat_to_string(65)` is `"65"` to the verifier, so these are two calls
    on one value (spec §6.4.2).  No row reads the built-in's result: a
    call's argument alone does."""
    program = IS_65 + fn(
        "same(@Unit -> @Bool)", '  f(nat_to_string(65)) == f("65")',
        ensures="@Bool.result", visibility="public ")
    assert _rows(program, "ensures") == [("verified", "")]
    assert pipeline.run(program, "same", []).value == 1


def test_repro_2107_a_known_built_in_value_meets_a_requires() -> None:
    program = IS_65 + fn(
        "need(@Bool -> @Bool)", "  true", requires="@Bool.0") + fn(
        "same(@Unit -> @Bool)", "  need(f(nat_to_string(65)))",
        requires='f("65")', visibility="public ")
    assert _rows(program, "call_pre") == [("verified", "")]
    assert pipeline.run(program, "same", []).ok


def test_repro_2107_another_known_value_is_another_argument() -> None:
    program = IS_65 + fn(
        "same(@Unit -> @Bool)", '  f(nat_to_string(65)) == f("66")',
        ensures="@Bool.result", visibility="public ")
    assert pipeline.run(program, "same", []).trap is not None
    assert all(s != "verified" for s, _ in _rows(program, "ensures"))


def test_repro_2107_an_argument_a_refined_pattern_binds() -> None:
    """The value a refined pattern binds is the field it is read from, so a
    call on it is the call the `requires` makes on the field.  Without that
    the claim is refuted, and it holds."""
    def matched(binder: str, reads: str) -> str:
        return (f"match @Option<Int>.0 {{ Some({binder}) -> {reads}, "
                "None -> true }")

    program = "type Pos = { @Int | @Int.0 > 0 };\n\n" + POS + fn(
        "same(@Option<Int> -> @Bool)", "  " + matched("@Pos", "pos(@Pos.0)"),
        requires=matched("@Int", "@Int.0 > 0 && pos(@Int.0)"),
        ensures="@Bool.result", visibility="public ") + fn(
        "go(@Unit -> @Bool)", "  same(Some(5))", visibility="public ")
    assert _rows(program, "ensures") == [("verified", "")]
    assert pipeline.run(program, "go", []).value == 1


def _two_calls(solver: CallSolver) -> tuple[z3.ExprRef, z3.ExprRef]:
    """Two calls that agree, though no point shows it, told to *solver*."""
    f = z3.Function("f", z3.IntSort(), z3.IntSort())
    x, y, *results = z3.Ints("x y r0 r1")
    solver.note_call(results[0], f(x + y))
    solver.note_call(results[1], f(y + x))
    return results[0], results[1]


#: What a stage of a question may do: answer the question at once, end at once
#: with no answer to it, use what time it is given, or run past that.
DECIDES, PASSES, SPENDS, OVERRUNS = "decides", "passes", "spends", "overruns"

#: The answers of each stage that decide the question, and the one that ends
#: the stage without deciding it.  `apart` looks for a point, and what it
#: finds is put to the next stage.
VERDICTS = {
    "without": (z3.unsat, z3.sat),
    "point": (z3.sat, z3.unsat),
    "apart": (z3.sat, z3.unsat),
    "point_apart": (z3.sat, z3.unsat),
    "whole": (z3.unsat, z3.sat),
}
BUDGET = 12_000
#: How far past its limit a stage that overruns goes, in ms.
PAST_MS = 300


class Stub:
    """A `CallSolver` whose stages do as they are told on a clock of the
    test's own, which runs on from one question to the next.  `given` is what
    each stage asked was given, `began` when in the question it was, and
    `took` what the question took, in ms."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch) -> None:
        self.now, self.limit, self.stage = 0.0, 0, "whole"
        self.put, self.took = 0.0, 0.0
        self.does: dict[str, str] = {}
        self.given: dict[str, int] = {}
        self.began: dict[str, float] = {}
        self.solver = CallSolver()
        first, second = _two_calls(self.solver)
        self.solver.add(first != second)
        named = CallSolver._in_its_share

        def staged(solver: CallSolver, stage: str,
                   assumptions: list[z3.ExprRef]) -> z3.CheckSatResult:
            self.stage = stage
            return named(solver, stage, assumptions)

        def answered(_: z3.Solver, *extra: z3.ExprRef) -> z3.CheckSatResult:
            does = self.does[self.stage]
            self.given[self.stage] = self.limit
            self.began[self.stage] = self.now - self.put
            if does in (DECIDES, PASSES):
                return VERDICTS[self.stage][does == PASSES]
            self.now += self.limit + (PAST_MS if does == OVERRUNS else 0)
            return z3.unknown

        def limited(_: z3.Solver, *args: object, **keys: object) -> None:
            self.limit = int(args[1])  # type: ignore[call-overload]

        monkeypatch.setattr(CallSolver, "_in_its_share", staged)
        monkeypatch.setattr(CallSolver, "_point",
                            lambda *_: [z3.BoolVal(True)])
        monkeypatch.setattr(z3.Solver, "check", answered)
        monkeypatch.setattr(z3.Solver, "set", limited)
        monkeypatch.setattr(z3.Solver, "model", lambda _: None)
        monkeypatch.setattr(smt_module, "time", SimpleNamespace(
            monotonic=lambda: self.now / 1000))

    def ask(self, does: dict[str, str]) -> z3.CheckSatResult:
        """The answer of one question whose stages do as *does* says."""
        self.now += BUDGET
        self.put, self.does = self.now, does
        self.given.clear()
        self.began.clear()
        answer = self.solver.check()
        self.took = self.now - self.put
        return answer


def test_every_stage_has_its_share_whatever_the_others_do(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Every stage the code lists, doing each thing a stage may do: what
    the stages after it are given, and which answer stands."""
    shares = {stage: int(part * BUDGET)
              for stage, part in smt_module.STAGE_SHARES.items()}
    assert sum(smt_module.STAGE_SHARES.values()) == 1
    assert list(shares)[-1] == "whole", "the last stage is the question"
    stub = Stub(monkeypatch)
    stub.solver.set("timeout", BUDGET)
    reached = set()
    for doing in product((DECIDES, PASSES, SPENDS, OVERRUNS),
                         repeat=len(shares)):
        does = dict(zip(shares, doing, strict=True))
        answer, given = stub.ask(does), stub.given
        ends, late, decided = 0, 0.0, False
        for stage, share in shares.items():
            ends += share
            if stage not in given:
                continue
            reached.add((stage, does[stage]))
            assert not decided, (does, stage, "asked after an answer")
            decided = does[stage] == DECIDES and stage != "apart"
            # Its own share, less what the last stage ran past its limit,
            # and all that the stages before it left, to the millisecond.
            assert given[stage] >= share - late - 1, (does, stage)
            assert abs(given[stage] - (ends - stub.began[stage])) <= 1
            late = PAST_MS if does[stage] == OVERRUNS else 0.0
        last = list(given)[-1]
        assert decided or last == "whole", (does, "the question never asked")
        assert answer == (VERDICTS[last][does[last] == PASSES]
                          if does[last] in (DECIDES, PASSES)
                          else z3.unknown), does
        assert stub.took <= BUDGET + late, (does, "over one budget")
        assert stub.limit == BUDGET, "the next question has a whole budget"
    assert reached == set(product(shares, (
        DECIDES, PASSES, SPENDS, OVERRUNS)))


def test_repro_2107_the_whole_question_has_a_share_of_its_own(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The stage before it spent the whole budget, so a question that is
    hard without the equations and easy with them had no answer."""
    stub = Stub(monkeypatch)
    stub.solver.set("timeout", BUDGET)
    answer = stub.ask(dict.fromkeys(VERDICTS, SPENDS) | {"whole": DECIDES})
    assert answer == z3.unsat
    assert stub.given["without"] < BUDGET
    assert stub.given["whole"] >= BUDGET * smt_module.STAGE_SHARES["whole"]


def test_repro_2107_a_question_of_one_result_has_the_whole_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """No equation can matter to it, so it is the whole question."""
    stub = Stub(monkeypatch)
    stub.solver = CallSolver()
    stub.solver.set("timeout", BUDGET)
    stub.solver.add(z3.Int("x") > 0)
    stub.ask({"whole": SPENDS})
    assert stub.given == {"whole": BUDGET}


def test_repro_2107_a_question_has_the_budget_last_set(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A screen gives the solver a smaller budget for a time.  A question
    then takes no longer than that one."""
    stub = Stub(monkeypatch)
    for budget in (BUDGET, BUDGET // 10, BUDGET):
        stub.solver.set("timeout", budget)
        stub.ask(dict.fromkeys(VERDICTS, SPENDS))
        assert stub.took == pytest.approx(budget, abs=len(VERDICTS))


HOLDS = fn("need(@Bool -> @Bool)", "  true", requires="@Bool.0")
CUBES = ("@Int.0 * @Int.0 * @Int.0 + @Int.1 * @Int.1 * @Int.1 "
         "== @Int.2 * @Int.2 * @Int.2")
TO_1000 = " && ".join(f"@Int.{i} > 0 && @Int.{i} < 1000" for i in range(3))
GUARDED = "if big(@Float64.0) then { need(big(@Float64.0)) } else { true }"
#: Claims that two calls of one function agree, each beside a fact that takes
#: the solver its whole budget where the equations are not there.
HARD_WITHOUT = {
    "f_ratio": (BIG + HOLDS + fn(
        "same(@Float64, @Float64, @Float64 -> @Bool)",
        "  if @Float64.0 / @Float64.1 < @Float64.1 / @Float64.2 && "
        f"@Float64.0 / @Float64.2 > 3.0 then {{ {GUARDED} }} "
        "else { true }"), "call_pre"),
    "f_dist": (BIG + HOLDS + fn(
        "same(@Float64, @Float64, @Float64 -> @Bool)",
        "  if @Float64.0 * @Float64.0 + @Float64.1 * @Float64.1 == "
        f"@Float64.2 * @Float64.2 then {{ {GUARDED} }} else {{ true }}"),
        "call_pre"),
    "pre_in_body": (OVER + HOLDS + fn(
        "same(@Int, @Int, @Int -> @Bool)",
        f"  if {CUBES} then {{ if over(@Int.0) then "
        "{ need(over(@Int.0)) } else { true } } else { true }",
        requires=TO_1000), "call_pre"),
    "fermat_in_body": (OVER + fn(
        "same(@Int, @Int, @Int -> @Bool)",
        f"  if {CUBES} then {{ over(@Int.0) == over(@Int.0) }} "
        "else { true }", requires=TO_1000, ensures="@Bool.result"),
        "ensures"),
    "assert_in_body": (OVER + fn(
        "same(@Int, @Int, @Int -> @Bool)",
        f"  if {CUBES} then {{ let @Bool = over(@Int.0);\n"
        "  assert(over(@Int.0) == @Bool.0);\n  true } else { true }",
        requires=TO_1000), "assert"),
}


@pytest.mark.parametrize("budget", (2000, 10000))
@pytest.mark.parametrize("claim", HARD_WITHOUT)
def test_repro_2107_a_claim_that_is_hard_without_the_equations(
    monkeypatch: pytest.MonkeyPatch, claim: str, budget: int,
) -> None:
    """A question without its equations spends what it is given, on a clock
    of the test's own; every other question is the solver's to answer."""
    now, limit, spent = 0.0, 0, 0
    check, configure = z3.Solver.check, z3.Solver.set

    def answered(self: z3.Solver, *extra: z3.ExprRef) -> z3.CheckSatResult:
        nonlocal now, spent
        if isinstance(self, CallSolver) and (calls := self._read(extra)):
            held = {t.sexpr() for t in self.own_assertions()}
            if not all((r == a).sexpr() in held for r, a in calls):
                now += limit / 1000
                spent += 1
                return z3.unknown
        return check(self, *extra)

    def noted(self: z3.Solver, *args: object, **keys: object) -> None:
        nonlocal limit
        if args and args[0] == "timeout":
            limit = int(args[1])  # type: ignore[call-overload]
        configure(self, *args, **keys)

    monkeypatch.setenv("VERA_Z3_TIMEOUT_MS", str(budget))
    monkeypatch.setattr(smt_module, "time",
                        SimpleNamespace(monotonic=lambda: now))
    monkeypatch.setattr(z3.Solver, "check", answered)
    monkeypatch.setattr(z3.Solver, "set", noted)
    program, kind = HARD_WITHOUT[claim]
    rows = _rows(program, kind)
    assert rows
    assert set(rows) == PROVED
    assert spent, "no question was put without its equations"


def test_repro_2107_two_calls_beside_quotients_the_solver_cannot_decide(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The solver's own answer to one of them, on the real clock."""
    monkeypatch.setenv("VERA_Z3_TIMEOUT_MS", "2000")
    program, kind = HARD_WITHOUT["f_ratio"]
    assert _rows(program, kind) == [("verified", "")]


def test_repro_2107_a_model_is_the_last_questions() -> None:
    """A `sat` found at a point keeps its model, and the next question's
    model is its own."""
    solver = CallSolver()
    f = z3.Function("f", z3.IntSort(), z3.IntSort())
    x, y, a, b, later = z3.Ints("x y a b later")
    solver.note_call(a, f(x))
    solver.note_call(b, f(y))
    solver.push()
    solver.add(a != b)
    assert solver.check() == z3.sat
    assert not z3.is_true(solver.model().eval(x == y, model_completion=True))
    solver.pop()
    solver.add(later == 7)
    assert solver.check() == z3.sat
    assert solver.model()[later].as_long() == 7


def test_repro_2107_the_premises_hold_every_equation() -> None:
    """What reads the premises (a stored refutation is compared by them)
    reads the equations a question may be asked with: those of a symbol with
    two calls."""
    solver = CallSolver()
    f = z3.Function("f", z3.IntSort(), z3.IntSort())
    x, a, b, c = z3.Ints("x a b c")
    solver.add(x > 0)
    assert solver.note_call(a, f(x)) == []
    assert [t.sexpr() for t in solver.assertions()] == ["(> x 0)"]
    both = solver.note_call(b, f(x + 1))
    assert [r.sexpr() for r, _ in both] == ["a", "b"]
    assert solver.note_call(b, f(x + 1)) == []
    assert [r.sexpr() for r, _ in solver.note_call(c, f(x + 2))] == ["c"]
    assert {t.sexpr() for t in solver.assertions()} == {
        "(> x 0)", "(= a (f x))", "(= b (f (+ x 1)))", "(= c (f (+ x 2)))"}
    assert [t.sexpr() for t in solver.own_assertions()] == ["(> x 0)"]


def test_repro_2107_a_result_read_under_a_quantifier_is_read() -> None:
    """Without its equations the question is `sat`, which would refute a
    claim that holds."""
    solver = CallSolver()
    first, second = _two_calls(solver)
    n = z3.Int("n")
    solver.add(z3.ForAll([n], z3.Implies(n == n, first + n != second + n)))
    assert solver.check() == z3.unsat


def test_repro_2107_an_input_is_a_term_with_one_value() -> None:
    """A term over a variable a quantifier binds has a value for each, so no
    point holds it; the numbers around it are inputs all the same."""
    solver = CallSolver()
    f = z3.Function("f", z3.IntSort(), z3.IntSort())
    g = z3.Function("g", z3.IntSort(), z3.IntSort())
    n, x, y, a, b = z3.Ints("n x y a b")
    for result, number in ((a, x), (b, y)):
        solver.note_call(result, f(z3.If(
            z3.ForAll([n], g(n) > number), number, 0)))
    solver.add(a != b)
    inputs = solver._inputs_of(solver.noted_calls())
    assert {term.sexpr() for term in inputs} == {"x", "y"}
    assert solver.check() == z3.sat
